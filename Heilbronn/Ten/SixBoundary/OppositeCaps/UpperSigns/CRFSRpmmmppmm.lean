module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmmp

/-! The scalar contradiction of the CR/FS route Rpmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmppmm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23761574033/690250000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((48081213267/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  let tb10 := (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb2
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩]) ht2 (by rfl)
  let tb18 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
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
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (-1,[35, 236]), (1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (-1,[356, 28]), (1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (1,[146, 38]), (-1,[136, 48]), (-1,[346, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(1,[46, 358]), (-1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 1 8 9
def clause : Clause := [[(-1,[18, 359]), (-1,[189, 35]), (1,[89, 135]), (-1,[19, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 5 0 2 6 8
def clause : Clause := [[(-1,[26, 458]), (-1,[268, 45]), (-1,[68, 245]), (1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (1,[38, 256]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(-1,[35]), (1,[56]), (1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(1,[56]), (-1,[68]), (-1,[58]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(1,[156]), (1,[568]), (-1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (8,7,1,0,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.supportPent (3,0,1,9,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(1,[137, 189]), (-1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [[(-1,[26, 356]), (1,[36, 256]), (-1,[56, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (-1,[789, 25]), (-1,[289, 57]), (1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 0 9 3 5 1 8
def clause : Clause := [[(1,[135, 89]), (-1,[158, 39]), (-1,[138, 59]), (-1,[358, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [[(1,[156, 79]), (-1,[169, 57]), (-1,[569, 17]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (-1,[38, 257]), (1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (8,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.supportPent (5,1,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨8,0,3,6,9⟩
def clause : Clause := [[(1,[38, 689]), (-1,[68, 389]), (-1,[89, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by
      have h := p.upper_area.1
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.2
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,1,0,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,1,0,6,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 68, 40], ⟨36, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [90, 46, 84, 65, 0], ⟨235, true, (30879/250000)⟩⟩, ⟨.polynomial 2, [86, 47, 85, 51, 10], ⟨36, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [53, 48, 52, 49, 11], ⟨136, true, (137151/1000000)⟩⟩, ⟨.polynomial 4, [54, 39, 51, 41, 12], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [65, 80, 39, 92, 63, 82, 16], ⟨127, true, (33103/250000)⟩⟩, ⟨.polynomial 6, [56, 81, 40, 89, 54, 83, 17], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 7, [58, 75, 42, 4, 54, 83, 13], ⟨46, true, (108523/1000000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (108523/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (33103/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨136, true, (137151/1000000)⟩, ⟨36, true, (22731/200000)⟩, ⟨235, true, (30879/250000)⟩, ⟨36, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 76, 53, 93, 72, 82, 20], ⟨256, true, (27529/250000)⟩⟩, ⟨.polynomial 9, [59, 77, 5, 87, 58, 80, 21], ⟨146, true, (52881/500000)⟩⟩, ⟨.polynomial 10, [93, 69, 55, 98, 86, 76, 20], ⟨36, true, (33103/250000)⟩⟩, ⟨.polynomial 11, [87, 68, 79, 72, 85, 70, 27], ⟨568, true, (112813/1000000)⟩⟩, ⟨.polynomial 12, [58, 71, 42, 78, 57, 72, 22], ⟨136, true, (38003/250000)⟩⟩, ⟨.polynomial 13, [58, 69, 39, 79, 55, 72, 23], ⟨369, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [102, 59, 73, 97, 6, 12, 22], ⟨26, true, (136943/1000000)⟩⟩, ⟨.polynomial 15, [48, 98, 83, 66, 93, 60, 21], ⟨46, true, (128681/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (128681/1000000)⟩, ⟨26, true, (136943/1000000)⟩, ⟨369, true, (112813/1000000)⟩, ⟨136, true, (38003/250000)⟩, ⟨568, true, (112813/1000000)⟩, ⟨36, true, (33103/250000)⟩, ⟨146, true, (52881/500000)⟩, ⟨256, true, (27529/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 58, 35, 99, 86, 59, 23], ⟨89, true, (104239/1000000)⟩⟩, ⟨.polynomial 17, [34, 100, 0, 61, 84, 60, 22], ⟨78, true, (12469/125000)⟩⟩, ⟨.polynomial 18, [78, 63, 8, 16, 77, 64, 26], ⟨126, true, (159847/1000000)⟩⟩, ⟨.polynomial 19, [78, 61, 51, 17, 75, 64, 27], ⟨269, true, (27529/250000)⟩⟩, ⟨.polynomial 20, [37, 66, 39, 64, 40, 63, 25], ⟨178, true, (98363/1000000)⟩⟩, ⟨.polynomial 21, [6, 56, 73, 102, 89, 82, 35], ⟨456, true, (22457/200000)⟩⟩, ⟨.polynomial 22, [109, 56, 77, 102, 97, 82, 25], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 23, [106, 57, 67, 103, 98, 73, 26], ⟨37, true, (152177/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (152177/1000000)⟩, ⟨27, true, (128681/1000000)⟩, ⟨456, true, (22457/200000)⟩, ⟨178, true, (98363/1000000)⟩, ⟨269, true, (27529/250000)⟩, ⟨126, true, (159847/1000000)⟩, ⟨78, true, (12469/125000)⟩, ⟨89, true, (104239/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [63, 52, 41, 70, 62, 53, 25], ⟨379, true, (54427/500000)⟩⟩, ⟨.polynomial 25, [10, 9, 84], ⟨24, true, (11207/31250)⟩⟩, ⟨.polynomial 26, [3, 101, 81], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 27, [12, 95, 79], ⟨28, true, (322943/1000000)⟩⟩, ⟨.polynomial 28, [17, 12, 77], ⟨34, true, (354093/1000000)⟩⟩, ⟨.polynomial 29, [18, 97, 69], ⟨38, true, (79603/250000)⟩⟩, ⟨.polynomial 30, [105, 12, 55], ⟨58, true, (35719/125000)⟩⟩, ⟨.polynomial 31, [86, 25, 60], ⟨125, true, (79603/250000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (79603/250000)⟩, ⟨58, true, (35719/125000)⟩, ⟨38, true, (79603/250000)⟩, ⟨34, true, (354093/1000000)⟩, ⟨28, true, (322943/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨24, true, (11207/31250)⟩, ⟨379, true, (54427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [23, 84, 20], ⟨258, true, (315929/1000000)⟩⟩, ⟨.polynomial 33, [14, 85, 55], ⟨128, true, (345847/1000000)⟩⟩, ⟨.polynomial 34, [86, 14, 52], ⟨289, true, (74029/250000)⟩⟩, ⟨.polynomial 35, [84, 80, 13], ⟨345, true, (59657/200000)⟩⟩, ⟨.polynomial 36, [80, 11, 60], ⟨359, true, (147427/500000)⟩⟩, ⟨.polynomial 37, [120, 42], ⟨39, true, (112021/1000000)⟩⟩, ⟨.polynomial 38, [64, 40], ⟨469, true, (36929/250000)⟩⟩, ⟨.polynomial 39, [76], ⟨134, false, (721/1000)⟩⟩]
def state4 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨39, true, (112021/1000000)⟩, ⟨359, true, (147427/500000)⟩, ⟨345, true, (59657/200000)⟩, ⟨289, true, (74029/250000)⟩, ⟨128, true, (345847/1000000)⟩, ⟨258, true, (315929/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [4], ⟨135, false, (140343/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [57, 100, 25, 26, 56, 52], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 101, 26, 27, 12, 105, 89], ⟨368, true, (123381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [58, 98, 118, 20, 59, 53], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 99, 119, 21, 126, 109, 3], ⟨137, false, (7617/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 97, 113, 30, 125, 105, 40], ⟨146, true, (151463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 98, 114, 31, 125, 104, 77], ⟨467, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [60, 91, 122, 23, 59, 53], ⟨378, false, (51451/100000)⟩⟩]
def state5 : List Endpoint := [⟨378, false, (51451/100000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨146, true, (151463/1000000)⟩, ⟨137, false, (7617/15625)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (123381/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (140343/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨378, false, (51451/100000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨146, true, (151463/1000000)⟩, ⟨137, false, (7617/15625)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (123381/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (140343/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨39, true, (112021/1000000)⟩, ⟨359, true, (147427/500000)⟩, ⟨345, true, (59657/200000)⟩, ⟨289, true, (74029/250000)⟩, ⟨128, true, (345847/1000000)⟩, ⟨258, true, (315929/1000000)⟩, ⟨125, true, (79603/250000)⟩, ⟨58, true, (35719/125000)⟩, ⟨38, true, (79603/250000)⟩, ⟨34, true, (354093/1000000)⟩, ⟨28, true, (322943/1000000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨24, true, (11207/31250)⟩, ⟨379, true, (54427/500000)⟩, ⟨178, true, (98363/1000000)⟩, ⟨46, true, (128681/1000000)⟩, ⟨369, true, (112813/1000000)⟩, ⟨136, true, (38003/250000)⟩, ⟨568, true, (112813/1000000)⟩, ⟨36, true, (33103/250000)⟩, ⟨256, true, (27529/250000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (33103/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨235, true, (30879/250000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 32, 34, 35, 36, 37, 39, 41, 42, 43, 46, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 81, 82, 83, 84, 85, 89, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 129, 130, 131, 134, 137] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [45, 5, 88, 29, 45], ⟨36, false, (359201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [46, 6, 89, 30, 99, 13, 65], ⟨456, true, (166039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 7, 90, 31, 94, 33, 26], ⟨167, true, (12971/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [48, 8, 91, 32, 90, 26, 52], ⟨679, true, (95561/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [10, 62, 93, 98, 106, 38, 88], ⟨237, true, (97753/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [47, 65, 37, 82, 89, 74, 32], ⟨367, true, (49769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [47, 4, 75, 78, 91, 87, 22], ⟨126, true, (18297/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [48, 5, 76, 79, 2, 86, 84], ⟨267, true, (15553/125000)⟩⟩]
def state6 : List Endpoint := [⟨267, true, (15553/125000)⟩, ⟨126, true, (18297/100000)⟩, ⟨367, true, (49769/500000)⟩, ⟨237, true, (97753/1000000)⟩, ⟨679, true, (95561/1000000)⟩, ⟨167, true, (12971/125000)⟩, ⟨456, true, (166039/1000000)⟩, ⟨36, false, (359201/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [49, 6, 77, 80, 15, 45], ⟨156, false, (113591/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [49, 37, 14, 78, 111, 30, 29], ⟨26, true, (22209/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [50, 38, 15, 79, 110, 28], ⟨36, true, (5697/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [51, 39, 16, 80, 93, 87, 24], ⟨269, true, (165689/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [52, 40, 17, 81, 52], ⟨568, false, (359201/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [53, 41, 18, 82, 52, 48], ⟨569, false, (584303/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [51, 74, 77, 79, 36, 35, 115], ⟨27, true, (21467/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 75, 78, 80, 34, 115, 114], ⟨37, true, (37747/200000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (37747/200000)⟩, ⟨27, true, (21467/125000)⟩, ⟨569, false, (584303/1000000)⟩, ⟨568, false, (359201/1000000)⟩, ⟨269, true, (165689/1000000)⟩, ⟨36, true, (5697/40000)⟩, ⟨26, true, (22209/125000)⟩, ⟨156, false, (113591/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 76, 79, 81, 41, 111, 109], ⟨67, true, (64409/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [54, 77, 80, 82, 114, 34, 108], ⟨78, true, (7759/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [55, 78, 81, 83, 80, 46, 72], ⟨678, true, (96201/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [10, 16, 77, 79, 83, 52, 81], ⟨478, true, (48191/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [55, 69, 76, 77, 36, 34, 95], ⟨127, true, (77913/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [56, 70, 77, 78, 82, 75, 74], ⟨167, true, (117433/1000000)⟩⟩, ⟨.polynomial 41, [12, 47, 102], ⟨24, true, (399353/1000000)⟩⟩, ⟨.polynomial 42, [8, 117, 100], ⟨25, true, (44717/125000)⟩⟩]
def state8 : List Endpoint := [⟨25, true, (44717/125000)⟩, ⟨24, true, (399353/1000000)⟩, ⟨167, true, (117433/1000000)⟩, ⟨127, true, (77913/500000)⟩, ⟨478, true, (48191/500000)⟩, ⟨678, true, (96201/1000000)⟩, ⟨78, true, (7759/62500)⟩, ⟨67, true, (64409/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨25, true, (44717/125000)⟩, ⟨24, true, (399353/1000000)⟩, ⟨167, true, (117433/1000000)⟩, ⟨127, true, (77913/500000)⟩, ⟨478, true, (48191/500000)⟩, ⟨678, true, (96201/1000000)⟩, ⟨78, true, (7759/62500)⟩, ⟨67, true, (64409/500000)⟩, ⟨37, true, (37747/200000)⟩, ⟨569, false, (584303/1000000)⟩, ⟨568, false, (359201/1000000)⟩, ⟨269, true, (165689/1000000)⟩, ⟨36, true, (5697/40000)⟩, ⟨26, true, (22209/125000)⟩, ⟨156, false, (113591/200000)⟩, ⟨267, true, (15553/125000)⟩, ⟨126, true, (18297/100000)⟩, ⟨367, true, (49769/500000)⟩, ⟨679, true, (95561/1000000)⟩, ⟨456, true, (166039/1000000)⟩, ⟨36, false, (359201/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨467, true, (123053/1000000)⟩, ⟨146, true, (151463/1000000)⟩, ⟨137, false, (7617/15625)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (123381/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨135, false, (140343/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨469, true, (36929/250000)⟩, ⟨39, true, (112021/1000000)⟩, ⟨359, true, (147427/500000)⟩, ⟨258, true, (315929/1000000)⟩, ⟨369, true, (112813/1000000)⟩, ⟨136, true, (38003/250000)⟩, ⟨568, true, (112813/1000000)⟩, ⟨256, true, (27529/250000)⟩, ⟨148, true, (22731/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 50, 51, 52, 54, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 114, 116, 118, 120, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [13, 86, 75], ⟨28, true, (45459/125000)⟩⟩, ⟨.polynomial 0, [13, 87, 27], ⟨38, true, (179403/500000)⟩⟩, ⟨.polynomial 44, [91, 9, 62], ⟨56, true, (157409/500000)⟩⟩, ⟨.polynomial 45, [92, 9, 62], ⟨58, true, (4846/15625)⟩⟩, ⟨.polynomial 46, [83, 41, 23], ⟨245, true, (73831/200000)⟩⟩, ⟨.polynomial 47, [84, 21, 28], ⟨124, true, (427433/1000000)⟩⟩, ⟨.polynomial 48, [85, 21, 28], ⟨247, true, (340477/1000000)⟩⟩, ⟨.polynomial 49, [86, 18, 37], ⟨249, true, (81281/200000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (81281/200000)⟩, ⟨247, true, (340477/1000000)⟩, ⟨124, true, (427433/1000000)⟩, ⟨245, true, (73831/200000)⟩, ⟨58, true, (4846/15625)⟩, ⟨56, true, (157409/500000)⟩, ⟨38, true, (179403/500000)⟩, ⟨28, true, (45459/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [85, 11, 70], ⟨125, true, (170913/500000)⟩⟩, ⟨.polynomial 51, [25, 84, 65], ⟨128, true, (36897/100000)⟩⟩, ⟨.polynomial 52, [85, 21, 63], ⟨289, true, (351689/1000000)⟩⟩, ⟨.polynomial 53, [84, 81, 30], ⟨345, true, (352039/1000000)⟩⟩, ⟨.polynomial 54, [85, 29, 34], ⟨347, true, (315591/1000000)⟩⟩, ⟨.polynomial 55, [83, 39, 49], ⟨358, true, (164597/500000)⟩⟩, ⟨.polynomial 56, [49, 40, 70], ⟨138, true, (368393/1000000)⟩⟩, ⟨.polynomial 57, [32, 41, 20], ⟨378, true, (3989/12500)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (3989/12500)⟩, ⟨138, true, (368393/1000000)⟩, ⟨358, true, (164597/500000)⟩, ⟨347, true, (315591/1000000)⟩, ⟨345, true, (352039/1000000)⟩, ⟨289, true, (351689/1000000)⟩, ⟨128, true, (36897/100000)⟩, ⟨125, true, (170913/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [42, 50, 69], ⟨389, true, (164597/500000)⟩⟩, ⟨.polynomial 59, [79, 77, 19], ⟨156, true, (303433/1000000)⟩⟩, ⟨.polynomial 60, [78, 76, 36], ⟨569, true, (281561/1000000)⟩⟩, ⟨.polynomial 1, [113, 89, 111, 101, 39], ⟨235, true, (133963/1000000)⟩⟩, ⟨.polynomial 61, [111, 84, 108, 94, 44], ⟨14, true, (98709/1000000)⟩⟩, ⟨.polynomial 62, [95, 76, 89, 85, 45], ⟨149, true, (98709/1000000)⟩⟩, ⟨.polynomial 63, [20, 87, 18, 94, 66], ⟨48, true, (54043/500000)⟩⟩, ⟨.polynomial 64, [95, 80, 6, 88, 67], ⟨489, true, (98269/1000000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (98269/1000000)⟩, ⟨48, true, (54043/500000)⟩, ⟨149, true, (98709/1000000)⟩, ⟨14, true, (98709/1000000)⟩, ⟨235, true, (133963/1000000)⟩, ⟨569, true, (281561/1000000)⟩, ⟨156, true, (303433/1000000)⟩, ⟨389, true, (164597/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [98, 109, 88, 55, 11, 111, 48], ⟨49, true, (32509/200000)⟩⟩, ⟨.polynomial 10, [117, 104, 95, 26, 22, 109, 71], ⟨36, true, (76731/500000)⟩⟩, ⟨.polynomial 11, [23, 104, 112, 21, 22, 105, 77], ⟨568, true, (133989/1000000)⟩⟩, ⟨.polynomial 12, [98, 106, 9, 111, 97, 21, 73], ⟨136, true, (2433/15625)⟩⟩, ⟨.polynomial 13, [98, 20, 9, 112, 60, 107, 74], ⟨369, true, (132467/1000000)⟩⟩, ⟨.polynomial 66, [8, 98, 93, 121, 117, 17, 57], ⟨47, true, (115987/1000000)⟩⟩, ⟨.polynomial 15, [93, 122, 116, 18, 7, 100, 74], ⟨46, true, (3573/25000)⟩⟩, ⟨.polynomial 20, [83, 102, 85, 100, 86, 17, 74], ⟨178, true, (104563/1000000)⟩⟩]
def state12 : List Endpoint := [⟨178, true, (104563/1000000)⟩, ⟨46, true, (3573/25000)⟩, ⟨47, true, (115987/1000000)⟩, ⟨369, true, (132467/1000000)⟩, ⟨136, true, (2433/15625)⟩, ⟨568, true, (133989/1000000)⟩, ⟨36, true, (76731/500000)⟩, ⟨49, true, (32509/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [126, 95, 113, 1, 30, 111, 81], ⟨346, true, (96093/1000000)⟩⟩, ⟨.polynomial 68, [127, 6, 114, 30, 32, 103, 81], ⟨256, true, (32819/250000)⟩⟩, ⟨.polynomial 69, [22, 90, 101, 60, 105, 97, 63], ⟨568, true, (147897/1000000)⟩⟩, ⟨.polynomial 70, [26, 87, 25, 93, 68, 90, 75], ⟨279, true, (113763/1000000)⟩⟩, ⟨.polynomial 71, [107, 88, 21, 94, 22, 91, 76], ⟨379, true, (124321/1000000)⟩⟩, ⟨.polynomial 25, [50, 6, 116], ⟨24, true, (51699/125000)⟩⟩, ⟨.polynomial 28, [12, 7, 5], ⟨34, true, (15699/40000)⟩⟩, ⟨.polynomial 72, [59, 66, 109], ⟨35, false, (863201/1000000)⟩⟩]
def state13 : List Endpoint := [⟨35, false, (863201/1000000)⟩, ⟨34, true, (15699/40000)⟩, ⟨24, true, (51699/125000)⟩, ⟨379, true, (124321/1000000)⟩, ⟨279, true, (113763/1000000)⟩, ⟨568, true, (147897/1000000)⟩, ⟨256, true, (32819/250000)⟩, ⟨346, true, (96093/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨35, false, (863201/1000000)⟩, ⟨34, true, (15699/40000)⟩, ⟨24, true, (51699/125000)⟩, ⟨379, true, (124321/1000000)⟩, ⟨279, true, (113763/1000000)⟩, ⟨568, true, (147897/1000000)⟩, ⟨256, true, (32819/250000)⟩, ⟨346, true, (96093/1000000)⟩, ⟨178, true, (104563/1000000)⟩, ⟨46, true, (3573/25000)⟩, ⟨47, true, (115987/1000000)⟩, ⟨369, true, (132467/1000000)⟩, ⟨136, true, (2433/15625)⟩, ⟨36, true, (76731/500000)⟩, ⟨49, true, (32509/200000)⟩, ⟨489, true, (98269/1000000)⟩, ⟨149, true, (98709/1000000)⟩, ⟨14, true, (98709/1000000)⟩, ⟨235, true, (133963/1000000)⟩, ⟨569, true, (281561/1000000)⟩, ⟨156, true, (303433/1000000)⟩, ⟨378, true, (3989/12500)⟩, ⟨289, true, (351689/1000000)⟩, ⟨128, true, (36897/100000)⟩, ⟨125, true, (170913/500000)⟩, ⟨249, true, (81281/200000)⟩, ⟨247, true, (340477/1000000)⟩, ⟨124, true, (427433/1000000)⟩, ⟨56, true, (157409/500000)⟩, ⟨28, true, (45459/125000)⟩, ⟨25, true, (44717/125000)⟩, ⟨167, true, (117433/1000000)⟩, ⟨478, true, (48191/500000)⟩, ⟨67, true, (64409/500000)⟩, ⟨37, true, (37747/200000)⟩, ⟨569, false, (584303/1000000)⟩, ⟨568, false, (359201/1000000)⟩, ⟨26, true, (22209/125000)⟩, ⟨156, false, (113591/200000)⟩, ⟨267, true, (15553/125000)⟩, ⟨456, true, (166039/1000000)⟩, ⟨378, false, (51451/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (123381/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 24, 29, 30, 31, 32, 33, 34, 37, 39, 40, 42, 44, 47, 48, 49, 50, 53, 54, 55, 59, 61, 65, 66, 67, 69, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [13, 88, 43], ⟨38, true, (369843/1000000)⟩⟩, ⟨.polynomial 73, [11, 92, 71], ⟨45, true, (301987/1000000)⟩⟩, ⟨.polynomial 74, [46, 90, 38], ⟨58, false, (863201/1000000)⟩⟩, ⟨.polynomial 75, [84, 9, 43], ⟨245, true, (78063/200000)⟩⟩, ⟨.polynomial 76, [83, 8, 66], ⟨259, true, (299763/1000000)⟩⟩, ⟨.polynomial 35, [12, 78, 45], ⟨345, true, (88783/250000)⟩⟩, ⟨.polynomial 77, [79, 49, 11], ⟨358, true, (182139/500000)⟩⟩, ⟨.polynomial 36, [79, 10, 69], ⟨359, true, (310321/1000000)⟩⟩]
def state14 : List Endpoint := [⟨359, true, (310321/1000000)⟩, ⟨358, true, (182139/500000)⟩, ⟨345, true, (88783/250000)⟩, ⟨259, true, (299763/1000000)⟩, ⟨245, true, (78063/200000)⟩, ⟨58, false, (863201/1000000)⟩, ⟨45, true, (301987/1000000)⟩, ⟨38, true, (369843/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [20, 51, 69], ⟨138, true, (372093/1000000)⟩⟩, ⟨.polynomial 79, [47, 45, 70], ⟨158, false, (208539/250000)⟩⟩, ⟨.polynomial 80, [76, 73, 18], ⟨158, true, (290563/1000000)⟩⟩, ⟨.polynomial 81, [13, 53], ⟨27, true, (43057/250000)⟩⟩, ⟨.polynomial 82, [33, 67], ⟨78, true, (139569/1000000)⟩⟩, ⟨.polynomial 83, [12, 62], ⟨39, true, (30097/250000)⟩⟩, ⟨.polynomial 84, [33, 58], ⟨59, true, (1832/15625)⟩⟩, ⟨.polynomial 85, [43, 50], ⟨69, true, (33751/250000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (33751/250000)⟩, ⟨59, true, (1832/15625)⟩, ⟨39, true, (30097/250000)⟩, ⟨78, true, (139569/1000000)⟩, ⟨27, true, (43057/250000)⟩, ⟨158, true, (290563/1000000)⟩, ⟨158, false, (208539/250000)⟩, ⟨138, true, (372093/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 86, [7, 57], ⟨137, true, (184951/1000000)⟩⟩, ⟨.polynomial 40, [11], ⟨135, false, (161217/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 99, 27, 55, 17, 101, 93], ⟨368, true, (130313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [77, 100, 28, 56, 108, 97, 35], ⟨169, true, (9447/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [77, 99, 111, 8, 113, 105, 2], ⟨137, false, (89193/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [78, 100, 112, 9, 34, 105, 94], ⟨367, true, (101149/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [79, 101, 113, 10, 20, 18], ⟨457, true, (9331/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 100, 111, 60, 40, 50, 69], ⟨146, true, (39109/250000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (39109/250000)⟩, ⟨457, true, (9331/100000)⟩, ⟨367, true, (101149/1000000)⟩, ⟨137, false, (89193/200000)⟩, ⟨169, true, (9447/100000)⟩, ⟨368, true, (130313/1000000)⟩, ⟨135, false, (161217/250000)⟩, ⟨137, true, (184951/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 101, 112, 61, 34, 50, 56], ⟨467, true, (138989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 102, 113, 62, 39, 50, 40], ⟨469, true, (158441/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [26, 98, 117, 60, 81, 77], ⟨378, false, (51357/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [82, 8, 115, 40, 82], ⟨36, false, (352269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [83, 9, 116, 41, 26, 22, 97], ⟨456, true, (182669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [84, 10, 117, 42, 116, 32, 88], ⟨679, true, (4903/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [84, 7, 121, 40, 119, 46, 95], ⟨179, true, (93769/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 8, 122, 41, 119, 98, 36], ⟨678, true, (25557/250000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (25557/250000)⟩, ⟨179, true, (93769/1000000)⟩, ⟨679, true, (4903/50000)⟩, ⟨456, true, (182669/1000000)⟩, ⟨36, false, (352269/1000000)⟩, ⟨378, false, (51357/100000)⟩, ⟨469, true, (158441/1000000)⟩, ⟨467, true, (138989/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [76, 96, 65, 123, 128, 50, 116], ⟨237, true, (50919/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [75, 8, 72, 114, 128, 50, 123], ⟨16, true, (94189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [86, 5, 107, 41, 1, 60, 113], ⟨267, true, (135791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [87, 6, 108, 42, 17, 83], ⟨156, false, (526013/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [18, 102, 19, 108, 29, 25], ⟨578, true, (47219/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [88, 42, 18, 110, 133, 67, 66], ⟨26, true, (19667/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [89, 43, 19, 111, 132, 37], ⟨36, true, (77923/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [90, 44, 20, 112, 124, 63, 62], ⟨126, true, (48481/250000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (48481/250000)⟩, ⟨36, true, (77923/500000)⟩, ⟨26, true, (19667/100000)⟩, ⟨578, true, (47219/500000)⟩, ⟨156, false, (526013/1000000)⟩, ⟨267, true, (135791/1000000)⟩, ⟨16, true, (94189/1000000)⟩, ⟨237, true, (50919/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨126, true, (48481/250000)⟩, ⟨36, true, (77923/500000)⟩, ⟨26, true, (19667/100000)⟩, ⟨578, true, (47219/500000)⟩, ⟨156, false, (526013/1000000)⟩, ⟨267, true, (135791/1000000)⟩, ⟨16, true, (94189/1000000)⟩, ⟨678, true, (25557/250000)⟩, ⟨179, true, (93769/1000000)⟩, ⟨679, true, (4903/50000)⟩, ⟨456, true, (182669/1000000)⟩, ⟨36, false, (352269/1000000)⟩, ⟨378, false, (51357/100000)⟩, ⟨469, true, (158441/1000000)⟩, ⟨467, true, (138989/1000000)⟩, ⟨146, true, (39109/250000)⟩, ⟨457, true, (9331/100000)⟩, ⟨367, true, (101149/1000000)⟩, ⟨137, false, (89193/200000)⟩, ⟨169, true, (9447/100000)⟩, ⟨368, true, (130313/1000000)⟩, ⟨135, false, (161217/250000)⟩, ⟨69, true, (33751/250000)⟩, ⟨59, true, (1832/15625)⟩, ⟨39, true, (30097/250000)⟩, ⟨78, true, (139569/1000000)⟩, ⟨158, false, (208539/250000)⟩, ⟨138, true, (372093/1000000)⟩, ⟨359, true, (310321/1000000)⟩, ⟨259, true, (299763/1000000)⟩, ⟨58, false, (863201/1000000)⟩, ⟨34, true, (15699/40000)⟩, ⟨24, true, (51699/125000)⟩, ⟨568, true, (147897/1000000)⟩, ⟨256, true, (32819/250000)⟩, ⟨346, true, (96093/1000000)⟩, ⟨178, true, (104563/1000000)⟩, ⟨46, true, (3573/25000)⟩, ⟨47, true, (115987/1000000)⟩, ⟨369, true, (132467/1000000)⟩, ⟨156, true, (303433/1000000)⟩, ⟨289, true, (351689/1000000)⟩, ⟨56, true, (157409/500000)⟩, ⟨25, true, (44717/125000)⟩, ⟨167, true, (117433/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 35, 37, 41, 42, 45, 46, 47, 48, 49, 50, 51, 60, 62, 68, 70, 71, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [53, 33, 20, 73, 82, 29, 41], ⟨269, true, (181609/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [54, 34, 21, 74, 75, 28], ⟨136, true, (15621/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [55, 35, 22, 75, 55], ⟨568, false, (352269/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [56, 36, 23, 76, 55, 52], ⟨569, false, (287617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [54, 71, 73, 20, 36, 47, 97], ⟨27, true, (93787/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [55, 72, 74, 21, 36, 97, 96], ⟨37, true, (24367/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 73, 75, 22, 43, 48, 12], ⟨67, true, (137711/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 51, 72, 74, 77, 55, 75], ⟨478, true, (96651/1000000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (96651/1000000)⟩, ⟨67, true, (137711/1000000)⟩, ⟨37, true, (24367/125000)⟩, ⟨27, true, (93787/500000)⟩, ⟨569, false, (287617/500000)⟩, ⟨568, false, (352269/1000000)⟩, ⟨136, true, (15621/100000)⟩, ⟨269, true, (181609/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [4, 17, 72, 73, 98, 14, 96], ⟨17, true, (11649/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [58, 70, 73, 12, 49, 72, 28], ⟨167, true, (120839/1000000)⟩⟩, ⟨.polynomial 41, [12, 47, 91], ⟨24, true, (43259/100000)⟩⟩, ⟨.polynomial 42, [6, 100, 90], ⟨25, true, (186787/500000)⟩⟩, ⟨.polynomial 43, [14, 99, 89], ⟨28, true, (38267/100000)⟩⟩, ⟨.polynomial 87, [14, 50, 48], ⟨34, true, (394859/1000000)⟩⟩, ⟨.polynomial 0, [15, 101, 34], ⟨38, true, (379159/1000000)⟩⟩, ⟨.polynomial 88, [53, 104, 31], ⟨45, true, (302297/1000000)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (302297/1000000)⟩, ⟨38, true, (379159/1000000)⟩, ⟨34, true, (394859/1000000)⟩, ⟨28, true, (38267/100000)⟩, ⟨25, true, (186787/500000)⟩, ⟨24, true, (43259/100000)⟩, ⟨167, true, (120839/1000000)⟩, ⟨17, true, (11649/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [105, 9, 81], ⟨56, true, (323711/1000000)⟩⟩, ⟨.polynomial 45, [106, 42, 20], ⟨58, true, (327007/1000000)⟩⟩, ⟨.polynomial 46, [99, 52, 28], ⟨245, true, (81389/200000)⟩⟩, ⟨.polynomial 47, [100, 19, 34], ⟨124, true, (2771/6250)⟩⟩, ⟨.polynomial 48, [101, 25, 34], ⟨247, true, (18389/50000)⟩⟩, ⟨.polynomial 49, [102, 20, 34], ⟨249, true, (8661/20000)⟩⟩, ⟨.polynomial 89, [27, 99, 29], ⟨278, true, (331019/1000000)⟩⟩, ⟨.polynomial 52, [100, 22, 85], ⟨289, true, (367609/1000000)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (367609/1000000)⟩, ⟨278, true, (331019/1000000)⟩, ⟨249, true, (8661/20000)⟩, ⟨247, true, (18389/50000)⟩, ⟨124, true, (2771/6250)⟩, ⟨245, true, (81389/200000)⟩, ⟨58, true, (327007/1000000)⟩, ⟨56, true, (323711/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [59, 97, 34], ⟨345, true, (185881/500000)⟩⟩, ⟨.polynomial 90, [60, 64, 38], ⟨349, true, (387001/1000000)⟩⟩, ⟨.polynomial 55, [99, 46, 59], ⟨358, true, (37121/100000)⟩⟩, ⟨.polynomial 56, [25, 47, 90], ⟨138, true, (379523/1000000)⟩⟩, ⟨.polynomial 57, [45, 48, 35], ⟨378, true, (33369/100000)⟩⟩, ⟨.polynomial 58, [49, 68, 91], ⟨389, true, (17789/50000)⟩⟩, ⟨.polynomial 91, [46, 99, 97], ⟨145, true, (27931/100000)⟩⟩, ⟨.polynomial 59, [98, 96, 21], ⟨156, true, (306839/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (306839/1000000)⟩, ⟨145, true, (27931/100000)⟩, ⟨389, true, (17789/50000)⟩, ⟨378, true, (33369/100000)⟩, ⟨138, true, (379523/1000000)⟩, ⟨358, true, (37121/100000)⟩, ⟨349, true, (387001/1000000)⟩, ⟨345, true, (185881/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 92, [99, 35, 68], ⟨158, true, (292001/1000000)⟩⟩, ⟨.polynomial 60, [98, 97, 42], ⟨569, true, (14203/50000)⟩⟩, ⟨.polynomial 93, [37, 98, 95], ⟨589, true, (140219/500000)⟩⟩, ⟨.polynomial 1, [129, 108, 127, 119, 46], ⟨235, true, (136599/1000000)⟩⟩, ⟨.polynomial 4, [112, 106, 111, 5, 90], ⟨148, true, (22741/200000)⟩⟩, ⟨.polynomial 94, [21, 116, 126, 18, 96], ⟨457, true, (95593/1000000)⟩⟩, ⟨.polynomial 95, [110, 5, 11, 105, 59], ⟨578, true, (19129/200000)⟩⟩, ⟨.polynomial 61, [130, 108, 30, 115, 57], ⟨14, true, (108083/1000000)⟩⟩]
def state23 : List Endpoint := [⟨14, true, (108083/1000000)⟩, ⟨578, true, (19129/200000)⟩, ⟨457, true, (95593/1000000)⟩, ⟨148, true, (22741/200000)⟩, ⟨235, true, (136599/1000000)⟩, ⟨589, true, (140219/500000)⟩, ⟨569, true, (14203/50000)⟩, ⟨158, true, (292001/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 96, [131, 76, 31, 12, 58], ⟨18, true, (101113/1000000)⟩⟩, ⟨.polynomial 62, [117, 49, 112, 110, 59], ⟨149, true, (13579/125000)⟩⟩, ⟨.polynomial 97, [14, 50, 113, 78, 60], ⟨189, true, (25401/250000)⟩⟩, ⟨.polynomial 98, [45, 116, 26, 127, 54], ⟨256, true, (68691/500000)⟩⟩, ⟨.polynomial 63, [29, 114, 26, 119, 97], ⟨48, true, (114099/1000000)⟩⟩, ⟨.polynomial 64, [120, 10, 15, 115, 98], ⟨489, true, (102797/1000000)⟩⟩, ⟨.polynomial 99, [23, 69, 107, 34, 22, 135, 76], ⟨279, true, (7801/62500)⟩⟩, ⟨.polynomial 100, [18, 70, 108, 139, 17, 136, 77], ⟨379, true, (64691/500000)⟩⟩]
def state24 : List Endpoint := [⟨379, true, (64691/500000)⟩, ⟨279, true, (7801/62500)⟩, ⟨489, true, (102797/1000000)⟩, ⟨48, true, (114099/1000000)⟩, ⟨256, true, (68691/500000)⟩, ⟨189, true, (25401/250000)⟩, ⟨149, true, (13579/125000)⟩, ⟨18, true, (101113/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨379, true, (64691/500000)⟩, ⟨279, true, (7801/62500)⟩, ⟨489, true, (102797/1000000)⟩, ⟨48, true, (114099/1000000)⟩, ⟨256, true, (68691/500000)⟩, ⟨189, true, (25401/250000)⟩, ⟨149, true, (13579/125000)⟩, ⟨18, true, (101113/1000000)⟩, ⟨14, true, (108083/1000000)⟩, ⟨578, true, (19129/200000)⟩, ⟨457, true, (95593/1000000)⟩, ⟨148, true, (22741/200000)⟩, ⟨235, true, (136599/1000000)⟩, ⟨569, true, (14203/50000)⟩, ⟨158, true, (292001/1000000)⟩, ⟨156, true, (306839/1000000)⟩, ⟨145, true, (27931/100000)⟩, ⟨389, true, (17789/50000)⟩, ⟨138, true, (379523/1000000)⟩, ⟨358, true, (37121/100000)⟩, ⟨349, true, (387001/1000000)⟩, ⟨345, true, (185881/500000)⟩, ⟨249, true, (8661/20000)⟩, ⟨247, true, (18389/50000)⟩, ⟨124, true, (2771/6250)⟩, ⟨245, true, (81389/200000)⟩, ⟨56, true, (323711/1000000)⟩, ⟨38, true, (379159/1000000)⟩, ⟨34, true, (394859/1000000)⟩, ⟨28, true, (38267/100000)⟩, ⟨25, true, (186787/500000)⟩, ⟨24, true, (43259/100000)⟩, ⟨167, true, (120839/1000000)⟩, ⟨17, true, (11649/125000)⟩, ⟨478, true, (96651/1000000)⟩, ⟨67, true, (137711/1000000)⟩, ⟨37, true, (24367/125000)⟩, ⟨27, true, (93787/500000)⟩, ⟨569, false, (287617/500000)⟩, ⟨568, false, (352269/1000000)⟩, ⟨269, true, (181609/1000000)⟩, ⟨126, true, (48481/250000)⟩, ⟨26, true, (19667/100000)⟩, ⟨156, false, (526013/1000000)⟩, ⟨267, true, (135791/1000000)⟩, ⟨179, true, (93769/1000000)⟩, ⟨456, true, (182669/1000000)⟩, ⟨36, false, (352269/1000000)⟩, ⟨378, false, (51357/100000)⟩, ⟨137, false, (89193/200000)⟩, ⟨368, true, (130313/1000000)⟩, ⟨135, false, (161217/250000)⟩, ⟨69, true, (33751/250000)⟩, ⟨59, true, (1832/15625)⟩, ⟨39, true, (30097/250000)⟩, ⟨158, false, (208539/250000)⟩, ⟨359, true, (310321/1000000)⟩, ⟨568, true, (147897/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 52, 53, 56, 58, 59, 60, 66, 68, 69, 70, 71, 72, 74, 76, 81, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 101, [14, 54, 18, 53, 19, 98, 51], ⟨89, true, (3541/20000)⟩⟩, ⟨.polynomial 10, [103, 92, 85, 32, 27, 97, 68], ⟨36, true, (7957/50000)⟩⟩, ⟨.polynomial 102, [99, 24, 1, 93, 54, 92, 74], ⟨689, true, (100427/1000000)⟩⟩, ⟨.polynomial 12, [88, 94, 18, 99, 87, 27, 70], ⟨136, true, (158317/1000000)⟩⟩, ⟨.polynomial 13, [88, 26, 17, 100, 60, 95, 71], ⟨369, true, (138479/1000000)⟩⟩, ⟨.polynomial 103, [86, 99, 24, 96, 91, 9, 71], ⟨268, true, (48601/500000)⟩⟩, ⟨.polynomial 66, [14, 89, 86, 108, 39, 27, 57], ⟨47, true, (130519/1000000)⟩⟩, ⟨.polynomial 15, [86, 109, 104, 28, 10, 91, 72], ⟨46, true, (73539/500000)⟩⟩]
def state25 : List Endpoint := [⟨46, true, (73539/500000)⟩, ⟨47, true, (130519/1000000)⟩, ⟨268, true, (48601/500000)⟩, ⟨369, true, (138479/1000000)⟩, ⟨136, true, (158317/1000000)⟩, ⟨689, true, (100427/1000000)⟩, ⟨36, true, (7957/50000)⟩, ⟨89, true, (3541/20000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 20, [81, 93, 13, 91, 53, 27, 72], ⟨178, true, (55597/500000)⟩⟩, ⟨.polynomial 67, [113, 88, 102, 1, 36, 100, 79], ⟨346, true, (100053/1000000)⟩⟩, ⟨.polynomial 68, [114, 67, 103, 36, 39, 94, 79], ⟨256, true, (13803/100000)⟩⟩, ⟨.polynomial 104, [42, 89, 36, 44, 41, 91, 79], ⟨127, true, (163619/1000000)⟩⟩, ⟨.polynomial 105, [40, 57, 32, 45, 66, 92, 61], ⟨49, true, (188999/1000000)⟩⟩, ⟨.polynomial 106, [40, 58, 30, 46, 67, 4, 62], ⟨89, true, (36817/200000)⟩⟩, ⟨.polynomial 69, [35, 88, 30, 64, 99, 93, 74], ⟨568, true, (153179/1000000)⟩⟩, ⟨.polynomial 107, [117, 60, 115, 15, 116, 90, 66], ⟨79, true, (11723/125000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (11723/125000)⟩, ⟨568, true, (153179/1000000)⟩, ⟨89, true, (36817/200000)⟩, ⟨49, true, (188999/1000000)⟩, ⟨127, true, (163619/1000000)⟩, ⟨256, true, (13803/100000)⟩, ⟨346, true, (100053/1000000)⟩, ⟨178, true, (55597/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [101, 89, 34, 91, 35, 61, 71], ⟨379, true, (131359/1000000)⟩⟩, ⟨.polynomial 25, [59, 9, 108], ⟨24, true, (109187/250000)⟩⟩, ⟨.polynomial 27, [60, 115, 12], ⟨28, true, (48359/125000)⟩⟩, ⟨.polynomial 28, [17, 11, 9], ⟨34, true, (406271/1000000)⟩⟩, ⟨.polynomial 72, [67, 79, 104], ⟨35, false, (856269/1000000)⟩⟩, ⟨.polynomial 29, [19, 118, 71], ⟨38, true, (382453/1000000)⟩⟩, ⟨.polynomial 73, [15, 121, 32], ⟨45, true, (39889/125000)⟩⟩, ⟨.polynomial 75, [114, 12, 69], ⟨245, true, (413699/1000000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (413699/1000000)⟩, ⟨45, true, (39889/125000)⟩, ⟨38, true, (382453/1000000)⟩, ⟨35, false, (856269/1000000)⟩, ⟨34, true, (406271/1000000)⟩, ⟨28, true, (48359/125000)⟩, ⟨24, true, (109187/250000)⟩, ⟨379, true, (131359/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [113, 12, 102], ⟨125, true, (349619/1000000)⟩⟩, ⟨.polynomial 32, [14, 19, 10], ⟨258, true, (388411/1000000)⟩⟩, ⟨.polynomial 76, [115, 27, 101], ⟨259, true, (9713/31250)⟩⟩, ⟨.polynomial 33, [68, 21, 101], ⟨128, true, (192063/500000)⟩⟩, ⟨.polynomial 34, [22, 68, 25], ⟨289, true, (189619/500000)⟩⟩, ⟨.polynomial 35, [19, 113, 75], ⟨345, true, (187861/500000)⟩⟩, ⟨.polynomial 77, [114, 80, 15], ⟨358, true, (94123/250000)⟩⟩, ⟨.polynomial 36, [114, 14, 106], ⟨359, true, (317359/1000000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (317359/1000000)⟩, ⟨358, true, (94123/250000)⟩, ⟨345, true, (187861/500000)⟩, ⟨289, true, (189619/500000)⟩, ⟨128, true, (192063/500000)⟩, ⟨259, true, (9713/31250)⟩, ⟨258, true, (388411/1000000)⟩, ⟨125, true, (349619/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨359, true, (317359/1000000)⟩, ⟨358, true, (94123/250000)⟩, ⟨345, true, (187861/500000)⟩, ⟨289, true, (189619/500000)⟩, ⟨128, true, (192063/500000)⟩, ⟨259, true, (9713/31250)⟩, ⟨258, true, (388411/1000000)⟩, ⟨125, true, (349619/1000000)⟩, ⟨245, true, (413699/1000000)⟩, ⟨45, true, (39889/125000)⟩, ⟨38, true, (382453/1000000)⟩, ⟨35, false, (856269/1000000)⟩, ⟨34, true, (406271/1000000)⟩, ⟨28, true, (48359/125000)⟩, ⟨24, true, (109187/250000)⟩, ⟨379, true, (131359/1000000)⟩, ⟨79, true, (11723/125000)⟩, ⟨568, true, (153179/1000000)⟩, ⟨89, true, (36817/200000)⟩, ⟨49, true, (188999/1000000)⟩, ⟨256, true, (13803/100000)⟩, ⟨346, true, (100053/1000000)⟩, ⟨178, true, (55597/500000)⟩, ⟨46, true, (73539/500000)⟩, ⟨47, true, (130519/1000000)⟩, ⟨268, true, (48601/500000)⟩, ⟨369, true, (138479/1000000)⟩, ⟨136, true, (158317/1000000)⟩, ⟨689, true, (100427/1000000)⟩, ⟨36, true, (7957/50000)⟩, ⟨489, true, (102797/1000000)⟩, ⟨149, true, (13579/125000)⟩, ⟨18, true, (101113/1000000)⟩, ⟨14, true, (108083/1000000)⟩, ⟨578, true, (19129/200000)⟩, ⟨457, true, (95593/1000000)⟩, ⟨148, true, (22741/200000)⟩, ⟨235, true, (136599/1000000)⟩, ⟨156, true, (306839/1000000)⟩, ⟨249, true, (8661/20000)⟩, ⟨247, true, (18389/50000)⟩, ⟨124, true, (2771/6250)⟩, ⟨56, true, (323711/1000000)⟩, ⟨25, true, (186787/500000)⟩, ⟨167, true, (120839/1000000)⟩, ⟨17, true, (11649/125000)⟩, ⟨478, true, (96651/1000000)⟩, ⟨67, true, (137711/1000000)⟩, ⟨37, true, (24367/125000)⟩, ⟨27, true, (93787/500000)⟩, ⟨569, false, (287617/500000)⟩, ⟨568, false, (352269/1000000)⟩, ⟨26, true, (19667/100000)⟩, ⟨156, false, (526013/1000000)⟩, ⟨267, true, (135791/1000000)⟩, ⟨378, false, (51357/100000)⟩, ⟨368, true, (130313/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 38, 39, 40, 41, 42, 43, 44, 47, 54, 55, 56, 58, 62, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 80, 82, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [27, 56, 72], ⟨138, true, (38163/100000)⟩⟩, ⟨.polynomial 108, [57, 27, 29], ⟨389, true, (369219/1000000)⟩⟩, ⟨.polynomial 109, [37, 80, 78], ⟨145, true, (281593/1000000)⟩⟩, ⟨.polynomial 79, [56, 54, 75], ⟨158, false, (392641/500000)⟩⟩, ⟨.polynomial 80, [80, 38, 26], ⟨158, true, (299839/1000000)⟩⟩, ⟨.polynomial 83, [15, 66], ⟨39, true, (124493/1000000)⟩⟩, ⟨.polynomial 85, [48, 56], ⟨69, true, (141687/1000000)⟩⟩, ⟨.polynomial 86, [6, 62], ⟨137, true, (95021/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (95021/500000)⟩, ⟨69, true, (141687/1000000)⟩, ⟨39, true, (124493/1000000)⟩, ⟨158, true, (299839/1000000)⟩, ⟨158, false, (392641/500000)⟩, ⟨145, true, (281593/1000000)⟩, ⟨389, true, (369219/1000000)⟩, ⟨138, true, (38163/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 39, [5], ⟨134, false, (718407/1000000)⟩⟩, ⟨.polynomial 40, [11], ⟨135, false, (312139/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 99, 33, 62, 20, 101, 94], ⟨368, true, (132013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [81, 100, 34, 63, 107, 97, 42], ⟨169, true, (19491/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [81, 99, 109, 61, 111, 105, 2], ⟨137, false, (17237/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [82, 100, 110, 62, 42, 105, 95], ⟨367, true, (50957/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [83, 101, 111, 63, 23, 22], ⟨457, true, (9877/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 40, 110, 67, 48, 56, 51], ⟨146, true, (10261/62500)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (10261/62500)⟩, ⟨457, true, (9877/100000)⟩, ⟨367, true, (50957/500000)⟩, ⟨137, false, (17237/40000)⟩, ⟨169, true, (19491/200000)⟩, ⟨368, true, (132013/1000000)⟩, ⟨135, false, (312139/500000)⟩, ⟨134, false, (718407/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [84, 41, 111, 68, 40, 56, 62], ⟨467, true, (73089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [85, 42, 112, 69, 36, 56, 47], ⟨469, true, (34143/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [29, 99, 115, 66, 85, 81], ⟨378, false, (128267/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [86, 8, 114, 48, 86], ⟨36, false, (350569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [87, 9, 115, 49, 29, 22, 99], ⟨456, true, (190541/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [88, 10, 116, 50, 37, 36, 92], ⟨679, true, (99377/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [89, 11, 117, 51, 40, 20], ⟨689, true, (101877/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [89, 8, 120, 47, 119, 54, 98], ⟨179, true, (47553/500000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (47553/500000)⟩, ⟨689, true, (101877/1000000)⟩, ⟨679, true, (99377/1000000)⟩, ⟨456, true, (190541/1000000)⟩, ⟨36, false, (350569/1000000)⟩, ⟨378, false, (128267/250000)⟩, ⟨469, true, (34143/200000)⟩, ⟨467, true, (73089/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [90, 9, 121, 48, 119, 101, 41], ⟨678, true, (104383/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [83, 99, 72, 122, 127, 62, 117], ⟨237, true, (103057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [83, 9, 80, 115, 127, 59, 71], ⟨16, true, (4823/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [91, 6, 109, 48, 1, 67, 114], ⟨267, true, (140727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [92, 7, 110, 49, 18, 88], ⟨156, false, (507893/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [19, 105, 21, 110, 30, 24], ⟨578, true, (50377/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [93, 47, 19, 112, 132, 73, 43], ⟨26, true, (204833/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [94, 48, 20, 113, 124, 38, 35], ⟨126, true, (39779/200000)⟩⟩]
def state32 : List Endpoint := [⟨126, true, (39779/200000)⟩, ⟨26, true, (204833/1000000)⟩, ⟨578, true, (50377/500000)⟩, ⟨156, false, (507893/1000000)⟩, ⟨267, true, (140727/1000000)⟩, ⟨16, true, (4823/50000)⟩, ⟨237, true, (103057/1000000)⟩, ⟨678, true, (104383/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨126, true, (39779/200000)⟩, ⟨26, true, (204833/1000000)⟩, ⟨578, true, (50377/500000)⟩, ⟨156, false, (507893/1000000)⟩, ⟨267, true, (140727/1000000)⟩, ⟨16, true, (4823/50000)⟩, ⟨678, true, (104383/1000000)⟩, ⟨179, true, (47553/500000)⟩, ⟨689, true, (101877/1000000)⟩, ⟨679, true, (99377/1000000)⟩, ⟨456, true, (190541/1000000)⟩, ⟨36, false, (350569/1000000)⟩, ⟨378, false, (128267/250000)⟩, ⟨469, true, (34143/200000)⟩, ⟨467, true, (73089/500000)⟩, ⟨146, true, (10261/62500)⟩, ⟨457, true, (9877/100000)⟩, ⟨367, true, (50957/500000)⟩, ⟨137, false, (17237/40000)⟩, ⟨169, true, (19491/200000)⟩, ⟨368, true, (132013/1000000)⟩, ⟨135, false, (312139/500000)⟩, ⟨134, false, (718407/1000000)⟩, ⟨69, true, (141687/1000000)⟩, ⟨39, true, (124493/1000000)⟩, ⟨158, false, (392641/500000)⟩, ⟨138, true, (38163/100000)⟩, ⟨359, true, (317359/1000000)⟩, ⟨289, true, (189619/500000)⟩, ⟨128, true, (192063/500000)⟩, ⟨259, true, (9713/31250)⟩, ⟨258, true, (388411/1000000)⟩, ⟨125, true, (349619/1000000)⟩, ⟨38, true, (382453/1000000)⟩, ⟨34, true, (406271/1000000)⟩, ⟨24, true, (109187/250000)⟩, ⟨568, true, (153179/1000000)⟩, ⟨256, true, (13803/100000)⟩, ⟨346, true, (100053/1000000)⟩, ⟨178, true, (55597/500000)⟩, ⟨46, true, (73539/500000)⟩, ⟨47, true, (130519/1000000)⟩, ⟨268, true, (48601/500000)⟩, ⟨369, true, (138479/1000000)⟩, ⟨36, true, (7957/50000)⟩, ⟨18, true, (101113/1000000)⟩, ⟨148, true, (22741/200000)⟩, ⟨156, true, (306839/1000000)⟩, ⟨56, true, (323711/1000000)⟩, ⟨25, true, (186787/500000)⟩, ⟨167, true, (120839/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 31, 32, 35, 36, 37, 38, 39, 42, 44, 46, 49, 52, 53, 54, 55, 56, 57, 58, 61, 64, 68, 70, 74, 75, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [57, 36, 20, 76, 84, 30, 28], ⟨269, true, (94603/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [58, 37, 21, 77, 78, 27], ⟨136, true, (39751/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [59, 38, 22, 78, 59], ⟨568, false, (350569/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [60, 39, 23, 79, 59, 56], ⟨569, false, (57301/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 74, 76, 20, 39, 53, 99], ⟨27, true, (1551/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 75, 77, 21, 45, 53, 10], ⟨67, true, (35339/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 56, 74, 76, 79, 52, 77], ⟨478, true, (96791/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [60, 72, 74, 9, 101, 40, 31], ⟨37, true, (197779/1000000)⟩⟩]
def state33 : List Endpoint := [⟨37, true, (197779/1000000)⟩, ⟨478, true, (96791/1000000)⟩, ⟨67, true, (35339/250000)⟩, ⟨27, true, (1551/8000)⟩, ⟨569, false, (57301/100000)⟩, ⟨568, false, (350569/1000000)⟩, ⟨136, true, (39751/250000)⟩, ⟨269, true, (94603/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [61, 73, 75, 10, 100, 53, 98], ⟨17, true, (18813/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [62, 74, 76, 11, 41, 38, 89], ⟨127, true, (82477/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [63, 75, 77, 12, 57, 76, 29], ⟨167, true, (30431/250000)⟩⟩, ⟨.polynomial 41, [12, 51, 94], ⟨24, true, (444911/1000000)⟩⟩, ⟨.polynomial 42, [7, 103, 93], ⟨25, true, (3039/8000)⟩⟩, ⟨.polynomial 43, [14, 102, 55], ⟨28, true, (79007/200000)⟩⟩, ⟨.polynomial 0, [58, 103, 34], ⟨38, true, (384153/1000000)⟩⟩, ⟨.polynomial 88, [56, 106, 31], ⟨45, true, (322289/1000000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (322289/1000000)⟩, ⟨38, true, (384153/1000000)⟩, ⟨28, true, (79007/200000)⟩, ⟨25, true, (3039/8000)⟩, ⟨24, true, (444911/1000000)⟩, ⟨167, true, (30431/250000)⟩, ⟨127, true, (82477/500000)⟩, ⟨17, true, (18813/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 44, [107, 10, 84], ⟨56, true, (81839/250000)⟩⟩, ⟨.polynomial 46, [100, 54, 27], ⟨245, true, (421571/1000000)⟩⟩, ⟨.polynomial 47, [101, 18, 33], ⟨124, true, (456071/1000000)⟩⟩, ⟨.polynomial 48, [102, 23, 33], ⟨247, true, (75981/200000)⟩⟩, ⟨.polynomial 49, [103, 19, 33], ⟨249, true, (452921/1000000)⟩⟩, ⟨.polynomial 50, [102, 11, 91], ⟨125, true, (175477/500000)⟩⟩, ⟨.polynomial 51, [22, 64, 88], ⟨128, true, (389097/1000000)⟩⟩, ⟨.polynomial 53, [61, 99, 33], ⟨345, true, (191797/500000)⟩⟩]
def state35 : List Endpoint := [⟨345, true, (191797/500000)⟩, ⟨128, true, (389097/1000000)⟩, ⟨125, true, (175477/500000)⟩, ⟨249, true, (452921/1000000)⟩, ⟨247, true, (75981/200000)⟩, ⟨124, true, (456071/1000000)⟩, ⟨245, true, (421571/1000000)⟩, ⟨56, true, (81839/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 90, [62, 67, 37], ⟨349, true, (409247/1000000)⟩⟩, ⟨.polynomial 55, [101, 45, 61], ⟨358, true, (23637/62500)⟩⟩, ⟨.polynomial 56, [24, 46, 92], ⟨138, true, (384017/1000000)⟩⟩, ⟨.polynomial 57, [44, 47, 33], ⟨378, true, (33831/100000)⟩⟩, ⟨.polynomial 58, [48, 71, 36], ⟨389, true, (372369/1000000)⟩⟩, ⟨.polynomial 91, [45, 101, 99], ⟨145, true, (28477/100000)⟩⟩, ⟨.polynomial 59, [100, 98, 19], ⟨156, true, (76931/250000)⟩⟩, ⟨.polynomial 92, [101, 33, 70], ⟨158, true, (76237/250000)⟩⟩]
def state36 : List Endpoint := [⟨158, true, (76237/250000)⟩, ⟨156, true, (76931/250000)⟩, ⟨145, true, (28477/100000)⟩, ⟨389, true, (372369/1000000)⟩, ⟨378, true, (33831/100000)⟩, ⟨138, true, (384017/1000000)⟩, ⟨358, true, (23637/62500)⟩, ⟨349, true, (409247/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 60, [100, 99, 41], ⟨569, true, (285377/1000000)⟩⟩, ⟨.polynomial 93, [35, 100, 98], ⟨589, true, (143377/500000)⟩⟩, ⟨.polynomial 1, [130, 110, 128, 120, 45], ⟨235, true, (68631/500000)⟩⟩, ⟨.polynomial 110, [69, 108, 19, 113, 93], ⟨48, true, (117717/1000000)⟩⟩, ⟨.polynomial 4, [115, 109, 114, 6, 94], ⟨148, true, (114587/1000000)⟩⟩, ⟨.polynomial 94, [21, 118, 128, 19, 100], ⟨457, true, (100259/1000000)⟩⟩, ⟨.polynomial 95, [113, 6, 12, 108, 59], ⟨578, true, (12721/125000)⟩⟩, ⟨.polynomial 61, [132, 111, 30, 118, 57], ⟨14, true, (22543/200000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (22543/200000)⟩, ⟨578, true, (12721/125000)⟩, ⟨457, true, (100259/1000000)⟩, ⟨148, true, (114587/1000000)⟩, ⟨48, true, (117717/1000000)⟩, ⟨235, true, (68631/500000)⟩, ⟨589, true, (143377/500000)⟩, ⟨569, true, (285377/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨14, true, (22543/200000)⟩, ⟨578, true, (12721/125000)⟩, ⟨457, true, (100259/1000000)⟩, ⟨148, true, (114587/1000000)⟩, ⟨48, true, (117717/1000000)⟩, ⟨235, true, (68631/500000)⟩, ⟨589, true, (143377/500000)⟩, ⟨569, true, (285377/1000000)⟩, ⟨156, true, (76931/250000)⟩, ⟨145, true, (28477/100000)⟩, ⟨389, true, (372369/1000000)⟩, ⟨378, true, (33831/100000)⟩, ⟨138, true, (384017/1000000)⟩, ⟨358, true, (23637/62500)⟩, ⟨349, true, (409247/1000000)⟩, ⟨345, true, (191797/500000)⟩, ⟨128, true, (389097/1000000)⟩, ⟨125, true, (175477/500000)⟩, ⟨249, true, (452921/1000000)⟩, ⟨247, true, (75981/200000)⟩, ⟨124, true, (456071/1000000)⟩, ⟨245, true, (421571/1000000)⟩, ⟨56, true, (81839/250000)⟩, ⟨38, true, (384153/1000000)⟩, ⟨28, true, (79007/200000)⟩, ⟨25, true, (3039/8000)⟩, ⟨24, true, (444911/1000000)⟩, ⟨167, true, (30431/250000)⟩, ⟨17, true, (18813/200000)⟩, ⟨37, true, (197779/1000000)⟩, ⟨478, true, (96791/1000000)⟩, ⟨67, true, (35339/250000)⟩, ⟨27, true, (1551/8000)⟩, ⟨569, false, (57301/100000)⟩, ⟨568, false, (350569/1000000)⟩, ⟨269, true, (94603/500000)⟩, ⟨126, true, (39779/200000)⟩, ⟨26, true, (204833/1000000)⟩, ⟨156, false, (507893/1000000)⟩, ⟨267, true, (140727/1000000)⟩, ⟨678, true, (104383/1000000)⟩, ⟨179, true, (47553/500000)⟩, ⟨456, true, (190541/1000000)⟩, ⟨36, false, (350569/1000000)⟩, ⟨378, false, (128267/250000)⟩, ⟨146, true, (10261/62500)⟩, ⟨137, false, (17237/40000)⟩, ⟨169, true, (19491/200000)⟩, ⟨368, true, (132013/1000000)⟩, ⟨135, false, (312139/500000)⟩, ⟨134, false, (718407/1000000)⟩, ⟨69, true, (141687/1000000)⟩, ⟨39, true, (124493/1000000)⟩, ⟨158, false, (392641/500000)⟩, ⟨359, true, (317359/1000000)⟩, ⟨258, true, (388411/1000000)⟩, ⟨34, true, (406271/1000000)⟩, ⟨568, true, (153179/1000000)⟩, ⟨178, true, (55597/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 46, 47, 50, 51, 52, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 71, 74, 76, 79, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 96, [100, 58, 28, 12, 46], ⟨18, true, (53911/500000)⟩⟩, ⟨.polynomial 62, [87, 42, 82, 80, 47], ⟨149, true, (5687/50000)⟩⟩, ⟨.polynomial 97, [14, 43, 83, 60, 48], ⟨189, true, (87/800)⟩⟩, ⟨.polynomial 98, [40, 86, 25, 96, 46], ⟨256, true, (7059/50000)⟩⟩, ⟨.polynomial 64, [89, 10, 14, 84, 68], ⟨489, true, (53249/500000)⟩⟩, ⟨.polynomial 111, [52, 103, 12, 33, 81, 36, 43], ⟨79, true, (48291/500000)⟩⟩, ⟨.polynomial 112, [64, 58, 17, 103, 18, 0, 52], ⟨89, true, (47801/250000)⟩⟩, ⟨.polynomial 10, [108, 97, 90, 33, 29, 102, 73], ⟨36, true, (40323/250000)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (40323/250000)⟩, ⟨89, true, (47801/250000)⟩, ⟨79, true, (48291/500000)⟩, ⟨489, true, (53249/500000)⟩, ⟨256, true, (7059/50000)⟩, ⟨189, true, (87/800)⟩, ⟨149, true, (5687/50000)⟩, ⟨18, true, (53911/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 102, [104, 26, 1, 98, 59, 97, 79], ⟨689, true, (105913/1000000)⟩⟩, ⟨.polynomial 12, [93, 99, 17, 104, 92, 29, 75], ⟨136, true, (3203/20000)⟩⟩, ⟨.polynomial 13, [93, 28, 17, 105, 64, 100, 76], ⟨369, true, (35571/250000)⟩⟩, ⟨.polynomial 103, [91, 104, 24, 101, 96, 7, 76], ⟨268, true, (1546/15625)⟩⟩, ⟨.polynomial 66, [12, 94, 91, 113, 40, 27, 61], ⟨47, true, (137817/1000000)⟩⟩, ⟨.polynomial 15, [91, 114, 109, 28, 17, 96, 77], ⟨46, true, (5983/40000)⟩⟩, ⟨.polynomial 20, [86, 98, 11, 96, 55, 27, 77], ⟨178, true, (113617/1000000)⟩⟩, ⟨.polynomial 67, [118, 93, 107, 1, 38, 105, 84], ⟨346, true, (101263/1000000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (101263/1000000)⟩, ⟨178, true, (113617/1000000)⟩, ⟨46, true, (5983/40000)⟩, ⟨47, true, (137817/1000000)⟩, ⟨268, true, (1546/15625)⟩, ⟨369, true, (35571/250000)⟩, ⟨136, true, (3203/20000)⟩, ⟨689, true, (105913/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [27, 92, 88, 100, 26, 93, 69], ⟨379, true, (33607/250000)⟩⟩, ⟨.polynomial 68, [120, 74, 109, 39, 41, 100, 85], ⟨256, true, (14147/100000)⟩⟩, ⟨.polynomial 113, [121, 19, 110, 116, 41, 106, 87], ⟨357, true, (93539/1000000)⟩⟩, ⟨.polynomial 104, [45, 96, 40, 47, 44, 98, 86], ⟨127, true, (168637/1000000)⟩⟩, ⟨.polynomial 105, [76, 61, 34, 48, 72, 99, 66], ⟨49, true, (41173/200000)⟩⟩, ⟨.polynomial 106, [44, 62, 31, 49, 73, 6, 67], ⟨89, true, (198889/1000000)⟩⟩, ⟨.polynomial 69, [37, 95, 31, 70, 106, 100, 72], ⟨568, true, (2452/15625)⟩⟩, ⟨.polynomial 107, [124, 64, 122, 6, 123, 97, 72], ⟨79, true, (49269/500000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (49269/500000)⟩, ⟨568, true, (2452/15625)⟩, ⟨89, true, (198889/1000000)⟩, ⟨49, true, (41173/200000)⟩, ⟨127, true, (168637/1000000)⟩, ⟨357, true, (93539/1000000)⟩, ⟨256, true, (14147/100000)⟩, ⟨379, true, (33607/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 70, [41, 96, 40, 98, 79, 65, 77], ⟨279, true, (33671/250000)⟩⟩, ⟨.polynomial 71, [109, 97, 37, 99, 38, 66, 78], ⟨379, true, (28309/200000)⟩⟩, ⟨.polynomial 25, [63, 12, 116], ⟨24, true, (27963/62500)⟩⟩, ⟨.polynomial 27, [64, 123, 15], ⟨28, true, (396777/1000000)⟩⟩, ⟨.polynomial 28, [20, 14, 12], ⟨34, true, (41213/100000)⟩⟩, ⟨.polynomial 72, [72, 89, 112], ⟨35, false, (854569/1000000)⟩⟩, ⟨.polynomial 29, [22, 126, 78], ⟨38, true, (77261/200000)⟩⟩, ⟨.polynomial 73, [18, 129, 33], ⟨45, true, (82769/250000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (82769/250000)⟩, ⟨38, true, (77261/200000)⟩, ⟨35, false, (854569/1000000)⟩, ⟨34, true, (41213/100000)⟩, ⟨28, true, (396777/1000000)⟩, ⟨24, true, (27963/62500)⟩, ⟨379, true, (28309/200000)⟩, ⟨279, true, (33671/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨45, true, (82769/250000)⟩, ⟨38, true, (77261/200000)⟩, ⟨35, false, (854569/1000000)⟩, ⟨34, true, (41213/100000)⟩, ⟨28, true, (396777/1000000)⟩, ⟨24, true, (27963/62500)⟩, ⟨379, true, (28309/200000)⟩, ⟨279, true, (33671/250000)⟩, ⟨79, true, (49269/500000)⟩, ⟨568, true, (2452/15625)⟩, ⟨89, true, (198889/1000000)⟩, ⟨49, true, (41173/200000)⟩, ⟨127, true, (168637/1000000)⟩, ⟨357, true, (93539/1000000)⟩, ⟨256, true, (14147/100000)⟩, ⟨346, true, (101263/1000000)⟩, ⟨178, true, (113617/1000000)⟩, ⟨46, true, (5983/40000)⟩, ⟨47, true, (137817/1000000)⟩, ⟨268, true, (1546/15625)⟩, ⟨369, true, (35571/250000)⟩, ⟨136, true, (3203/20000)⟩, ⟨689, true, (105913/1000000)⟩, ⟨36, true, (40323/250000)⟩, ⟨489, true, (53249/500000)⟩, ⟨149, true, (5687/50000)⟩, ⟨18, true, (53911/500000)⟩, ⟨14, true, (22543/200000)⟩, ⟨578, true, (12721/125000)⟩, ⟨457, true, (100259/1000000)⟩, ⟨148, true, (114587/1000000)⟩, ⟨235, true, (68631/500000)⟩, ⟨156, true, (76931/250000)⟩, ⟨249, true, (452921/1000000)⟩, ⟨247, true, (75981/200000)⟩, ⟨124, true, (456071/1000000)⟩, ⟨56, true, (81839/250000)⟩, ⟨25, true, (3039/8000)⟩, ⟨167, true, (30431/250000)⟩, ⟨17, true, (18813/200000)⟩, ⟨37, true, (197779/1000000)⟩, ⟨478, true, (96791/1000000)⟩, ⟨67, true, (35339/250000)⟩, ⟨27, true, (1551/8000)⟩, ⟨569, false, (57301/100000)⟩, ⟨568, false, (350569/1000000)⟩, ⟨269, true, (94603/500000)⟩, ⟨126, true, (39779/200000)⟩, ⟨26, true, (204833/1000000)⟩, ⟨156, false, (507893/1000000)⟩, ⟨267, true, (140727/1000000)⟩, ⟨678, true, (104383/1000000)⟩, ⟨456, true, (190541/1000000)⟩, ⟨378, false, (128267/250000)⟩, ⟨146, true, (10261/62500)⟩, ⟨368, true, (132013/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31, 32, 33, 34, 35, 37, 40, 50, 51, 52, 54, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 77, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 75, [85, 14, 52], ⟨245, true, (425011/1000000)⟩⟩, ⟨.polynomial 31, [84, 13, 75], ⟨125, true, (354637/1000000)⟩⟩, ⟨.polynomial 32, [16, 21, 11], ⟨258, true, (198671/500000)⟩⟩, ⟨.polynomial 76, [86, 10, 74], ⟨259, true, (80171/250000)⟩⟩, ⟨.polynomial 33, [51, 23, 74], ⟨128, true, (390839/1000000)⟩⟩, ⟨.polynomial 114, [55, 24, 56], ⟨278, true, (172027/500000)⟩⟩, ⟨.polynomial 34, [25, 52, 28], ⟨289, true, (394063/1000000)⟩⟩, ⟨.polynomial 35, [22, 86, 59], ⟨345, true, (96201/250000)⟩⟩]
def state42 : List Endpoint := [⟨345, true, (96201/250000)⟩, ⟨289, true, (394063/1000000)⟩, ⟨278, true, (172027/500000)⟩, ⟨128, true, (390839/1000000)⟩, ⟨259, true, (80171/250000)⟩, ⟨258, true, (198671/500000)⟩, ⟨125, true, (354637/1000000)⟩, ⟨245, true, (425011/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 115, [23, 29, 62], ⟨134, true, (425589/1000000)⟩⟩, ⟨.polynomial 77, [88, 64, 18], ⟨358, true, (381941/1000000)⟩⟩, ⟨.polynomial 36, [23, 16, 81], ⟨359, true, (82021/250000)⟩⟩, ⟨.polynomial 78, [32, 66, 81], ⟨138, true, (385163/1000000)⟩⟩, ⟨.polynomial 108, [67, 32, 34], ⟨389, true, (38021/100000)⟩⟩, ⟨.polynomial 109, [42, 89, 87], ⟨145, true, (286259/1000000)⟩⟩, ⟨.polynomial 79, [63, 59, 84], ⟨158, false, (382731/500000)⟩⟩, ⟨.polynomial 80, [89, 43, 31], ⟨158, true, (61677/200000)⟩⟩]
def state43 : List Endpoint := [⟨158, true, (61677/200000)⟩, ⟨158, false, (382731/500000)⟩, ⟨145, true, (286259/1000000)⟩, ⟨389, true, (38021/100000)⟩, ⟨138, true, (385163/1000000)⟩, ⟨359, true, (82021/250000)⟩, ⟨358, true, (381941/1000000)⟩, ⟨134, true, (425589/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 116, [10, 82], ⟨78, true, (6019/40000)⟩⟩, ⟨.polynomial 83, [18, 76], ⟨39, true, (125747/1000000)⟩⟩, ⟨.polynomial 85, [54, 62], ⟨69, true, (28799/200000)⟩⟩, ⟨.polynomial 86, [7, 72], ⟨137, true, (191991/1000000)⟩⟩, ⟨.polynomial 39, [6], ⟨134, false, (713741/1000000)⟩⟩, ⟨.polynomial 39, [12], ⟨145, false, (574411/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨135, false, (153799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 108, 40, 71, 24, 110, 104], ⟨368, true, (33133/250000)⟩⟩]
def state44 : List Endpoint := [⟨368, true, (33133/250000)⟩, ⟨135, false, (153799/250000)⟩, ⟨145, false, (574411/1000000)⟩, ⟨134, false, (713741/1000000)⟩, ⟨137, true, (191991/1000000)⟩, ⟨69, true, (28799/200000)⟩, ⟨39, true, (125747/1000000)⟩, ⟨78, true, (6019/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [92, 109, 41, 72, 116, 106, 49], ⟨169, true, (24789/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [92, 108, 118, 68, 120, 114, 2], ⟨137, false, (424291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [93, 109, 119, 69, 49, 114, 105], ⟨367, true, (25551/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [94, 110, 120, 70, 27, 26], ⟨457, true, (101907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 47, 119, 76, 55, 63, 58], ⟨146, true, (168859/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 48, 120, 77, 47, 63, 70], ⟨467, true, (149587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [96, 49, 121, 78, 41, 63, 54], ⟨469, true, (5611/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [33, 44, 124, 71, 96, 92], ⟨378, false, (32059/62500)⟩⟩]
def state45 : List Endpoint := [⟨378, false, (32059/62500)⟩, ⟨469, true, (5611/31250)⟩, ⟨467, true, (149587/1000000)⟩, ⟨146, true, (168859/1000000)⟩, ⟨457, true, (101907/1000000)⟩, ⟨367, true, (25551/250000)⟩, ⟨137, false, (424291/1000000)⟩, ⟨169, true, (24789/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [97, 8, 123, 55, 97], ⟨36, false, (7001/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [98, 9, 124, 56, 33, 25, 110], ⟨456, true, (194967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [99, 10, 125, 57, 42, 40, 103], ⟨679, true, (51059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [100, 11, 126, 58, 45, 22], ⟨689, true, (26807/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [100, 8, 129, 54, 128, 61, 109], ⟨179, true, (19159/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [101, 9, 130, 55, 128, 112, 46], ⟨678, true, (13221/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [95, 110, 80, 131, 136, 69, 126], ⟨237, true, (2587/25000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [95, 9, 89, 124, 136, 66, 78], ⟨16, true, (97813/1000000)⟩⟩]
def state46 : List Endpoint := [⟨16, true, (97813/1000000)⟩, ⟨237, true, (2587/25000)⟩, ⟨678, true, (13221/125000)⟩, ⟨179, true, (19159/200000)⟩, ⟨689, true, (26807/250000)⟩, ⟨679, true, (51059/500000)⟩, ⟨456, true, (194967/1000000)⟩, ⟨36, false, (7001/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨16, true, (97813/1000000)⟩, ⟨237, true, (2587/25000)⟩, ⟨678, true, (13221/125000)⟩, ⟨179, true, (19159/200000)⟩, ⟨689, true, (26807/250000)⟩, ⟨679, true, (51059/500000)⟩, ⟨456, true, (194967/1000000)⟩, ⟨36, false, (7001/20000)⟩, ⟨378, false, (32059/62500)⟩, ⟨469, true, (5611/31250)⟩, ⟨467, true, (149587/1000000)⟩, ⟨146, true, (168859/1000000)⟩, ⟨457, true, (101907/1000000)⟩, ⟨367, true, (25551/250000)⟩, ⟨137, false, (424291/1000000)⟩, ⟨169, true, (24789/250000)⟩, ⟨368, true, (33133/250000)⟩, ⟨135, false, (153799/250000)⟩, ⟨145, false, (574411/1000000)⟩, ⟨134, false, (713741/1000000)⟩, ⟨137, true, (191991/1000000)⟩, ⟨69, true, (28799/200000)⟩, ⟨39, true, (125747/1000000)⟩, ⟨78, true, (6019/40000)⟩, ⟨158, true, (61677/200000)⟩, ⟨158, false, (382731/500000)⟩, ⟨359, true, (82021/250000)⟩, ⟨358, true, (381941/1000000)⟩, ⟨289, true, (394063/1000000)⟩, ⟨128, true, (390839/1000000)⟩, ⟨259, true, (80171/250000)⟩, ⟨258, true, (198671/500000)⟩, ⟨125, true, (354637/1000000)⟩, ⟨38, true, (77261/200000)⟩, ⟨34, true, (41213/100000)⟩, ⟨28, true, (396777/1000000)⟩, ⟨24, true, (27963/62500)⟩, ⟨379, true, (28309/200000)⟩, ⟨568, true, (2452/15625)⟩, ⟨357, true, (93539/1000000)⟩, ⟨256, true, (14147/100000)⟩, ⟨346, true, (101263/1000000)⟩, ⟨178, true, (113617/1000000)⟩, ⟨46, true, (5983/40000)⟩, ⟨47, true, (137817/1000000)⟩, ⟨268, true, (1546/15625)⟩, ⟨369, true, (35571/250000)⟩, ⟨136, true, (3203/20000)⟩, ⟨36, true, (40323/250000)⟩, ⟨18, true, (53911/500000)⟩, ⟨148, true, (114587/1000000)⟩, ⟨235, true, (68631/500000)⟩, ⟨156, true, (76931/250000)⟩, ⟨247, true, (75981/200000)⟩, ⟨56, true, (81839/250000)⟩, ⟨25, true, (3039/8000)⟩, ⟨167, true, (30431/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 33, 35, 36, 37, 38, 41, 43, 44, 45, 46, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 66, 70, 71, 72, 74, 76, 77, 78, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [63, 6, 80, 41, 1, 53, 84], ⟨267, true, (71453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [64, 7, 81, 42, 18, 19], ⟨156, false, (250187/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [19, 77, 22, 41, 29, 26], ⟨578, true, (104627/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [65, 41, 19, 83, 102, 58, 38], ⟨26, true, (104069/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [66, 42, 20, 84, 94, 36, 33], ⟨126, true, (201367/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [67, 43, 21, 85, 92, 35, 33], ⟨269, true, (19407/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [68, 44, 22, 86, 68], ⟨568, false, (7001/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [69, 45, 23, 87, 68, 66], ⟨569, false, (572331/1000000)⟩⟩]
def state47 : List Endpoint := [⟨569, false, (572331/1000000)⟩, ⟨568, false, (7001/20000)⟩, ⟨269, true, (19407/100000)⟩, ⟨126, true, (201367/1000000)⟩, ⟨26, true, (104069/500000)⟩, ⟨578, true, (104627/1000000)⟩, ⟨156, false, (250187/500000)⟩, ⟨267, true, (71453/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [26, 83, 85, 20, 44, 63, 106], ⟨27, true, (98413/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 84, 86, 21, 52, 63, 9], ⟨67, true, (143357/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [8, 66, 83, 85, 61, 100, 99], ⟨237, true, (103767/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 67, 84, 86, 89, 61, 87], ⟨478, true, (24253/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 82, 84, 9, 109, 45, 34], ⟨37, true, (199209/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [72, 83, 85, 10, 108, 62, 106], ⟨17, true, (94947/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [73, 84, 86, 11, 66, 85, 29], ⟨167, true, (30529/250000)⟩⟩, ⟨.polynomial 41, [11, 58, 101], ⟨24, true, (450713/1000000)⟩⟩]
def state48 : List Endpoint := [⟨24, true, (450713/1000000)⟩, ⟨167, true, (30529/250000)⟩, ⟨17, true, (94947/1000000)⟩, ⟨37, true, (199209/1000000)⟩, ⟨478, true, (24253/250000)⟩, ⟨237, true, (103767/1000000)⟩, ⟨67, true, (143357/1000000)⟩, ⟨27, true, (98413/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 42, [7, 110, 100], ⟨25, true, (191413/500000)⟩⟩, ⟨.polynomial 43, [13, 109, 62], ⟨28, true, (200041/500000)⟩⟩, ⟨.polynomial 0, [66, 110, 34], ⟨38, true, (48353/125000)⟩⟩, ⟨.polynomial 88, [63, 113, 31], ⟨45, true, (83181/250000)⟩⟩, ⟨.polynomial 44, [114, 10, 93], ⟨56, true, (329357/1000000)⟩⟩, ⟨.polynomial 45, [115, 44, 18], ⟨58, true, (174051/500000)⟩⟩, ⟨.polynomial 46, [108, 62, 28], ⟨245, true, (429437/1000000)⟩⟩, ⟨.polynomial 47, [109, 18, 34], ⟨124, true, (231613/500000)⟩⟩]
def state49 : List Endpoint := [⟨124, true, (231613/500000)⟩, ⟨245, true, (429437/1000000)⟩, ⟨58, true, (174051/500000)⟩, ⟨56, true, (329357/1000000)⟩, ⟨45, true, (83181/250000)⟩, ⟨38, true, (48353/125000)⟩, ⟨28, true, (200041/500000)⟩, ⟨25, true, (191413/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 48, [110, 23, 34], ⟨247, true, (385493/1000000)⟩⟩, ⟨.polynomial 49, [111, 19, 34], ⟨249, true, (233311/500000)⟩⟩, ⟨.polynomial 51, [21, 71, 97], ⟨128, true, (393311/1000000)⟩⟩, ⟨.polynomial 53, [68, 107, 33], ⟨345, true, (38923/100000)⟩⟩, ⟨.polynomial 117, [69, 75, 39], ⟨134, true, (6723/15625)⟩⟩, ⟨.polynomial 90, [70, 75, 38], ⟨349, true, (423099/1000000)⟩⟩, ⟨.polynomial 55, [110, 46, 68], ⟨358, true, (19123/50000)⟩⟩, ⟨.polynomial 56, [78, 47, 102], ⟨138, true, (192841/500000)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (192841/500000)⟩, ⟨358, true, (19123/50000)⟩, ⟨349, true, (423099/1000000)⟩, ⟨134, true, (6723/15625)⟩, ⟨345, true, (38923/100000)⟩, ⟨128, true, (393311/1000000)⟩, ⟨249, true, (233311/500000)⟩, ⟨247, true, (385493/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [45, 48, 34], ⟨378, true, (42563/125000)⟩⟩, ⟨.polynomial 58, [49, 79, 37], ⟨389, true, (95511/250000)⟩⟩, ⟨.polynomial 91, [46, 111, 109], ⟨145, true, (287907/1000000)⟩⟩, ⟨.polynomial 59, [110, 108, 20], ⟨156, true, (77029/250000)⟩⟩, ⟨.polynomial 92, [111, 33, 78], ⟨158, true, (77811/250000)⟩⟩, ⟨.polynomial 60, [110, 109, 42], ⟨569, true, (144059/500000)⟩⟩, ⟨.polynomial 93, [35, 110, 108], ⟨589, true, (290627/1000000)⟩⟩, ⟨.polynomial 1, [138, 119, 136, 128, 46], ⟨235, true, (27493/200000)⟩⟩]
def state51 : List Endpoint := [⟨235, true, (27493/200000)⟩, ⟨589, true, (290627/1000000)⟩, ⟨569, true, (144059/500000)⟩, ⟨158, true, (77811/250000)⟩, ⟨156, true, (77029/250000)⟩, ⟨145, true, (287907/1000000)⟩, ⟨389, true, (95511/250000)⟩, ⟨378, true, (42563/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨235, true, (27493/200000)⟩, ⟨589, true, (290627/1000000)⟩, ⟨569, true, (144059/500000)⟩, ⟨158, true, (77811/250000)⟩, ⟨156, true, (77029/250000)⟩, ⟨145, true, (287907/1000000)⟩, ⟨389, true, (95511/250000)⟩, ⟨378, true, (42563/125000)⟩, ⟨138, true, (192841/500000)⟩, ⟨358, true, (19123/50000)⟩, ⟨349, true, (423099/1000000)⟩, ⟨134, true, (6723/15625)⟩, ⟨345, true, (38923/100000)⟩, ⟨128, true, (393311/1000000)⟩, ⟨249, true, (233311/500000)⟩, ⟨247, true, (385493/1000000)⟩, ⟨124, true, (231613/500000)⟩, ⟨245, true, (429437/1000000)⟩, ⟨58, true, (174051/500000)⟩, ⟨56, true, (329357/1000000)⟩, ⟨45, true, (83181/250000)⟩, ⟨38, true, (48353/125000)⟩, ⟨28, true, (200041/500000)⟩, ⟨25, true, (191413/500000)⟩, ⟨24, true, (450713/1000000)⟩, ⟨167, true, (30529/250000)⟩, ⟨17, true, (94947/1000000)⟩, ⟨37, true, (199209/1000000)⟩, ⟨478, true, (24253/250000)⟩, ⟨237, true, (103767/1000000)⟩, ⟨67, true, (143357/1000000)⟩, ⟨27, true, (98413/500000)⟩, ⟨569, false, (572331/1000000)⟩, ⟨568, false, (7001/20000)⟩, ⟨269, true, (19407/100000)⟩, ⟨126, true, (201367/1000000)⟩, ⟨26, true, (104069/500000)⟩, ⟨156, false, (250187/500000)⟩, ⟨267, true, (71453/500000)⟩, ⟨179, true, (19159/200000)⟩, ⟨456, true, (194967/1000000)⟩, ⟨36, false, (7001/20000)⟩, ⟨378, false, (32059/62500)⟩, ⟨146, true, (168859/1000000)⟩, ⟨137, false, (424291/1000000)⟩, ⟨169, true, (24789/250000)⟩, ⟨368, true, (33133/250000)⟩, ⟨135, false, (153799/250000)⟩, ⟨134, false, (713741/1000000)⟩, ⟨69, true, (28799/200000)⟩, ⟨39, true, (125747/1000000)⟩, ⟨158, false, (382731/500000)⟩, ⟨359, true, (82021/250000)⟩, ⟨258, true, (198671/500000)⟩, ⟨125, true, (354637/1000000)⟩, ⟨34, true, (41213/100000)⟩, ⟨379, true, (28309/200000)⟩, ⟨568, true, (2452/15625)⟩, ⟨357, true, (93539/1000000)⟩, ⟨178, true, (113617/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 43, 46, 47, 48, 51, 54, 55, 56, 57, 59, 61, 62, 65, 66, 71, 72, 74, 77, 78, 79, 82, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 110, [55, 81, 20, 85, 66], ⟨48, true, (2407/20000)⟩⟩, ⟨.polynomial 4, [12, 82, 86, 6, 67], ⟨148, true, (2901/25000)⟩⟩, ⟨.polynomial 94, [22, 89, 99, 19, 73], ⟨457, true, (51363/500000)⟩⟩, ⟨.polynomial 95, [61, 6, 12, 81, 50], ⟨578, true, (5257/50000)⟩⟩, ⟨.polynomial 61, [103, 84, 30, 15, 48], ⟨14, true, (11667/100000)⟩⟩, ⟨.polynomial 96, [104, 64, 31, 13, 49], ⟨18, true, (11121/100000)⟩⟩, ⟨.polynomial 62, [17, 45, 88, 86, 50], ⟨149, true, (117529/1000000)⟩⟩, ⟨.polynomial 97, [15, 46, 89, 66, 51], ⟨189, true, (111981/1000000)⟩⟩]
def state52 : List Endpoint := [⟨189, true, (111981/1000000)⟩, ⟨149, true, (117529/1000000)⟩, ⟨18, true, (11121/100000)⟩, ⟨14, true, (11667/100000)⟩, ⟨578, true, (5257/50000)⟩, ⟨457, true, (51363/500000)⟩, ⟨148, true, (2901/25000)⟩, ⟨48, true, (2407/20000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 64, [93, 9, 14, 89, 73], ⟨489, true, (108687/1000000)⟩⟩, ⟨.polynomial 111, [54, 106, 11, 35, 86, 39, 46], ⟨79, true, (3117/31250)⟩⟩, ⟨.polynomial 8, [10, 105, 93, 32, 102, 28, 79], ⟨256, true, (143099/1000000)⟩⟩, ⟨.polynomial 112, [70, 61, 18, 107, 19, 1, 55], ⟨89, true, (7959/40000)⟩⟩, ⟨.polynomial 10, [112, 101, 95, 36, 31, 106, 79], ⟨36, true, (20293/125000)⟩⟩, ⟨.polynomial 102, [108, 27, 1, 102, 62, 101, 85], ⟨689, true, (54559/500000)⟩⟩, ⟨.polynomial 12, [98, 103, 18, 108, 97, 30, 81], ⟨136, true, (161167/1000000)⟩⟩, ⟨.polynomial 13, [98, 29, 17, 109, 67, 104, 82], ⟨369, true, (29189/200000)⟩⟩]
def state53 : List Endpoint := [⟨369, true, (29189/200000)⟩, ⟨136, true, (161167/1000000)⟩, ⟨689, true, (54559/500000)⟩, ⟨36, true, (20293/125000)⟩, ⟨89, true, (7959/40000)⟩, ⟨256, true, (143099/1000000)⟩, ⟨79, true, (3117/31250)⟩, ⟨489, true, (108687/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 103, [97, 108, 25, 105, 101, 5, 82], ⟨268, true, (12493/125000)⟩⟩, ⟨.polynomial 66, [12, 75, 97, 117, 43, 29, 64], ⟨47, true, (141971/1000000)⟩⟩, ⟨.polynomial 15, [97, 118, 113, 30, 17, 101, 83], ⟨46, true, (150911/1000000)⟩⟩, ⟨.polynomial 118, [45, 28, 78, 119, 13, 77, 66], ⟨78, true, (154319/1000000)⟩⟩, ⟨.polynomial 20, [93, 104, 12, 78, 59, 29, 84], ⟨178, true, (57493/500000)⟩⟩, ⟨.polynomial 67, [123, 100, 112, 2, 42, 110, 91], ⟨346, true, (101911/1000000)⟩⟩, ⟨.polynomial 68, [124, 79, 113, 41, 44, 105, 91], ⟨256, true, (28643/200000)⟩⟩, ⟨.polynomial 113, [125, 19, 114, 120, 44, 110, 93], ⟨357, true, (18903/200000)⟩⟩]
def state54 : List Endpoint := [⟨357, true, (18903/200000)⟩, ⟨256, true, (28643/200000)⟩, ⟨346, true, (101911/1000000)⟩, ⟨178, true, (57493/500000)⟩, ⟨78, true, (154319/1000000)⟩, ⟨46, true, (150911/1000000)⟩, ⟨47, true, (141971/1000000)⟩, ⟨268, true, (12493/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 104, [48, 102, 41, 50, 47, 104, 92], ⟨127, true, (85719/500000)⟩⟩, ⟨.polynomial 105, [80, 64, 35, 51, 75, 105, 69], ⟨49, true, (215291/1000000)⟩⟩, ⟨.polynomial 106, [47, 65, 32, 52, 76, 5, 70], ⟨89, true, (206907/1000000)⟩⟩, ⟨.polynomial 69, [39, 101, 32, 73, 111, 106, 75], ⟨568, true, (79739/500000)⟩⟩, ⟨.polynomial 107, [128, 67, 126, 84, 127, 103, 75], ⟨79, true, (12693/125000)⟩⟩, ⟨.polynomial 70, [83, 102, 42, 104, 82, 68, 80], ⟨279, true, (70299/500000)⟩⟩, ⟨.polynomial 71, [114, 103, 38, 105, 39, 69, 81], ⟨379, true, (73143/500000)⟩⟩, ⟨.polynomial 25, [67, 12, 120], ⟨24, true, (452049/1000000)⟩⟩]
def state55 : List Endpoint := [⟨24, true, (452049/1000000)⟩, ⟨379, true, (73143/500000)⟩, ⟨279, true, (70299/500000)⟩, ⟨79, true, (12693/125000)⟩, ⟨568, true, (79739/500000)⟩, ⟨89, true, (206907/1000000)⟩, ⟨49, true, (215291/1000000)⟩, ⟨127, true, (85719/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨24, true, (452049/1000000)⟩, ⟨379, true, (73143/500000)⟩, ⟨279, true, (70299/500000)⟩, ⟨79, true, (12693/125000)⟩, ⟨568, true, (79739/500000)⟩, ⟨89, true, (206907/1000000)⟩, ⟨49, true, (215291/1000000)⟩, ⟨127, true, (85719/500000)⟩, ⟨357, true, (18903/200000)⟩, ⟨256, true, (28643/200000)⟩, ⟨346, true, (101911/1000000)⟩, ⟨178, true, (57493/500000)⟩, ⟨78, true, (154319/1000000)⟩, ⟨46, true, (150911/1000000)⟩, ⟨47, true, (141971/1000000)⟩, ⟨268, true, (12493/125000)⟩, ⟨369, true, (29189/200000)⟩, ⟨136, true, (161167/1000000)⟩, ⟨689, true, (54559/500000)⟩, ⟨36, true, (20293/125000)⟩, ⟨489, true, (108687/1000000)⟩, ⟨149, true, (117529/1000000)⟩, ⟨18, true, (11121/100000)⟩, ⟨14, true, (11667/100000)⟩, ⟨578, true, (5257/50000)⟩, ⟨457, true, (51363/500000)⟩, ⟨148, true, (2901/25000)⟩, ⟨235, true, (27493/200000)⟩, ⟨156, true, (77029/250000)⟩, ⟨249, true, (233311/500000)⟩, ⟨247, true, (385493/1000000)⟩, ⟨124, true, (231613/500000)⟩, ⟨56, true, (329357/1000000)⟩, ⟨25, true, (191413/500000)⟩, ⟨167, true, (30529/250000)⟩, ⟨17, true, (94947/1000000)⟩, ⟨37, true, (199209/1000000)⟩, ⟨478, true, (24253/250000)⟩, ⟨237, true, (103767/1000000)⟩, ⟨27, true, (98413/500000)⟩, ⟨569, false, (572331/1000000)⟩, ⟨568, false, (7001/20000)⟩, ⟨269, true, (19407/100000)⟩, ⟨126, true, (201367/1000000)⟩, ⟨26, true, (104069/500000)⟩, ⟨156, false, (250187/500000)⟩, ⟨267, true, (71453/500000)⟩, ⟨456, true, (194967/1000000)⟩, ⟨36, false, (7001/20000)⟩, ⟨378, false, (32059/62500)⟩, ⟨146, true, (168859/1000000)⟩, ⟨368, true, (33133/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 25, 26, 27, 28, 29, 30, 32, 36, 46, 47, 48, 51, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 27, [44, 87, 15], ⟨28, true, (200541/500000)⟩⟩, ⟨.polynomial 28, [20, 14, 11], ⟨34, true, (207583/500000)⟩⟩, ⟨.polynomial 72, [50, 55, 77], ⟨35, false, (17081/20000)⟩⟩, ⟨.polynomial 29, [22, 90, 54], ⟨38, true, (96969/250000)⟩⟩, ⟨.polynomial 73, [18, 93, 29], ⟨45, true, (337697/1000000)⟩⟩, ⟨.polynomial 75, [86, 14, 52], ⟨245, true, (215591/500000)⟩⟩, ⟨.polynomial 31, [85, 13, 76], ⟨125, true, (178719/500000)⟩⟩, ⟨.polynomial 32, [16, 22, 11], ⟨258, true, (402637/1000000)⟩⟩]
def state56 : List Endpoint := [⟨258, true, (402637/1000000)⟩, ⟨125, true, (178719/500000)⟩, ⟨245, true, (215591/500000)⟩, ⟨45, true, (337697/1000000)⟩, ⟨38, true, (96969/250000)⟩, ⟨35, false, (17081/20000)⟩, ⟨34, true, (207583/500000)⟩, ⟨28, true, (200541/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 76, [87, 10, 75], ⟨259, true, (163299/500000)⟩⟩, ⟨.polynomial 33, [52, 24, 75], ⟨128, true, (394311/1000000)⟩⟩, ⟨.polynomial 34, [25, 52, 28], ⟨289, true, (100783/250000)⟩⟩, ⟨.polynomial 35, [21, 86, 58], ⟨345, true, (194939/500000)⟩⟩, ⟨.polynomial 115, [22, 29, 62], ⟨134, true, (431937/1000000)⟩⟩, ⟨.polynomial 77, [88, 64, 17], ⟨358, true, (38501/100000)⟩⟩, ⟨.polynomial 36, [22, 15, 81], ⟨359, true, (333801/1000000)⟩⟩, ⟨.polynomial 78, [32, 66, 81], ⟨138, true, (386699/1000000)⟩⟩]
def state57 : List Endpoint := [⟨138, true, (386699/1000000)⟩, ⟨359, true, (333801/1000000)⟩, ⟨358, true, (38501/100000)⟩, ⟨134, true, (431937/1000000)⟩, ⟨345, true, (194939/500000)⟩, ⟨289, true, (100783/250000)⟩, ⟨128, true, (394311/1000000)⟩, ⟨259, true, (163299/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 108, [67, 32, 34], ⟨389, true, (77519/200000)⟩⟩, ⟨.polynomial 109, [42, 89, 87], ⟨145, true, (144363/500000)⟩⟩, ⟨.polynomial 79, [63, 59, 84], ⟨158, false, (47339/62500)⟩⟩, ⟨.polynomial 80, [89, 43, 30], ⟨158, true, (156563/500000)⟩⟩, ⟨.polynomial 83, [16, 75], ⟨39, true, (63129/500000)⟩⟩, ⟨.polynomial 85, [53, 61], ⟨69, true, (145093/1000000)⟩⟩, ⟨.polynomial 86, [6, 71], ⟨137, true, (192803/1000000)⟩⟩, ⟨.polynomial 39, [5], ⟨134, false, (355637/500000)⟩⟩]
def state58 : List Endpoint := [⟨134, false, (355637/500000)⟩, ⟨137, true, (192803/1000000)⟩, ⟨69, true, (145093/1000000)⟩, ⟨39, true, (63129/500000)⟩, ⟨158, true, (156563/500000)⟩, ⟨158, false, (47339/62500)⟩, ⟨145, true, (144363/500000)⟩, ⟨389, true, (77519/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [11], ⟨145, false, (568063/1000000)⟩⟩, ⟨.polynomial 40, [13], ⟨135, false, (305061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [90, 107, 39, 70, 22, 109, 103], ⟨368, true, (16593/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [91, 108, 40, 71, 115, 105, 48], ⟨169, true, (100399/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [91, 107, 117, 67, 119, 113, 2], ⟨137, false, (84117/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [92, 108, 118, 68, 24, 23], ⟨457, true, (103631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 45, 117, 74, 53, 61, 56], ⟨146, true, (86123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 46, 118, 75, 45, 61, 68], ⟨467, true, (15143/100000)⟩⟩]
def state59 : List Endpoint := [⟨467, true, (15143/100000)⟩, ⟨146, true, (86123/500000)⟩, ⟨457, true, (103631/1000000)⟩, ⟨137, false, (84117/200000)⟩, ⟨169, true, (100399/1000000)⟩, ⟨368, true, (16593/125000)⟩, ⟨135, false, (305061/500000)⟩, ⟨145, false, (568063/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [94, 47, 119, 76, 38, 61, 52], ⟨469, true, (185031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [30, 41, 122, 69, 94, 90], ⟨378, false, (256453/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [95, 7, 121, 53, 95], ⟨36, false, (174919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [96, 8, 122, 54, 30, 23, 108], ⟨456, true, (197401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [97, 9, 123, 55, 39, 37, 101], ⟨679, true, (5179/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [98, 10, 124, 56, 42, 20], ⟨689, true, (110343/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [98, 8, 127, 52, 126, 59, 107], ⟨179, true, (48153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [91, 7, 85, 120, 132, 62, 74], ⟨16, true, (98969/1000000)⟩⟩]
def state60 : List Endpoint := [⟨16, true, (98969/1000000)⟩, ⟨179, true, (48153/500000)⟩, ⟨689, true, (110343/1000000)⟩, ⟨679, true, (5179/50000)⟩, ⟨456, true, (197401/1000000)⟩, ⟨36, false, (174919/500000)⟩, ⟨378, false, (256453/500000)⟩, ⟨469, true, (185031/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨16, true, (98969/1000000)⟩, ⟨179, true, (48153/500000)⟩, ⟨689, true, (110343/1000000)⟩, ⟨679, true, (5179/50000)⟩, ⟨456, true, (197401/1000000)⟩, ⟨36, false, (174919/500000)⟩, ⟨378, false, (256453/500000)⟩, ⟨469, true, (185031/1000000)⟩, ⟨467, true, (15143/100000)⟩, ⟨146, true, (86123/500000)⟩, ⟨137, false, (84117/200000)⟩, ⟨169, true, (100399/1000000)⟩, ⟨368, true, (16593/125000)⟩, ⟨135, false, (305061/500000)⟩, ⟨145, false, (568063/1000000)⟩, ⟨134, false, (355637/500000)⟩, ⟨137, true, (192803/1000000)⟩, ⟨69, true, (145093/1000000)⟩, ⟨39, true, (63129/500000)⟩, ⟨158, true, (156563/500000)⟩, ⟨158, false, (47339/62500)⟩, ⟨145, true, (144363/500000)⟩, ⟨359, true, (333801/1000000)⟩, ⟨358, true, (38501/100000)⟩, ⟨345, true, (194939/500000)⟩, ⟨289, true, (100783/250000)⟩, ⟨128, true, (394311/1000000)⟩, ⟨259, true, (163299/500000)⟩, ⟨258, true, (402637/1000000)⟩, ⟨125, true, (178719/500000)⟩, ⟨34, true, (207583/500000)⟩, ⟨28, true, (200541/500000)⟩, ⟨24, true, (452049/1000000)⟩, ⟨379, true, (73143/500000)⟩, ⟨568, true, (79739/500000)⟩, ⟨89, true, (206907/1000000)⟩, ⟨357, true, (18903/200000)⟩, ⟨256, true, (28643/200000)⟩, ⟨346, true, (101911/1000000)⟩, ⟨178, true, (57493/500000)⟩, ⟨78, true, (154319/1000000)⟩, ⟨46, true, (150911/1000000)⟩, ⟨47, true, (141971/1000000)⟩, ⟨268, true, (12493/125000)⟩, ⟨369, true, (29189/200000)⟩, ⟨136, true, (161167/1000000)⟩, ⟨36, true, (20293/125000)⟩, ⟨18, true, (11121/100000)⟩, ⟨148, true, (2901/25000)⟩, ⟨235, true, (27493/200000)⟩, ⟨156, true, (77029/250000)⟩, ⟨247, true, (385493/1000000)⟩, ⟨56, true, (329357/1000000)⟩, ⟨25, true, (191413/500000)⟩, ⟨167, true, (30529/250000)⟩, ⟨237, true, (103767/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 31, 32, 33, 38, 39, 40, 41, 44, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 62, 66, 67, 68, 70, 72, 73, 74, 78, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [62, 4, 79, 38, 55, 51, 83], ⟨267, true, (8997/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [63, 5, 80, 39, 14, 15], ⟨156, false, (4953/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [15, 76, 18, 38, 26, 23], ⟨457, true, (20831/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [16, 77, 19, 39, 26, 22], ⟨578, true, (107193/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [65, 38, 16, 83, 102, 57, 35], ⟨26, true, (209619/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [66, 39, 17, 84, 94, 34, 31], ⟨126, true, (20267/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [67, 40, 18, 85, 92, 33, 31], ⟨269, true, (196983/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [68, 41, 19, 86, 68], ⟨568, false, (174919/500000)⟩⟩]
def state61 : List Endpoint := [⟨568, false, (174919/500000)⟩, ⟨269, true, (196983/1000000)⟩, ⟨126, true, (20267/100000)⟩, ⟨26, true, (209619/1000000)⟩, ⟨578, true, (107193/1000000)⟩, ⟨457, true, (20831/200000)⟩, ⟨156, false, (4953/10000)⟩, ⟨267, true, (8997/62500)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [69, 42, 20, 87, 68, 66], ⟨569, false, (286027/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [23, 83, 85, 6, 41, 62, 106], ⟨27, true, (19923/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 84, 86, 7, 40, 106, 105], ⟨37, true, (200001/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 85, 87, 8, 52, 63, 11], ⟨67, true, (14519/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [10, 66, 84, 86, 61, 101, 100], ⟨237, true, (51981/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 67, 85, 87, 90, 61, 88], ⟨478, true, (48663/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [72, 83, 85, 10, 108, 61, 106], ⟨17, true, (2981/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [73, 84, 86, 11, 65, 85, 26], ⟨167, true, (61189/500000)⟩⟩]
def state62 : List Endpoint := [⟨167, true, (61189/500000)⟩, ⟨17, true, (2981/31250)⟩, ⟨478, true, (48663/500000)⟩, ⟨237, true, (51981/500000)⟩, ⟨67, true, (14519/100000)⟩, ⟨37, true, (200001/1000000)⟩, ⟨27, true, (19923/100000)⟩, ⟨569, false, (286027/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 41, [11, 57, 101], ⟨24, true, (45353/100000)⟩⟩, ⟨.polynomial 42, [7, 110, 100], ⟨25, true, (38523/100000)⟩⟩, ⟨.polynomial 43, [13, 109, 61], ⟨28, true, (402563/1000000)⟩⟩, ⟨.polynomial 0, [65, 110, 31], ⟨38, true, (48511/125000)⟩⟩, ⟨.polynomial 88, [62, 113, 17], ⟨45, true, (169563/500000)⟩⟩, ⟨.polynomial 44, [114, 9, 93], ⟨56, true, (33119/100000)⟩⟩, ⟨.polynomial 45, [115, 62, 18], ⟨58, true, (22157/62500)⟩⟩, ⟨.polynomial 46, [108, 60, 27], ⟨245, true, (27101/62500)⟩⟩]
def state63 : List Endpoint := [⟨245, true, (27101/62500)⟩, ⟨58, true, (22157/62500)⟩, ⟨56, true, (33119/100000)⟩, ⟨45, true, (169563/500000)⟩, ⟨38, true, (48511/125000)⟩, ⟨28, true, (402563/1000000)⟩, ⟨25, true, (38523/100000)⟩, ⟨24, true, (45353/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 47, [109, 18, 33], ⟨124, true, (116979/250000)⟩⟩, ⟨.polynomial 48, [110, 24, 33], ⟨247, true, (194191/500000)⟩⟩, ⟨.polynomial 49, [111, 19, 33], ⟨249, true, (237507/500000)⟩⟩, ⟨.polynomial 51, [21, 70, 97], ⟨128, true, (197807/500000)⟩⟩, ⟨.polynomial 53, [66, 107, 32], ⟨345, true, (49039/125000)⟩⟩, ⟨.polynomial 117, [67, 74, 38], ⟨134, true, (108831/250000)⟩⟩, ⟨.polynomial 90, [68, 74, 37], ⟨349, true, (432887/1000000)⟩⟩, ⟨.polynomial 55, [110, 43, 65], ⟨358, true, (192611/500000)⟩⟩]
def state64 : List Endpoint := [⟨358, true, (192611/500000)⟩, ⟨349, true, (432887/1000000)⟩, ⟨134, true, (108831/250000)⟩, ⟨345, true, (49039/125000)⟩, ⟨128, true, (197807/500000)⟩, ⟨249, true, (237507/500000)⟩, ⟨247, true, (194191/500000)⟩, ⟨124, true, (116979/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨358, true, (192611/500000)⟩, ⟨349, true, (432887/1000000)⟩, ⟨134, true, (108831/250000)⟩, ⟨345, true, (49039/125000)⟩, ⟨128, true, (197807/500000)⟩, ⟨249, true, (237507/500000)⟩, ⟨247, true, (194191/500000)⟩, ⟨124, true, (116979/250000)⟩, ⟨245, true, (27101/62500)⟩, ⟨58, true, (22157/62500)⟩, ⟨56, true, (33119/100000)⟩, ⟨45, true, (169563/500000)⟩, ⟨38, true, (48511/125000)⟩, ⟨28, true, (402563/1000000)⟩, ⟨25, true, (38523/100000)⟩, ⟨24, true, (45353/100000)⟩, ⟨167, true, (61189/500000)⟩, ⟨17, true, (2981/31250)⟩, ⟨478, true, (48663/500000)⟩, ⟨237, true, (51981/500000)⟩, ⟨37, true, (200001/1000000)⟩, ⟨27, true, (19923/100000)⟩, ⟨569, false, (286027/500000)⟩, ⟨568, false, (174919/500000)⟩, ⟨269, true, (196983/1000000)⟩, ⟨126, true, (20267/100000)⟩, ⟨26, true, (209619/1000000)⟩, ⟨578, true, (107193/1000000)⟩, ⟨457, true, (20831/200000)⟩, ⟨156, false, (4953/10000)⟩, ⟨267, true, (8997/62500)⟩, ⟨179, true, (48153/500000)⟩, ⟨689, true, (110343/1000000)⟩, ⟨679, true, (5179/50000)⟩, ⟨456, true, (197401/1000000)⟩, ⟨36, false, (174919/500000)⟩, ⟨378, false, (256453/500000)⟩, ⟨146, true, (86123/500000)⟩, ⟨137, false, (84117/200000)⟩, ⟨368, true, (16593/125000)⟩, ⟨135, false, (305061/500000)⟩, ⟨134, false, (355637/500000)⟩, ⟨69, true, (145093/1000000)⟩, ⟨39, true, (63129/500000)⟩, ⟨158, false, (47339/62500)⟩, ⟨359, true, (333801/1000000)⟩, ⟨258, true, (402637/1000000)⟩, ⟨125, true, (178719/500000)⟩, ⟨34, true, (207583/500000)⟩, ⟨379, true, (73143/500000)⟩, ⟨89, true, (206907/1000000)⟩, ⟨357, true, (18903/200000)⟩, ⟨346, true, (101911/1000000)⟩, ⟨178, true, (57493/500000)⟩, ⟨369, true, (29189/200000)⟩, ⟨136, true, (161167/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 47, 49, 50, 52, 54, 60, 61, 62, 65, 67, 68, 70, 71, 76, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 56, [55, 39, 70], ⟨138, true, (386911/1000000)⟩⟩, ⟨.polynomial 58, [40, 55, 33], ⟨389, true, (48629/125000)⟩⟩, ⟨.polynomial 91, [30, 78, 76], ⟨145, true, (58031/200000)⟩⟩, ⟨.polynomial 59, [77, 75, 19], ⟨156, true, (154189/500000)⟩⟩, ⟨.polynomial 92, [78, 31, 57], ⟨158, true, (315179/1000000)⟩⟩, ⟨.polynomial 60, [77, 76, 38], ⟨569, true, (14479/50000)⟩⟩, ⟨.polynomial 93, [33, 77, 75], ⟨589, true, (293193/1000000)⟩⟩, ⟨.polynomial 1, [105, 86, 103, 95, 42], ⟨235, true, (137549/1000000)⟩⟩]
def state65 : List Endpoint := [⟨235, true, (137549/1000000)⟩, ⟨589, true, (293193/1000000)⟩, ⟨569, true, (14479/50000)⟩, ⟨158, true, (315179/1000000)⟩, ⟨156, true, (154189/500000)⟩, ⟨145, true, (58031/200000)⟩, ⟨389, true, (48629/125000)⟩, ⟨138, true, (386911/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 110, [56, 85, 19, 89, 70], ⟨48, true, (39/320)⟩⟩, ⟨.polynomial 4, [11, 86, 90, 6, 71], ⟨148, true, (117219/1000000)⟩⟩, ⟨.polynomial 119, [13, 84, 61, 7, 50], ⟨457, true, (104747/1000000)⟩⟩, ⟨.polynomial 95, [62, 6, 11, 85, 51], ⟨578, true, (107543/1000000)⟩⟩, ⟨.polynomial 61, [107, 88, 29, 14, 50], ⟨14, true, (119299/1000000)⟩⟩, ⟨.polynomial 96, [108, 66, 30, 12, 51], ⟨18, true, (5659/50000)⟩⟩, ⟨.polynomial 62, [16, 45, 92, 90, 52], ⟨149, true, (24049/200000)⟩⟩, ⟨.polynomial 97, [14, 46, 93, 68, 53], ⟨189, true, (114021/1000000)⟩⟩]
def state66 : List Endpoint := [⟨189, true, (114021/1000000)⟩, ⟨149, true, (24049/200000)⟩, ⟨18, true, (5659/50000)⟩, ⟨14, true, (119299/1000000)⟩, ⟨578, true, (107543/1000000)⟩, ⟨457, true, (104747/1000000)⟩, ⟨148, true, (117219/1000000)⟩, ⟨48, true, (39/320)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [97, 9, 14, 93, 77], ⟨489, true, (11023/100000)⟩⟩, ⟨.polynomial 8, [9, 108, 96, 30, 105, 26, 82], ⟨256, true, (144549/1000000)⟩⟩, ⟨.polynomial 102, [109, 23, 68, 103, 60, 102, 86], ⟨689, true, (111467/1000000)⟩⟩, ⟨.polynomial 12, [99, 104, 15, 109, 98, 26, 82], ⟨136, true, (32367/200000)⟩⟩, ⟨.polynomial 13, [99, 25, 14, 110, 65, 105, 83], ⟨369, true, (37011/250000)⟩⟩, ⟨.polynomial 103, [98, 109, 21, 106, 102, 3, 83], ⟨268, true, (6289/62500)⟩⟩, ⟨.polynomial 66, [9, 73, 98, 118, 39, 25, 62], ⟨47, true, (144511/1000000)⟩⟩, ⟨.polynomial 15, [98, 119, 114, 26, 14, 102, 84], ⟨46, true, (30331/200000)⟩⟩]
def state67 : List Endpoint := [⟨46, true, (30331/200000)⟩, ⟨47, true, (144511/1000000)⟩, ⟨268, true, (6289/62500)⟩, ⟨369, true, (37011/250000)⟩, ⟨136, true, (32367/200000)⟩, ⟨689, true, (111467/1000000)⟩, ⟨256, true, (144549/1000000)⟩, ⟨489, true, (11023/100000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 118, [41, 24, 77, 120, 10, 75, 64], ⟨78, true, (157749/1000000)⟩⟩, ⟨.polynomial 20, [94, 105, 9, 76, 56, 25, 85], ⟨178, true, (29/250)⟩⟩, ⟨.polynomial 120, [41, 105, 37, 114, 40, 78, 89], ⟨36, true, (163733/1000000)⟩⟩, ⟨.polynomial 67, [125, 102, 114, 3, 39, 112, 93], ⟨346, true, (20447/200000)⟩⟩, ⟨.polynomial 113, [126, 16, 115, 121, 40, 111, 94], ⟨357, true, (23777/250000)⟩⟩, ⟨.polynomial 104, [44, 103, 37, 46, 43, 105, 93], ⟨127, true, (172997/1000000)⟩⟩, ⟨.polynomial 105, [78, 61, 31, 47, 73, 106, 68], ⟨49, true, (44233/200000)⟩⟩, ⟨.polynomial 106, [43, 62, 29, 48, 74, 5, 69], ⟨89, true, (211923/1000000)⟩⟩]
def state68 : List Endpoint := [⟨89, true, (211923/1000000)⟩, ⟨49, true, (44233/200000)⟩, ⟨127, true, (172997/1000000)⟩, ⟨357, true, (23777/250000)⟩, ⟨346, true, (20447/200000)⟩, ⟨36, true, (163733/1000000)⟩, ⟨178, true, (29/250)⟩, ⟨78, true, (157749/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 69, [35, 102, 29, 71, 112, 107, 73], ⟨568, true, (160939/1000000)⟩⟩, ⟨.polynomial 107, [129, 64, 127, 82, 128, 104, 73], ⟨79, true, (103467/1000000)⟩⟩, ⟨.polynomial 70, [81, 103, 38, 105, 80, 65, 78], ⟨279, true, (71829/500000)⟩⟩, ⟨.polynomial 71, [115, 104, 34, 106, 35, 66, 79], ⟨379, true, (148599/1000000)⟩⟩, ⟨.polynomial 25, [62, 12, 121], ⟨24, true, (227137/500000)⟩⟩, ⟨.polynomial 27, [63, 128, 15], ⟨28, true, (403243/1000000)⟩⟩, ⟨.polynomial 28, [11, 14, 10], ⟨34, true, (417623/1000000)⟩⟩, ⟨.polynomial 72, [74, 96, 118], ⟨35, false, (426919/500000)⟩⟩]
def state69 : List Endpoint := [⟨35, false, (426919/500000)⟩, ⟨34, true, (417623/1000000)⟩, ⟨28, true, (403243/1000000)⟩, ⟨24, true, (227137/500000)⟩, ⟨379, true, (148599/1000000)⟩, ⟨279, true, (71829/500000)⟩, ⟨79, true, (103467/1000000)⟩, ⟨568, true, (160939/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨35, false, (426919/500000)⟩, ⟨34, true, (417623/1000000)⟩, ⟨28, true, (403243/1000000)⟩, ⟨24, true, (227137/500000)⟩, ⟨379, true, (148599/1000000)⟩, ⟨279, true, (71829/500000)⟩, ⟨79, true, (103467/1000000)⟩, ⟨568, true, (160939/1000000)⟩, ⟨89, true, (211923/1000000)⟩, ⟨49, true, (44233/200000)⟩, ⟨127, true, (172997/1000000)⟩, ⟨357, true, (23777/250000)⟩, ⟨346, true, (20447/200000)⟩, ⟨36, true, (163733/1000000)⟩, ⟨178, true, (29/250)⟩, ⟨78, true, (157749/1000000)⟩, ⟨46, true, (30331/200000)⟩, ⟨47, true, (144511/1000000)⟩, ⟨268, true, (6289/62500)⟩, ⟨369, true, (37011/250000)⟩, ⟨136, true, (32367/200000)⟩, ⟨689, true, (111467/1000000)⟩, ⟨256, true, (144549/1000000)⟩, ⟨489, true, (11023/100000)⟩, ⟨149, true, (24049/200000)⟩, ⟨18, true, (5659/50000)⟩, ⟨14, true, (119299/1000000)⟩, ⟨578, true, (107543/1000000)⟩, ⟨457, true, (104747/1000000)⟩, ⟨148, true, (117219/1000000)⟩, ⟨235, true, (137549/1000000)⟩, ⟨156, true, (154189/500000)⟩, ⟨249, true, (237507/500000)⟩, ⟨247, true, (194191/500000)⟩, ⟨124, true, (116979/250000)⟩, ⟨56, true, (33119/100000)⟩, ⟨25, true, (38523/100000)⟩, ⟨167, true, (61189/500000)⟩, ⟨17, true, (2981/31250)⟩, ⟨478, true, (48663/500000)⟩, ⟨237, true, (51981/500000)⟩, ⟨37, true, (200001/1000000)⟩, ⟨27, true, (19923/100000)⟩, ⟨569, false, (286027/500000)⟩, ⟨568, false, (174919/500000)⟩, ⟨269, true, (196983/1000000)⟩, ⟨126, true, (20267/100000)⟩, ⟨26, true, (209619/1000000)⟩, ⟨156, false, (4953/10000)⟩, ⟨267, true, (8997/62500)⟩, ⟨456, true, (197401/1000000)⟩, ⟨378, false, (256453/500000)⟩, ⟨146, true, (86123/500000)⟩, ⟨368, true, (16593/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 36, 45, 46, 47, 50, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 74, 76, 77, 79, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 29, [13, 89, 53], ⟨38, true, (389477/1000000)⟩⟩, ⟨.polynomial 73, [18, 92, 29], ⟨45, true, (171129/500000)⟩⟩, ⟨.polynomial 75, [85, 24, 52], ⟨245, true, (8699/20000)⟩⟩, ⟨.polynomial 31, [84, 13, 75], ⟨125, true, (358997/1000000)⟩⟩, ⟨.polynomial 32, [26, 22, 11], ⟨258, true, (12691/31250)⟩⟩, ⟨.polynomial 76, [86, 10, 74], ⟨259, true, (164829/500000)⟩⟩, ⟨.polynomial 33, [52, 24, 74], ⟨128, true, (198147/500000)⟩⟩, ⟨.polynomial 34, [25, 52, 28], ⟨289, true, (204537/500000)⟩⟩]
def state70 : List Endpoint := [⟨289, true, (204537/500000)⟩, ⟨128, true, (198147/500000)⟩, ⟨259, true, (164829/500000)⟩, ⟨258, true, (12691/31250)⟩, ⟨125, true, (358997/1000000)⟩, ⟨245, true, (8699/20000)⟩, ⟨45, true, (171129/500000)⟩, ⟨38, true, (389477/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 35, [20, 85, 58], ⟨345, true, (98159/250000)⟩⟩, ⟨.polynomial 115, [21, 29, 61], ⟨134, true, (109079/250000)⟩⟩, ⟨.polynomial 77, [87, 63, 17], ⟨358, true, (386683/1000000)⟩⟩, ⟨.polynomial 36, [22, 15, 80], ⟨359, true, (336707/1000000)⟩⟩, ⟨.polynomial 78, [32, 65, 80], ⟨138, true, (387579/1000000)⟩⟩, ⟨.polynomial 108, [66, 32, 34], ⟨389, true, (78451/200000)⟩⟩, ⟨.polynomial 109, [42, 88, 86], ⟨145, true, (290747/1000000)⟩⟩, ⟨.polynomial 79, [63, 59, 83], ⟨158, false, (376069/500000)⟩⟩]
def state71 : List Endpoint := [⟨158, false, (376069/500000)⟩, ⟨145, true, (290747/1000000)⟩, ⟨389, true, (78451/200000)⟩, ⟨138, true, (387579/1000000)⟩, ⟨359, true, (336707/1000000)⟩, ⟨358, true, (386683/1000000)⟩, ⟨134, true, (109079/250000)⟩, ⟨345, true, (98159/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 80, [88, 43, 30], ⟨158, true, (316543/1000000)⟩⟩, ⟨.polynomial 83, [16, 74], ⟨39, true, (126779/1000000)⟩⟩, ⟨.polynomial 85, [53, 61], ⟨69, true, (145991/1000000)⟩⟩, ⟨.polynomial 86, [6, 70], ⟨137, true, (24157/125000)⟩⟩, ⟨.polynomial 39, [5], ⟨134, false, (709253/1000000)⟩⟩, ⟨.polynomial 39, [11], ⟨145, false, (140921/250000)⟩⟩, ⟨.polynomial 40, [13], ⟨135, false, (151841/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 106, 39, 70, 22, 108, 102], ⟨368, true, (132959/1000000)⟩⟩]
def state72 : List Endpoint := [⟨368, true, (132959/1000000)⟩, ⟨135, false, (151841/250000)⟩, ⟨145, false, (140921/250000)⟩, ⟨134, false, (709253/1000000)⟩, ⟨137, true, (24157/125000)⟩, ⟨69, true, (145991/1000000)⟩, ⟨39, true, (126779/1000000)⟩, ⟨158, true, (316543/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [90, 107, 40, 71, 114, 104, 48], ⟨169, true, (25319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [90, 106, 116, 67, 118, 112, 2], ⟨137, false, (418571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [91, 107, 117, 68, 24, 23], ⟨457, true, (52377/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 45, 116, 74, 53, 61, 56], ⟨146, true, (87123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 46, 117, 75, 45, 61, 67], ⟨467, true, (76301/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 47, 118, 76, 38, 61, 52], ⟨469, true, (47141/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [30, 41, 121, 71, 93, 89], ⟨378, false, (51289/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [94, 7, 120, 44, 94], ⟨36, false, (349623/1000000)⟩⟩]
def state73 : List Endpoint := [⟨36, false, (349623/1000000)⟩, ⟨378, false, (51289/100000)⟩, ⟨469, true, (47141/250000)⟩, ⟨467, true, (76301/500000)⟩, ⟨146, true, (87123/500000)⟩, ⟨457, true, (52377/500000)⟩, ⟨137, false, (418571/1000000)⟩, ⟨169, true, (25319/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [95, 8, 121, 45, 30, 23, 107], ⟨456, true, (12437/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [96, 9, 122, 46, 39, 37, 100], ⟨679, true, (104401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [97, 10, 123, 47, 42, 20], ⟨689, true, (28083/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 8, 126, 52, 125, 59, 106], ⟨179, true, (3021/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [90, 7, 85, 119, 131, 62, 74], ⟨16, true, (99713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [97, 4, 114, 49, 77, 70, 118], ⟨267, true, (36129/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [98, 5, 115, 50, 15, 16], ⟨156, false, (492427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 111, 19, 50, 30, 24], ⟨457, true, (105649/1000000)⟩⟩]
def state74 : List Endpoint := [⟨457, true, (105649/1000000)⟩, ⟨156, false, (492427/1000000)⟩, ⟨267, true, (36129/250000)⟩, ⟨16, true, (99713/1000000)⟩, ⟨179, true, (3021/31250)⟩, ⟨689, true, (28083/250000)⟩, ⟨679, true, (104401/1000000)⟩, ⟨456, true, (12437/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨457, true, (105649/1000000)⟩, ⟨156, false, (492427/1000000)⟩, ⟨267, true, (36129/250000)⟩, ⟨16, true, (99713/1000000)⟩, ⟨179, true, (3021/31250)⟩, ⟨689, true, (28083/250000)⟩, ⟨679, true, (104401/1000000)⟩, ⟨456, true, (12437/62500)⟩, ⟨36, false, (349623/1000000)⟩, ⟨378, false, (51289/100000)⟩, ⟨469, true, (47141/250000)⟩, ⟨467, true, (76301/500000)⟩, ⟨146, true, (87123/500000)⟩, ⟨137, false, (418571/1000000)⟩, ⟨169, true, (25319/250000)⟩, ⟨368, true, (132959/1000000)⟩, ⟨135, false, (151841/250000)⟩, ⟨145, false, (140921/250000)⟩, ⟨134, false, (709253/1000000)⟩, ⟨137, true, (24157/125000)⟩, ⟨69, true, (145991/1000000)⟩, ⟨39, true, (126779/1000000)⟩, ⟨158, true, (316543/1000000)⟩, ⟨158, false, (376069/500000)⟩, ⟨359, true, (336707/1000000)⟩, ⟨358, true, (386683/1000000)⟩, ⟨289, true, (204537/500000)⟩, ⟨128, true, (198147/500000)⟩, ⟨259, true, (164829/500000)⟩, ⟨258, true, (12691/31250)⟩, ⟨125, true, (358997/1000000)⟩, ⟨34, true, (417623/1000000)⟩, ⟨28, true, (403243/1000000)⟩, ⟨24, true, (227137/500000)⟩, ⟨379, true, (148599/1000000)⟩, ⟨568, true, (160939/1000000)⟩, ⟨89, true, (211923/1000000)⟩, ⟨357, true, (23777/250000)⟩, ⟨346, true, (20447/200000)⟩, ⟨36, true, (163733/1000000)⟩, ⟨178, true, (29/250)⟩, ⟨78, true, (157749/1000000)⟩, ⟨46, true, (30331/200000)⟩, ⟨47, true, (144511/1000000)⟩, ⟨268, true, (6289/62500)⟩, ⟨369, true, (37011/250000)⟩, ⟨136, true, (32367/200000)⟩, ⟨256, true, (144549/1000000)⟩, ⟨18, true, (5659/50000)⟩, ⟨148, true, (117219/1000000)⟩, ⟨235, true, (137549/1000000)⟩, ⟨156, true, (154189/500000)⟩, ⟨56, true, (33119/100000)⟩, ⟨25, true, (38523/100000)⟩, ⟨167, true, (61189/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 32, 33, 34, 35, 36, 41, 42, 43, 44, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 65, 69, 70, 71, 75, 76, 77, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [16, 72, 19, 37, 25, 22], ⟨578, true, (108777/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [60, 36, 16, 78, 97, 54, 33], ⟨26, true, (26329/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [61, 37, 17, 79, 89, 32, 29], ⟨126, true, (4069/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [62, 38, 18, 80, 87, 31, 29], ⟨269, true, (198737/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [63, 39, 19, 81, 63], ⟨568, false, (349623/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [64, 40, 20, 82, 63, 61], ⟨569, false, (571773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [23, 78, 80, 6, 39, 59, 101], ⟨27, true, (200819/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [24, 79, 81, 7, 38, 101, 100], ⟨37, true, (201237/1000000)⟩⟩]
def state75 : List Endpoint := [⟨37, true, (201237/1000000)⟩, ⟨27, true, (200819/1000000)⟩, ⟨569, false, (571773/1000000)⟩, ⟨568, false, (349623/1000000)⟩, ⟨269, true, (198737/1000000)⟩, ⟨126, true, (4069/20000)⟩, ⟨26, true, (26329/125000)⟩, ⟨578, true, (108777/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 80, 82, 8, 50, 60, 11], ⟨67, true, (146473/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [10, 63, 79, 81, 59, 96, 95], ⟨237, true, (104071/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 64, 80, 82, 85, 59, 83], ⟨478, true, (48787/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [67, 78, 80, 10, 103, 59, 101], ⟨17, true, (1913/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [68, 79, 81, 11, 63, 80, 26], ⟨167, true, (30641/250000)⟩⟩, ⟨.polynomial 41, [11, 55, 96], ⟨24, true, (455287/1000000)⟩⟩, ⟨.polynomial 42, [7, 105, 95], ⟨25, true, (386819/1000000)⟩⟩, ⟨.polynomial 43, [13, 104, 59], ⟨28, true, (12633/31250)⟩⟩]
def state76 : List Endpoint := [⟨28, true, (12633/31250)⟩, ⟨25, true, (386819/1000000)⟩, ⟨24, true, (455287/1000000)⟩, ⟨167, true, (30641/250000)⟩, ⟨17, true, (1913/20000)⟩, ⟨478, true, (48787/500000)⟩, ⟨237, true, (104071/1000000)⟩, ⟨67, true, (146473/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 0, [55, 105, 31], ⟨38, true, (97423/250000)⟩⟩, ⟨.polynomial 88, [60, 108, 17], ⟨45, true, (8579/25000)⟩⟩, ⟨.polynomial 44, [109, 9, 88], ⟨56, true, (332473/1000000)⟩⟩, ⟨.polynomial 45, [110, 60, 18], ⟨58, true, (179763/500000)⟩⟩, ⟨.polynomial 46, [103, 67, 27], ⟨245, true, (436541/1000000)⟩⟩, ⟨.polynomial 47, [104, 18, 33], ⟨124, true, (58837/125000)⟩⟩, ⟨.polynomial 48, [105, 24, 33], ⟨247, true, (195059/500000)⟩⟩, ⟨.polynomial 49, [106, 19, 33], ⟨249, true, (480301/1000000)⟩⟩]
def state77 : List Endpoint := [⟨249, true, (480301/1000000)⟩, ⟨247, true, (195059/500000)⟩, ⟨124, true, (58837/125000)⟩, ⟨245, true, (436541/1000000)⟩, ⟨58, true, (179763/500000)⟩, ⟨56, true, (332473/1000000)⟩, ⟨45, true, (8579/25000)⟩, ⟨38, true, (97423/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 51, [21, 68, 92], ⟨128, true, (198537/500000)⟩⟩, ⟨.polynomial 53, [63, 102, 32], ⟨345, true, (394227/1000000)⟩⟩, ⟨.polynomial 117, [64, 72, 38], ⟨134, true, (109579/250000)⟩⟩, ⟨.polynomial 90, [65, 72, 37], ⟨349, true, (438843/1000000)⟩⟩, ⟨.polynomial 55, [105, 43, 63], ⟨358, true, (193449/500000)⟩⟩, ⟨.polynomial 56, [75, 44, 97], ⟨138, true, (193897/500000)⟩⟩, ⟨.polynomial 58, [45, 75, 35], ⟨389, true, (78667/200000)⟩⟩, ⟨.polynomial 91, [31, 105, 103], ⟨145, true, (291649/1000000)⟩⟩]
def state78 : List Endpoint := [⟨145, true, (291649/1000000)⟩, ⟨389, true, (78667/200000)⟩, ⟨138, true, (193897/500000)⟩, ⟨358, true, (193449/500000)⟩, ⟨349, true, (438843/1000000)⟩, ⟨134, true, (109579/250000)⟩, ⟨345, true, (394227/1000000)⟩, ⟨128, true, (198537/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨145, true, (291649/1000000)⟩, ⟨389, true, (78667/200000)⟩, ⟨138, true, (193897/500000)⟩, ⟨358, true, (193449/500000)⟩, ⟨349, true, (438843/1000000)⟩, ⟨134, true, (109579/250000)⟩, ⟨345, true, (394227/1000000)⟩, ⟨128, true, (198537/500000)⟩, ⟨249, true, (480301/1000000)⟩, ⟨247, true, (195059/500000)⟩, ⟨124, true, (58837/125000)⟩, ⟨245, true, (436541/1000000)⟩, ⟨58, true, (179763/500000)⟩, ⟨56, true, (332473/1000000)⟩, ⟨45, true, (8579/25000)⟩, ⟨38, true, (97423/250000)⟩, ⟨28, true, (12633/31250)⟩, ⟨25, true, (386819/1000000)⟩, ⟨24, true, (455287/1000000)⟩, ⟨167, true, (30641/250000)⟩, ⟨17, true, (1913/20000)⟩, ⟨478, true, (48787/500000)⟩, ⟨237, true, (104071/1000000)⟩, ⟨37, true, (201237/1000000)⟩, ⟨569, false, (571773/1000000)⟩, ⟨568, false, (349623/1000000)⟩, ⟨269, true, (198737/1000000)⟩, ⟨126, true, (4069/20000)⟩, ⟨26, true, (26329/125000)⟩, ⟨578, true, (108777/1000000)⟩, ⟨156, false, (492427/1000000)⟩, ⟨179, true, (3021/31250)⟩, ⟨679, true, (104401/1000000)⟩, ⟨456, true, (12437/62500)⟩, ⟨36, false, (349623/1000000)⟩, ⟨378, false, (51289/100000)⟩, ⟨146, true, (87123/500000)⟩, ⟨137, false, (418571/1000000)⟩, ⟨368, true, (132959/1000000)⟩, ⟨135, false, (151841/250000)⟩, ⟨134, false, (709253/1000000)⟩, ⟨69, true, (145991/1000000)⟩, ⟨39, true, (126779/1000000)⟩, ⟨158, false, (376069/500000)⟩, ⟨359, true, (336707/1000000)⟩, ⟨258, true, (12691/31250)⟩, ⟨125, true, (358997/1000000)⟩, ⟨34, true, (417623/1000000)⟩, ⟨379, true, (148599/1000000)⟩, ⟨89, true, (211923/1000000)⟩, ⟨357, true, (23777/250000)⟩, ⟨346, true, (20447/200000)⟩, ⟨178, true, (29/250)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 36, 38, 39, 40, 41, 44, 45, 47, 48, 50, 52, 53, 55, 56, 61, 62, 63, 66, 68, 69, 70, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 59, [69, 67, 19], ⟨156, true, (77141/250000)⟩⟩, ⟨.polynomial 92, [70, 30, 53], ⟨158, true, (317777/1000000)⟩⟩, ⟨.polynomial 60, [69, 68, 34], ⟨569, true, (290401/1000000)⟩⟩, ⟨.polynomial 93, [32, 69, 68], ⟨589, true, (294777/1000000)⟩⟩, ⟨.polynomial 1, [97, 78, 95, 87, 38], ⟨235, true, (137633/1000000)⟩⟩, ⟨.polynomial 110, [52, 77, 19, 81, 63], ⟨48, true, (122923/1000000)⟩⟩, ⟨.polynomial 4, [11, 78, 82, 6, 64], ⟨148, true, (14743/125000)⟩⟩, ⟨.polynomial 119, [13, 76, 57, 7, 46], ⟨457, true, (53017/500000)⟩⟩]
def state79 : List Endpoint := [⟨457, true, (53017/500000)⟩, ⟨148, true, (14743/125000)⟩, ⟨48, true, (122923/1000000)⟩, ⟨235, true, (137633/1000000)⟩, ⟨589, true, (294777/1000000)⟩, ⟨569, true, (290401/1000000)⟩, ⟨158, true, (317777/1000000)⟩, ⟨156, true, (77141/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 95, [58, 6, 11, 77, 47], ⟨578, true, (109003/1000000)⟩⟩, ⟨.polynomial 61, [99, 80, 29, 14, 46], ⟨14, true, (4833/40000)⟩⟩, ⟨.polynomial 96, [100, 62, 30, 12, 47], ⟨18, true, (11439/100000)⟩⟩, ⟨.polynomial 62, [16, 42, 84, 82, 48], ⟨149, true, (24379/200000)⟩⟩, ⟨.polynomial 97, [14, 43, 85, 64, 49], ⟨189, true, (115337/1000000)⟩⟩, ⟨.polynomial 64, [89, 9, 14, 85, 70], ⟨489, true, (55591/500000)⟩⟩, ⟨.polynomial 8, [9, 100, 88, 30, 97, 26, 75], ⟨256, true, (72823/500000)⟩⟩, ⟨.polynomial 102, [101, 23, 64, 95, 56, 94, 79], ⟨689, true, (7061/62500)⟩⟩]
def state80 : List Endpoint := [⟨689, true, (7061/62500)⟩, ⟨256, true, (72823/500000)⟩, ⟨489, true, (55591/500000)⟩, ⟨189, true, (115337/1000000)⟩, ⟨149, true, (24379/200000)⟩, ⟨18, true, (11439/100000)⟩, ⟨14, true, (4833/40000)⟩, ⟨578, true, (109003/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 12, [91, 96, 15, 101, 90, 26, 75], ⟨136, true, (81117/500000)⟩⟩, ⟨.polynomial 13, [91, 25, 14, 102, 61, 97, 76], ⟨369, true, (149259/1000000)⟩⟩, ⟨.polynomial 103, [90, 101, 21, 98, 94, 3, 76], ⟨268, true, (6317/62500)⟩⟩, ⟨.polynomial 66, [9, 69, 90, 110, 39, 25, 58], ⟨47, true, (145991/1000000)⟩⟩, ⟨.polynomial 15, [90, 111, 106, 26, 14, 94, 77], ⟨46, true, (76067/500000)⟩⟩, ⟨.polynomial 118, [41, 24, 73, 112, 10, 71, 60], ⟨78, true, (159901/1000000)⟩⟩, ⟨.polynomial 20, [87, 97, 9, 72, 53, 25, 78], ⟨178, true, (58329/500000)⟩⟩, ⟨.polynomial 120, [41, 97, 37, 106, 40, 74, 82], ⟨36, true, (16493/100000)⟩⟩]
def state81 : List Endpoint := [⟨36, true, (16493/100000)⟩, ⟨178, true, (58329/500000)⟩, ⟨78, true, (159901/1000000)⟩, ⟨46, true, (76067/500000)⟩, ⟨47, true, (145991/1000000)⟩, ⟨268, true, (6317/62500)⟩, ⟨369, true, (149259/1000000)⟩, ⟨136, true, (81117/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 67, [117, 94, 106, 3, 39, 104, 86], ⟨346, true, (25643/250000)⟩⟩, ⟨.polynomial 113, [118, 16, 107, 113, 40, 103, 87], ⟨357, true, (95603/1000000)⟩⟩, ⟨.polynomial 104, [44, 95, 37, 46, 43, 97, 86], ⟨127, true, (34803/200000)⟩⟩, ⟨.polynomial 105, [74, 58, 31, 47, 69, 98, 64], ⟨49, true, (224903/1000000)⟩⟩, ⟨.polynomial 106, [43, 59, 29, 48, 70, 5, 65], ⟨89, true, (215219/1000000)⟩⟩, ⟨.polynomial 121, [39, 115, 19, 10, 121, 99, 93], ⟨168, true, (3747/40000)⟩⟩, ⟨.polynomial 69, [36, 0, 30, 68, 105, 100, 70], ⟨568, true, (20299/125000)⟩⟩, ⟨.polynomial 107, [122, 62, 120, 79, 121, 97, 70], ⟨79, true, (52273/500000)⟩⟩]
def state82 : List Endpoint := [⟨79, true, (52273/500000)⟩, ⟨568, true, (20299/125000)⟩, ⟨168, true, (3747/40000)⟩, ⟨89, true, (215219/1000000)⟩, ⟨49, true, (224903/1000000)⟩, ⟨127, true, (34803/200000)⟩, ⟨357, true, (95603/1000000)⟩, ⟨346, true, (25643/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 70, [78, 97, 39, 98, 77, 63, 75], ⟨279, true, (145683/1000000)⟩⟩, ⟨.polynomial 71, [108, 98, 35, 99, 36, 64, 76], ⟨379, true, (30031/200000)⟩⟩, ⟨.polynomial 25, [62, 13, 114], ⟨24, true, (227883/500000)⟩⟩, ⟨.polynomial 27, [63, 121, 16], ⟨28, true, (12647/31250)⟩⟩, ⟨.polynomial 28, [12, 15, 11], ⟨34, true, (104909/250000)⟩⟩, ⟨.polynomial 72, [71, 90, 111], ⟨35, false, (853623/1000000)⟩⟩, ⟨.polynomial 29, [14, 124, 76], ⟨38, true, (390889/1000000)⟩⟩, ⟨.polynomial 73, [19, 127, 31], ⟨45, true, (13801/40000)⟩⟩]
def state83 : List Endpoint := [⟨45, true, (13801/40000)⟩, ⟨38, true, (390889/1000000)⟩, ⟨35, false, (853623/1000000)⟩, ⟨34, true, (104909/250000)⟩, ⟨28, true, (12647/31250)⟩, ⟨24, true, (227883/500000)⟩, ⟨379, true, (30031/200000)⟩, ⟨279, true, (145683/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨45, true, (13801/40000)⟩, ⟨38, true, (390889/1000000)⟩, ⟨35, false, (853623/1000000)⟩, ⟨34, true, (104909/250000)⟩, ⟨28, true, (12647/31250)⟩, ⟨24, true, (227883/500000)⟩, ⟨379, true, (30031/200000)⟩, ⟨279, true, (145683/1000000)⟩, ⟨79, true, (52273/500000)⟩, ⟨568, true, (20299/125000)⟩, ⟨168, true, (3747/40000)⟩, ⟨89, true, (215219/1000000)⟩, ⟨49, true, (224903/1000000)⟩, ⟨127, true, (34803/200000)⟩, ⟨357, true, (95603/1000000)⟩, ⟨346, true, (25643/250000)⟩, ⟨36, true, (16493/100000)⟩, ⟨178, true, (58329/500000)⟩, ⟨78, true, (159901/1000000)⟩, ⟨46, true, (76067/500000)⟩, ⟨47, true, (145991/1000000)⟩, ⟨268, true, (6317/62500)⟩, ⟨369, true, (149259/1000000)⟩, ⟨136, true, (81117/500000)⟩, ⟨689, true, (7061/62500)⟩, ⟨256, true, (72823/500000)⟩, ⟨489, true, (55591/500000)⟩, ⟨149, true, (24379/200000)⟩, ⟨18, true, (11439/100000)⟩, ⟨14, true, (4833/40000)⟩, ⟨578, true, (109003/1000000)⟩, ⟨457, true, (53017/500000)⟩, ⟨148, true, (14743/125000)⟩, ⟨235, true, (137633/1000000)⟩, ⟨156, true, (77141/250000)⟩, ⟨249, true, (480301/1000000)⟩, ⟨247, true, (195059/500000)⟩, ⟨124, true, (58837/125000)⟩, ⟨56, true, (332473/1000000)⟩, ⟨25, true, (386819/1000000)⟩, ⟨167, true, (30641/250000)⟩, ⟨478, true, (48787/500000)⟩, ⟨237, true, (104071/1000000)⟩, ⟨37, true, (201237/1000000)⟩, ⟨569, false, (571773/1000000)⟩, ⟨568, false, (349623/1000000)⟩, ⟨269, true, (198737/1000000)⟩, ⟨126, true, (4069/20000)⟩, ⟨26, true, (26329/125000)⟩, ⟨156, false, (492427/1000000)⟩, ⟨456, true, (12437/62500)⟩, ⟨378, false, (51289/100000)⟩, ⟨146, true, (87123/500000)⟩, ⟨368, true, (132959/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 39, 48, 49, 50, 53, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 73, 75, 76, 78, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 31, [79, 13, 70], ⟨125, true, (72003/200000)⟩⟩, ⟨.polynomial 32, [26, 22, 10], ⟨258, true, (40911/100000)⟩⟩, ⟨.polynomial 76, [81, 9, 69], ⟨259, true, (331683/1000000)⟩⟩, ⟨.polynomial 33, [50, 24, 13], ⟨128, true, (398197/1000000)⟩⟩, ⟨.polynomial 34, [25, 50, 28], ⟨289, true, (82557/200000)⟩⟩, ⟨.polynomial 35, [20, 80, 55], ⟨345, true, (98641/250000)⟩⟩, ⟨.polynomial 115, [21, 29, 58], ⟨134, true, (109763/250000)⟩⟩, ⟨.polynomial 77, [82, 60, 16], ⟨358, true, (388351/1000000)⟩⟩]
def state84 : List Endpoint := [⟨358, true, (388351/1000000)⟩, ⟨134, true, (109763/250000)⟩, ⟨345, true, (98641/250000)⟩, ⟨289, true, (82557/200000)⟩, ⟨128, true, (398197/1000000)⟩, ⟨259, true, (331683/1000000)⟩, ⟨258, true, (40911/100000)⟩, ⟨125, true, (72003/200000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 36, [22, 14, 75], ⟨359, true, (169379/500000)⟩⟩, ⟨.polynomial 78, [32, 62, 19], ⟨138, true, (97217/250000)⟩⟩, ⟨.polynomial 108, [63, 32, 34], ⟨389, true, (197597/500000)⟩⟩, ⟨.polynomial 109, [42, 83, 81], ⟨145, true, (146017/500000)⟩⟩, ⟨.polynomial 80, [82, 42, 29], ⟨158, true, (318661/1000000)⟩⟩, ⟨.polynomial 83, [14, 69], ⟨39, true, (127239/1000000)⟩⟩, ⟨.polynomial 122, [63, 59], ⟨158, false, (7481/10000)⟩⟩, ⟨.polynomial 85, [53, 59], ⟨69, true, (146647/1000000)⟩⟩]
def state85 : List Endpoint := [⟨69, true, (146647/1000000)⟩, ⟨158, false, (7481/10000)⟩, ⟨39, true, (127239/1000000)⟩, ⟨158, true, (318661/1000000)⟩, ⟨145, true, (146017/500000)⟩, ⟨389, true, (197597/500000)⟩, ⟨138, true, (97217/250000)⟩, ⟨359, true, (169379/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 86, [6, 67], ⟨137, true, (38781/200000)⟩⟩, ⟨.polynomial 39, [5], ⟨134, false, (353983/500000)⟩⟩, ⟨.polynomial 39, [11], ⟨145, false, (140237/250000)⟩⟩, ⟨.polynomial 40, [13], ⟨135, false, (151359/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 101, 39, 68, 21, 103, 97], ⟨368, true, (2663/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [86, 102, 40, 69, 109, 99, 48], ⟨169, true, (5091/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 43, 109, 70, 51, 59, 54], ⟨146, true, (87723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 44, 110, 71, 43, 59, 64], ⟨467, true, (153343/1000000)⟩⟩]
def state86 : List Endpoint := [⟨467, true, (153343/1000000)⟩, ⟨146, true, (87723/500000)⟩, ⟨169, true, (5091/50000)⟩, ⟨368, true, (2663/20000)⟩, ⟨135, false, (151359/250000)⟩, ⟨145, false, (140237/250000)⟩, ⟨134, false, (353983/500000)⟩, ⟨137, true, (38781/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 45, 111, 72, 36, 59, 50], ⟨469, true, (23849/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [27, 39, 114, 68, 87, 83], ⟨378, false, (256437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [88, 5, 113, 42, 88], ⟨36, false, (43679/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [89, 6, 114, 43, 27, 21, 100], ⟨456, true, (100013/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [90, 7, 115, 44, 36, 34, 94], ⟨679, true, (20981/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [91, 8, 116, 45, 40, 18], ⟨689, true, (2841/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [91, 61, 119, 50, 118, 57, 99], ⟨179, true, (48447/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [90, 3, 106, 46, 73, 67, 110], ⟨267, true, (72427/500000)⟩⟩]
def state87 : List Endpoint := [⟨267, true, (72427/500000)⟩, ⟨179, true, (48447/500000)⟩, ⟨689, true, (2841/25000)⟩, ⟨679, true, (20981/200000)⟩, ⟨456, true, (100013/500000)⟩, ⟨36, false, (43679/125000)⟩, ⟨378, false, (256437/500000)⟩, ⟨469, true, (23849/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨267, true, (72427/500000)⟩, ⟨179, true, (48447/500000)⟩, ⟨689, true, (2841/25000)⟩, ⟨679, true, (20981/200000)⟩, ⟨456, true, (100013/500000)⟩, ⟨36, false, (43679/125000)⟩, ⟨378, false, (256437/500000)⟩, ⟨469, true, (23849/125000)⟩, ⟨467, true, (153343/1000000)⟩, ⟨146, true, (87723/500000)⟩, ⟨169, true, (5091/50000)⟩, ⟨368, true, (2663/20000)⟩, ⟨135, false, (151359/250000)⟩, ⟨145, false, (140237/250000)⟩, ⟨134, false, (353983/500000)⟩, ⟨137, true, (38781/200000)⟩, ⟨69, true, (146647/1000000)⟩, ⟨158, false, (7481/10000)⟩, ⟨39, true, (127239/1000000)⟩, ⟨158, true, (318661/1000000)⟩, ⟨145, true, (146017/500000)⟩, ⟨359, true, (169379/500000)⟩, ⟨358, true, (388351/1000000)⟩, ⟨345, true, (98641/250000)⟩, ⟨289, true, (82557/200000)⟩, ⟨128, true, (398197/1000000)⟩, ⟨259, true, (331683/1000000)⟩, ⟨258, true, (40911/100000)⟩, ⟨125, true, (72003/200000)⟩, ⟨34, true, (104909/250000)⟩, ⟨28, true, (12647/31250)⟩, ⟨24, true, (227883/500000)⟩, ⟨379, true, (30031/200000)⟩, ⟨568, true, (20299/125000)⟩, ⟨168, true, (3747/40000)⟩, ⟨89, true, (215219/1000000)⟩, ⟨357, true, (95603/1000000)⟩, ⟨346, true, (25643/250000)⟩, ⟨36, true, (16493/100000)⟩, ⟨178, true, (58329/500000)⟩, ⟨78, true, (159901/1000000)⟩, ⟨46, true, (76067/500000)⟩, ⟨47, true, (145991/1000000)⟩, ⟨268, true, (6317/62500)⟩, ⟨369, true, (149259/1000000)⟩, ⟨136, true, (81117/500000)⟩, ⟨256, true, (72823/500000)⟩, ⟨18, true, (11439/100000)⟩, ⟨148, true, (14743/125000)⟩, ⟨235, true, (137633/1000000)⟩, ⟨156, true, (77141/250000)⟩, ⟨25, true, (386819/1000000)⟩, ⟨167, true, (30641/250000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 60, 64, 65, 66, 71, 72, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [58, 4, 74, 37, 12, 13], ⟨156, false, (122589/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [13, 70, 16, 37, 13], ⟨137, false, (416833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [14, 71, 17, 38, 25, 22], ⟨457, true, (53361/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [15, 72, 18, 39, 25, 22], ⟨578, true, (27493/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [61, 37, 15, 78, 97, 55, 34], ⟨26, true, (211333/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [62, 38, 16, 79, 89, 33, 30], ⟨126, true, (204081/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [63, 39, 17, 80, 87, 32, 30], ⟨269, true, (49971/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [64, 40, 18, 81, 64], ⟨568, false, (43679/125000)⟩⟩]
def state88 : List Endpoint := [⟨568, false, (43679/125000)⟩, ⟨269, true, (49971/250000)⟩, ⟨126, true, (204081/1000000)⟩, ⟨26, true, (211333/1000000)⟩, ⟨578, true, (27493/250000)⟩, ⟨457, true, (53361/500000)⟩, ⟨137, false, (416833/1000000)⟩, ⟨156, false, (122589/250000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 77, 79, 5, 39, 59, 100], ⟨27, true, (40371/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 78, 80, 6, 38, 100, 99], ⟨37, true, (202099/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [9, 62, 77, 79, 59, 94, 93], ⟨237, true, (20831/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [10, 63, 78, 80, 83, 59, 81], ⟨478, true, (9773/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [66, 77, 78, 8, 101, 59, 99], ⟨17, true, (95809/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [67, 78, 79, 9, 63, 47, 23], ⟨167, true, (3849/31250)⟩⟩, ⟨.polynomial 41, [9, 55, 94], ⟨24, true, (456467/1000000)⟩⟩, ⟨.polynomial 42, [6, 103, 93], ⟨25, true, (77571/200000)⟩⟩]
def state89 : List Endpoint := [⟨25, true, (77571/200000)⟩, ⟨24, true, (456467/1000000)⟩, ⟨167, true, (3849/31250)⟩, ⟨17, true, (95809/1000000)⟩, ⟨478, true, (9773/100000)⟩, ⟨237, true, (20831/200000)⟩, ⟨37, true, (202099/1000000)⟩, ⟨27, true, (40371/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 43, [11, 102, 59], ⟨28, true, (81081/200000)⟩⟩, ⟨.polynomial 0, [55, 103, 28], ⟨38, true, (9777/25000)⟩⟩, ⟨.polynomial 88, [60, 106, 15], ⟨45, true, (345713/1000000)⟩⟩, ⟨.polynomial 45, [107, 59, 15], ⟨58, true, (362873/1000000)⟩⟩, ⟨.polynomial 46, [100, 66, 24], ⟨245, true, (27417/62500)⟩⟩, ⟨.polynomial 47, [101, 15, 30], ⟨124, true, (472527/1000000)⟩⟩, ⟨.polynomial 48, [102, 22, 30], ⟨247, true, (391197/1000000)⟩⟩, ⟨.polynomial 49, [103, 16, 30], ⟨249, true, (120919/250000)⟩⟩]
def state90 : List Endpoint := [⟨249, true, (120919/250000)⟩, ⟨247, true, (391197/1000000)⟩, ⟨124, true, (472527/1000000)⟩, ⟨245, true, (27417/62500)⟩, ⟨58, true, (362873/1000000)⟩, ⟨45, true, (345713/1000000)⟩, ⟨38, true, (9777/25000)⟩, ⟨28, true, (81081/200000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 51, [18, 67, 58], ⟨128, true, (99707/250000)⟩⟩, ⟨.polynomial 53, [62, 99, 29], ⟨345, true, (197799/500000)⟩⟩, ⟨.polynomial 117, [63, 71, 35], ⟨134, true, (110063/250000)⟩⟩, ⟨.polynomial 90, [64, 71, 34], ⟨349, true, (442623/1000000)⟩⟩, ⟨.polynomial 55, [102, 39, 61], ⟨358, true, (194271/500000)⟩⟩, ⟨.polynomial 56, [74, 40, 63], ⟨138, true, (389059/1000000)⟩⟩, ⟨.polynomial 58, [41, 74, 32], ⟨389, true, (396049/1000000)⟩⟩, ⟨.polynomial 91, [28, 102, 100], ⟨145, true, (146361/500000)⟩⟩]
def state91 : List Endpoint := [⟨145, true, (146361/500000)⟩, ⟨389, true, (396049/1000000)⟩, ⟨138, true, (389059/1000000)⟩, ⟨358, true, (194271/500000)⟩, ⟨349, true, (442623/1000000)⟩, ⟨134, true, (110063/250000)⟩, ⟨345, true, (197799/500000)⟩, ⟨128, true, (99707/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨145, true, (146361/500000)⟩, ⟨389, true, (396049/1000000)⟩, ⟨138, true, (389059/1000000)⟩, ⟨358, true, (194271/500000)⟩, ⟨349, true, (442623/1000000)⟩, ⟨134, true, (110063/250000)⟩, ⟨345, true, (197799/500000)⟩, ⟨128, true, (99707/250000)⟩, ⟨249, true, (120919/250000)⟩, ⟨247, true, (391197/1000000)⟩, ⟨124, true, (472527/1000000)⟩, ⟨245, true, (27417/62500)⟩, ⟨58, true, (362873/1000000)⟩, ⟨45, true, (345713/1000000)⟩, ⟨38, true, (9777/25000)⟩, ⟨28, true, (81081/200000)⟩, ⟨25, true, (77571/200000)⟩, ⟨24, true, (456467/1000000)⟩, ⟨167, true, (3849/31250)⟩, ⟨17, true, (95809/1000000)⟩, ⟨478, true, (9773/100000)⟩, ⟨237, true, (20831/200000)⟩, ⟨37, true, (202099/1000000)⟩, ⟨568, false, (43679/125000)⟩, ⟨269, true, (49971/250000)⟩, ⟨126, true, (204081/1000000)⟩, ⟨26, true, (211333/1000000)⟩, ⟨578, true, (27493/250000)⟩, ⟨137, false, (416833/1000000)⟩, ⟨156, false, (122589/250000)⟩, ⟨179, true, (48447/500000)⟩, ⟨679, true, (20981/200000)⟩, ⟨456, true, (100013/500000)⟩, ⟨36, false, (43679/125000)⟩, ⟨378, false, (256437/500000)⟩, ⟨146, true, (87723/500000)⟩, ⟨368, true, (2663/20000)⟩, ⟨135, false, (151359/250000)⟩, ⟨134, false, (353983/500000)⟩, ⟨69, true, (146647/1000000)⟩, ⟨158, false, (7481/10000)⟩, ⟨39, true, (127239/1000000)⟩, ⟨359, true, (169379/500000)⟩, ⟨258, true, (40911/100000)⟩, ⟨125, true, (72003/200000)⟩, ⟨34, true, (104909/250000)⟩, ⟨379, true, (30031/200000)⟩, ⟨89, true, (215219/1000000)⟩, ⟨357, true, (95603/1000000)⟩, ⟨346, true, (25643/250000)⟩, ⟨178, true, (58329/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 33, 35, 36, 37, 38, 41, 43, 44, 46, 48, 49, 50, 53, 59, 60, 61, 64, 67, 68, 69, 71, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 59, [67, 65, 18], ⟨156, true, (19323/62500)⟩⟩, ⟨.polynomial 92, [68, 28, 51], ⟨158, true, (31963/100000)⟩⟩, ⟨.polynomial 60, [67, 66, 33], ⟨569, true, (58181/200000)⟩⟩, ⟨.polynomial 93, [30, 67, 66], ⟨589, true, (73993/250000)⟩⟩, ⟨.polynomial 1, [95, 76, 93, 85, 37], ⟨235, true, (34427/250000)⟩⟩, ⟨.polynomial 110, [50, 75, 18, 79, 61], ⟨48, true, (123661/1000000)⟩⟩, ⟨.polynomial 4, [11, 76, 80, 6, 62], ⟨148, true, (11843/100000)⟩⟩, ⟨.polynomial 119, [13, 74, 55, 7, 44], ⟨457, true, (10699/100000)⟩⟩]
def state92 : List Endpoint := [⟨457, true, (10699/100000)⟩, ⟨148, true, (11843/100000)⟩, ⟨48, true, (123661/1000000)⟩, ⟨235, true, (34427/250000)⟩, ⟨589, true, (73993/250000)⟩, ⟨569, true, (58181/200000)⟩, ⟨158, true, (31963/100000)⟩, ⟨156, true, (19323/62500)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 95, [56, 6, 11, 75, 45], ⟨578, true, (22031/200000)⟩⟩, ⟨.polynomial 61, [97, 78, 28, 14, 37], ⟨14, true, (121941/1000000)⟩⟩, ⟨.polynomial 96, [98, 60, 29, 12, 38], ⟨18, true, (28863/250000)⟩⟩, ⟨.polynomial 62, [16, 41, 82, 80, 39], ⟨149, true, (123087/1000000)⟩⟩, ⟨.polynomial 97, [14, 42, 83, 62, 40], ⟨189, true, (23293/200000)⟩⟩, ⟨.polynomial 64, [87, 9, 14, 83, 68], ⟨489, true, (111813/1000000)⟩⟩, ⟨.polynomial 8, [9, 98, 86, 29, 95, 26, 73], ⟨256, true, (29277/200000)⟩⟩, ⟨.polynomial 102, [99, 23, 62, 93, 54, 92, 77], ⟨689, true, (28491/250000)⟩⟩]
def state93 : List Endpoint := [⟨689, true, (28491/250000)⟩, ⟨256, true, (29277/200000)⟩, ⟨489, true, (111813/1000000)⟩, ⟨189, true, (23293/200000)⟩, ⟨149, true, (123087/1000000)⟩, ⟨18, true, (28863/250000)⟩, ⟨14, true, (121941/1000000)⟩, ⟨578, true, (22031/200000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 12, [89, 94, 15, 99, 88, 26, 73], ⟨136, true, (162563/1000000)⟩⟩, ⟨.polynomial 13, [89, 25, 14, 100, 59, 95, 74], ⟨369, true, (75029/500000)⟩⟩, ⟨.polynomial 103, [88, 99, 21, 96, 92, 3, 74], ⟨268, true, (101457/1000000)⟩⟩, ⟨.polynomial 66, [9, 67, 88, 108, 38, 25, 56], ⟨47, true, (36763/250000)⟩⟩, ⟨.polynomial 15, [88, 109, 104, 26, 14, 92, 75], ⟨46, true, (6099/40000)⟩⟩, ⟨.polynomial 118, [40, 24, 71, 110, 10, 69, 58], ⟨78, true, (32299/200000)⟩⟩, ⟨.polynomial 20, [85, 95, 9, 70, 52, 25, 76], ⟨178, true, (117203/1000000)⟩⟩, ⟨.polynomial 120, [40, 95, 36, 104, 39, 72, 80], ⟨36, true, (10361/62500)⟩⟩]
def state94 : List Endpoint := [⟨36, true, (10361/62500)⟩, ⟨178, true, (117203/1000000)⟩, ⟨78, true, (32299/200000)⟩, ⟨46, true, (6099/40000)⟩, ⟨47, true, (36763/250000)⟩, ⟨268, true, (101457/1000000)⟩, ⟨369, true, (75029/500000)⟩, ⟨136, true, (162563/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 67, [115, 92, 104, 3, 38, 102, 84], ⟨346, true, (102851/1000000)⟩⟩, ⟨.polynomial 113, [116, 16, 105, 111, 39, 101, 85], ⟨357, true, (96013/1000000)⟩⟩, ⟨.polynomial 104, [43, 93, 37, 45, 42, 95, 84], ⟨127, true, (174711/1000000)⟩⟩, ⟨.polynomial 105, [72, 57, 31, 46, 68, 96, 55], ⟨49, true, (22767/100000)⟩⟩, ⟨.polynomial 106, [42, 58, 29, 47, 69, 5, 56], ⟨89, true, (43543/200000)⟩⟩, ⟨.polynomial 121, [39, 113, 19, 10, 119, 97, 91], ⟨168, true, (94153/1000000)⟩⟩, ⟨.polynomial 69, [36, 0, 30, 66, 103, 98, 68], ⟨568, true, (20427/125000)⟩⟩, ⟨.polynomial 107, [120, 61, 118, 77, 119, 95, 68], ⟨79, true, (52637/500000)⟩⟩]
def state95 : List Endpoint := [⟨79, true, (52637/500000)⟩, ⟨568, true, (20427/125000)⟩, ⟨168, true, (94153/1000000)⟩, ⟨89, true, (43543/200000)⟩, ⟨49, true, (22767/100000)⟩, ⟨127, true, (174711/1000000)⟩, ⟨357, true, (96013/1000000)⟩, ⟨346, true, (102851/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨79, true, (52637/500000)⟩, ⟨568, true, (20427/125000)⟩, ⟨168, true, (94153/1000000)⟩, ⟨89, true, (43543/200000)⟩, ⟨49, true, (22767/100000)⟩, ⟨127, true, (174711/1000000)⟩, ⟨357, true, (96013/1000000)⟩, ⟨346, true, (102851/1000000)⟩, ⟨36, true, (10361/62500)⟩, ⟨178, true, (117203/1000000)⟩, ⟨78, true, (32299/200000)⟩, ⟨46, true, (6099/40000)⟩, ⟨47, true, (36763/250000)⟩, ⟨268, true, (101457/1000000)⟩, ⟨369, true, (75029/500000)⟩, ⟨136, true, (162563/1000000)⟩, ⟨689, true, (28491/250000)⟩, ⟨256, true, (29277/200000)⟩, ⟨489, true, (111813/1000000)⟩, ⟨149, true, (123087/1000000)⟩, ⟨18, true, (28863/250000)⟩, ⟨14, true, (121941/1000000)⟩, ⟨578, true, (22031/200000)⟩, ⟨457, true, (10699/100000)⟩, ⟨148, true, (11843/100000)⟩, ⟨235, true, (34427/250000)⟩, ⟨156, true, (19323/62500)⟩, ⟨138, true, (389059/1000000)⟩, ⟨358, true, (194271/500000)⟩, ⟨128, true, (99707/250000)⟩, ⟨249, true, (120919/250000)⟩, ⟨247, true, (391197/1000000)⟩, ⟨124, true, (472527/1000000)⟩, ⟨25, true, (77571/200000)⟩, ⟨167, true, (3849/31250)⟩, ⟨478, true, (9773/100000)⟩, ⟨237, true, (20831/200000)⟩, ⟨37, true, (202099/1000000)⟩, ⟨568, false, (43679/125000)⟩, ⟨269, true, (49971/250000)⟩, ⟨126, true, (204081/1000000)⟩, ⟨26, true, (211333/1000000)⟩, ⟨156, false, (122589/250000)⟩, ⟨179, true, (48447/500000)⟩, ⟨456, true, (100013/500000)⟩, ⟨36, false, (43679/125000)⟩, ⟨378, false, (256437/500000)⟩, ⟨146, true, (87723/500000)⟩, ⟨368, true, (2663/20000)⟩, ⟨158, false, (7481/10000)⟩, ⟨258, true, (40911/100000)⟩, ⟨125, true, (72003/200000)⟩, ⟨56, false, (597/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 31, 34, 35, 39, 40, 41, 42, 48, 50, 52, 53, 54, 55, 56, 57, 58, 61, 62, 64, 65, 66, 67, 68, 72, 75, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 70, [51, 64, 29, 65, 50, 43, 49], ⟨279, true, (147323/1000000)⟩⟩, ⟨.polynomial 71, [75, 65, 28, 66, 29, 44, 50], ⟨379, true, (151451/1000000)⟩⟩, ⟨.polynomial 25, [43, 13, 80], ⟨24, true, (57101/125000)⟩⟩, ⟨.polynomial 27, [44, 87, 16], ⟨28, true, (40579/100000)⟩⟩, ⟨.polynomial 28, [12, 15, 11], ⟨34, true, (210551/500000)⟩⟩, ⟨.polynomial 72, [50, 57, 78], ⟨35, false, (106679/125000)⟩⟩, ⟨.polynomial 29, [14, 90, 54], ⟨38, true, (195963/500000)⟩⟩, ⟨.polynomial 73, [19, 93, 30], ⟨45, true, (173521/500000)⟩⟩]
def state96 : List Endpoint := [⟨45, true, (173521/500000)⟩, ⟨38, true, (195963/500000)⟩, ⟨35, false, (106679/125000)⟩, ⟨34, true, (210551/500000)⟩, ⟨28, true, (40579/100000)⟩, ⟨24, true, (57101/125000)⟩, ⟨379, true, (151451/1000000)⟩, ⟨279, true, (147323/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 31, [85, 13, 76], ⟨125, true, (360711/1000000)⟩⟩, ⟨.polynomial 32, [26, 22, 10], ⟨258, true, (205629/500000)⟩⟩, ⟨.polynomial 76, [87, 9, 75], ⟨259, true, (333323/1000000)⟩⟩, ⟨.polynomial 33, [51, 24, 13], ⟨128, true, (399691/1000000)⟩⟩, ⟨.polynomial 34, [25, 51, 28], ⟨289, true, (83061/200000)⟩⟩, ⟨.polynomial 35, [20, 86, 57], ⟨345, true, (395877/1000000)⟩⟩, ⟨.polynomial 115, [21, 29, 61], ⟨134, true, (22043/50000)⟩⟩, ⟨.polynomial 77, [88, 63, 16], ⟨358, true, (194783/500000)⟩⟩]
def state97 : List Endpoint := [⟨358, true, (194783/500000)⟩, ⟨134, true, (22043/50000)⟩, ⟨345, true, (395877/1000000)⟩, ⟨289, true, (83061/200000)⟩, ⟨128, true, (399691/1000000)⟩, ⟨259, true, (333323/1000000)⟩, ⟨258, true, (205629/500000)⟩, ⟨125, true, (360711/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 36, [22, 14, 81], ⟨359, true, (21279/62500)⟩⟩, ⟨.polynomial 78, [32, 65, 19], ⟨138, true, (194933/500000)⟩⟩, ⟨.polynomial 108, [66, 32, 34], ⟨389, true, (99293/250000)⟩⟩, ⟨.polynomial 109, [42, 89, 87], ⟨145, true, (29299/100000)⟩⟩, ⟨.polynomial 80, [88, 42, 29], ⟨158, true, (160179/500000)⟩⟩, ⟨.polynomial 83, [14, 75], ⟨39, true, (127577/1000000)⟩⟩, ⟨.polynomial 122, [64, 60], ⟨158, false, (372371/500000)⟩⟩, ⟨.polynomial 86, [5, 69], ⟨137, true, (194409/1000000)⟩⟩]
def state98 : List Endpoint := [⟨137, true, (194409/1000000)⟩, ⟨158, false, (372371/500000)⟩, ⟨39, true, (127577/1000000)⟩, ⟨158, true, (160179/500000)⟩, ⟨145, true, (29299/100000)⟩, ⟨389, true, (99293/250000)⟩, ⟨138, true, (194933/500000)⟩, ⟨359, true, (21279/62500)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 39, [4], ⟨134, false, (70701/100000)⟩⟩, ⟨.polynomial 39, [10], ⟨145, false, (27957/50000)⟩⟩, ⟨.polynomial 40, [12], ⟨135, false, (604123/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [90, 105, 38, 68, 20, 107, 102], ⟨368, true, (13329/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [91, 106, 39, 69, 113, 104, 47], ⟨169, true, (20443/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [90, 42, 113, 70, 50, 61, 53], ⟨146, true, (88131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 43, 114, 71, 42, 61, 65], ⟨467, true, (153841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [92, 44, 115, 72, 35, 61, 49], ⟨469, true, (96159/500000)⟩⟩]
def state99 : List Endpoint := [⟨469, true, (96159/500000)⟩, ⟨467, true, (153841/1000000)⟩, ⟨146, true, (88131/500000)⟩, ⟨169, true, (20443/200000)⟩, ⟨368, true, (13329/100000)⟩, ⟨135, false, (604123/1000000)⟩, ⟨145, false, (27957/50000)⟩, ⟨134, false, (70701/100000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨469, true, (96159/500000)⟩, ⟨467, true, (153841/1000000)⟩, ⟨146, true, (88131/500000)⟩, ⟨169, true, (20443/200000)⟩, ⟨368, true, (13329/100000)⟩, ⟨135, false, (604123/1000000)⟩, ⟨145, false, (27957/50000)⟩, ⟨134, false, (70701/100000)⟩, ⟨137, true, (194409/1000000)⟩, ⟨158, false, (372371/500000)⟩, ⟨39, true, (127577/1000000)⟩, ⟨158, true, (160179/500000)⟩, ⟨145, true, (29299/100000)⟩, ⟨389, true, (99293/250000)⟩, ⟨359, true, (21279/62500)⟩, ⟨358, true, (194783/500000)⟩, ⟨345, true, (395877/1000000)⟩, ⟨289, true, (83061/200000)⟩, ⟨128, true, (399691/1000000)⟩, ⟨259, true, (333323/1000000)⟩, ⟨258, true, (205629/500000)⟩, ⟨125, true, (360711/1000000)⟩, ⟨45, true, (173521/500000)⟩, ⟨35, false, (106679/125000)⟩, ⟨34, true, (210551/500000)⟩, ⟨28, true, (40579/100000)⟩, ⟨24, true, (57101/125000)⟩, ⟨379, true, (151451/1000000)⟩, ⟨79, true, (52637/500000)⟩, ⟨568, true, (20427/125000)⟩, ⟨168, true, (94153/1000000)⟩, ⟨89, true, (43543/200000)⟩, ⟨357, true, (96013/1000000)⟩, ⟨346, true, (102851/1000000)⟩, ⟨36, true, (10361/62500)⟩, ⟨178, true, (117203/1000000)⟩, ⟨78, true, (32299/200000)⟩, ⟨46, true, (6099/40000)⟩, ⟨47, true, (36763/250000)⟩, ⟨268, true, (101457/1000000)⟩, ⟨369, true, (75029/500000)⟩, ⟨136, true, (162563/1000000)⟩, ⟨256, true, (29277/200000)⟩, ⟨149, true, (123087/1000000)⟩, ⟨18, true, (28863/250000)⟩, ⟨457, true, (10699/100000)⟩, ⟨148, true, (11843/100000)⟩, ⟨235, true, (34427/250000)⟩, ⟨156, true, (19323/62500)⟩, ⟨247, true, (391197/1000000)⟩, ⟨25, true, (77571/200000)⟩, ⟨167, true, (3849/31250)⟩, ⟨237, true, (20831/200000)⟩, ⟨37, true, (202099/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 55, 56, 57, 58, 63, 65, 66, 68, 69, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [23, 32, 85, 53, 60, 56], ⟨378, false, (25643/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [61, 5, 84, 35, 61], ⟨36, false, (87323/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [62, 6, 85, 36, 24, 18, 73], ⟨456, true, (200767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [63, 7, 86, 37, 31, 30, 67], ⟨679, true, (52643/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [64, 8, 87, 38, 35, 17], ⟨689, true, (11459/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 50, 90, 43, 89, 48, 72], ⟨179, true, (19411/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [63, 3, 79, 39, 58, 55, 82], ⟨267, true, (9067/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [64, 4, 80, 40, 12, 13], ⟨156, false, (61113/125000)⟩⟩]
def state100 : List Endpoint := [⟨156, false, (61113/125000)⟩, ⟨267, true, (9067/62500)⟩, ⟨179, true, (19411/200000)⟩, ⟨689, true, (11459/100000)⟩, ⟨679, true, (52643/500000)⟩, ⟨456, true, (200767/1000000)⟩, ⟨36, false, (87323/250000)⟩, ⟨378, false, (25643/50000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [13, 76, 16, 40, 13], ⟨137, false, (41511/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [14, 77, 17, 41, 25, 21], ⟨457, true, (53753/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [15, 78, 18, 42, 25, 21], ⟨578, true, (27721/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [67, 40, 15, 84, 101, 61, 36], ⟨26, true, (10591/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [68, 41, 16, 85, 93, 33, 30], ⟨126, true, (51137/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [69, 42, 17, 86, 91, 32, 30], ⟨269, true, (200729/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [70, 43, 18, 87, 70], ⟨568, false, (87323/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [21, 83, 85, 5, 41, 65, 104], ⟨27, true, (202553/1000000)⟩⟩]
def state101 : List Endpoint := [⟨27, true, (202553/1000000)⟩, ⟨568, false, (87323/250000)⟩, ⟨269, true, (200729/1000000)⟩, ⟨126, true, (51137/250000)⟩, ⟨26, true, (10591/50000)⟩, ⟨578, true, (27721/250000)⟩, ⟨457, true, (53753/500000)⟩, ⟨137, false, (41511/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [8, 67, 82, 84, 63, 97, 96], ⟨237, true, (104263/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 68, 83, 85, 88, 63, 86], ⟨478, true, (97837/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [72, 82, 83, 7, 104, 62, 102], ⟨17, true, (95949/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [73, 83, 84, 8, 67, 49, 22], ⟨167, true, (6183/50000)⟩⟩, ⟨.polynomial 41, [8, 57, 97], ⟨24, true, (91459/200000)⟩⟩, ⟨.polynomial 42, [5, 106, 97], ⟨25, true, (388553/1000000)⟩⟩, ⟨.polynomial 43, [10, 105, 61], ⟨28, true, (406277/1000000)⟩⟩, ⟨.polynomial 0, [57, 106, 27], ⟨38, true, (196033/500000)⟩⟩]
def state102 : List Endpoint := [⟨38, true, (196033/500000)⟩, ⟨28, true, (406277/1000000)⟩, ⟨25, true, (388553/1000000)⟩, ⟨24, true, (91459/200000)⟩, ⟨167, true, (6183/50000)⟩, ⟨17, true, (95949/1000000)⟩, ⟨478, true, (97837/1000000)⟩, ⟨237, true, (104263/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 88, [62, 109, 14], ⟨45, true, (173779/500000)⟩⟩, ⟨.polynomial 45, [110, 61, 14], ⟨58, true, (365379/1000000)⟩⟩, ⟨.polynomial 46, [103, 68, 23], ⟨245, true, (55019/125000)⟩⟩, ⟨.polynomial 47, [104, 14, 29], ⟨124, true, (47381/100000)⟩⟩, ⟨.polynomial 48, [105, 21, 29], ⟨247, true, (391913/1000000)⟩⟩, ⟨.polynomial 49, [106, 15, 29], ⟨249, true, (486047/1000000)⟩⟩, ⟨.polynomial 51, [17, 69, 60], ⟨128, true, (200079/500000)⟩⟩, ⟨.polynomial 53, [64, 104, 28], ⟨345, true, (198309/500000)⟩⟩]
def state103 : List Endpoint := [⟨345, true, (198309/500000)⟩, ⟨128, true, (200079/500000)⟩, ⟨249, true, (486047/1000000)⟩, ⟨247, true, (391913/1000000)⟩, ⟨124, true, (47381/100000)⟩, ⟨245, true, (55019/125000)⟩, ⟨58, true, (365379/1000000)⟩, ⟨45, true, (173779/500000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨345, true, (198309/500000)⟩, ⟨128, true, (200079/500000)⟩, ⟨249, true, (486047/1000000)⟩, ⟨247, true, (391913/1000000)⟩, ⟨124, true, (47381/100000)⟩, ⟨245, true, (55019/125000)⟩, ⟨58, true, (365379/1000000)⟩, ⟨45, true, (173779/500000)⟩, ⟨38, true, (196033/500000)⟩, ⟨28, true, (406277/1000000)⟩, ⟨25, true, (388553/1000000)⟩, ⟨24, true, (91459/200000)⟩, ⟨167, true, (6183/50000)⟩, ⟨17, true, (95949/1000000)⟩, ⟨478, true, (97837/1000000)⟩, ⟨237, true, (104263/1000000)⟩, ⟨27, true, (202553/1000000)⟩, ⟨568, false, (87323/250000)⟩, ⟨269, true, (200729/1000000)⟩, ⟨126, true, (51137/250000)⟩, ⟨26, true, (10591/50000)⟩, ⟨578, true, (27721/250000)⟩, ⟨457, true, (53753/500000)⟩, ⟨137, false, (41511/100000)⟩, ⟨156, false, (61113/125000)⟩, ⟨179, true, (19411/200000)⟩, ⟨689, true, (11459/100000)⟩, ⟨679, true, (52643/500000)⟩, ⟨456, true, (200767/1000000)⟩, ⟨36, false, (87323/250000)⟩, ⟨378, false, (25643/50000)⟩, ⟨469, true, (96159/500000)⟩, ⟨146, true, (88131/500000)⟩, ⟨368, true, (13329/100000)⟩, ⟨135, false, (604123/1000000)⟩, ⟨134, false, (70701/100000)⟩, ⟨158, false, (372371/500000)⟩, ⟨39, true, (127577/1000000)⟩, ⟨359, true, (21279/62500)⟩, ⟨258, true, (205629/500000)⟩, ⟨125, true, (360711/1000000)⟩, ⟨34, true, (210551/500000)⟩, ⟨379, true, (151451/1000000)⟩, ⟨568, true, (20427/125000)⟩, ⟨168, true, (94153/1000000)⟩, ⟨89, true, (43543/200000)⟩, ⟨357, true, (96013/1000000)⟩, ⟨346, true, (102851/1000000)⟩, ⟨178, true, (117203/1000000)⟩, ⟨369, true, (75029/500000)⟩, ⟨136, true, (162563/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 41, 42, 46, 52, 53, 56, 59, 61, 62, 63, 64, 65, 67, 72, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 117, [47, 50, 32], ⟨134, true, (110419/250000)⟩⟩, ⟨.polynomial 90, [48, 50, 32], ⟨349, true, (445227/1000000)⟩⟩, ⟨.polynomial 55, [72, 35, 45], ⟨358, true, (194853/500000)⟩⟩, ⟨.polynomial 56, [53, 36, 47], ⟨138, true, (195003/500000)⟩⟩, ⟨.polynomial 58, [37, 53, 30], ⟨389, true, (198969/500000)⟩⟩, ⟨.polynomial 91, [27, 72, 70], ⟨145, true, (146753/500000)⟩⟩, ⟨.polynomial 59, [71, 69, 18], ⟨156, true, (15483/50000)⟩⟩, ⟨.polynomial 92, [72, 28, 55], ⟨158, true, (321087/1000000)⟩⟩]
def state104 : List Endpoint := [⟨158, true, (321087/1000000)⟩, ⟨156, true, (15483/50000)⟩, ⟨145, true, (146753/500000)⟩, ⟨389, true, (198969/500000)⟩, ⟨138, true, (195003/500000)⟩, ⟨358, true, (194853/500000)⟩, ⟨349, true, (445227/1000000)⟩, ⟨134, true, (110419/250000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 60, [71, 70, 35], ⟨569, true, (145643/500000)⟩⟩, ⟨.polynomial 93, [30, 71, 70], ⟨589, true, (74221/250000)⟩⟩, ⟨.polynomial 1, [97, 80, 95, 87, 39], ⟨235, true, (34441/250000)⟩⟩, ⟨.polynomial 110, [52, 79, 18, 83, 65], ⟨48, true, (31049/250000)⟩⟩, ⟨.polynomial 4, [11, 80, 84, 6, 66], ⟨148, true, (118787/1000000)⟩⟩, ⟨.polynomial 119, [13, 78, 59, 7, 47], ⟨457, true, (107703/1000000)⟩⟩, ⟨.polynomial 95, [60, 6, 11, 79, 48], ⟨578, true, (55511/500000)⟩⟩, ⟨.polynomial 61, [99, 82, 28, 14, 38], ⟨14, true, (30731/250000)⟩⟩]
def state105 : List Endpoint := [⟨14, true, (30731/250000)⟩, ⟨578, true, (55511/500000)⟩, ⟨457, true, (107703/1000000)⟩, ⟨148, true, (118787/1000000)⟩, ⟨48, true, (31049/250000)⟩, ⟨235, true, (34441/250000)⟩, ⟨589, true, (74221/250000)⟩, ⟨569, true, (145643/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 96, [100, 64, 29, 12, 39], ⟨18, true, (29101/250000)⟩⟩, ⟨.polynomial 62, [16, 42, 86, 84, 40], ⟨149, true, (124101/1000000)⟩⟩, ⟨.polynomial 97, [14, 43, 87, 66, 41], ⟨189, true, (117443/1000000)⟩⟩, ⟨.polynomial 123, [99, 14, 64, 52, 76], ⟨689, true, (57357/500000)⟩⟩, ⟨.polynomial 64, [92, 10, 15, 88, 73], ⟨489, true, (56133/500000)⟩⟩, ⟨.polynomial 8, [10, 101, 91, 30, 98, 27, 78], ⟨256, true, (7347/50000)⟩⟩, ⟨.polynomial 12, [93, 96, 15, 101, 92, 26, 77], ⟨136, true, (81401/500000)⟩⟩, ⟨.polynomial 13, [93, 25, 14, 102, 61, 97, 78], ⟨369, true, (150659/1000000)⟩⟩]
def state106 : List Endpoint := [⟨369, true, (150659/1000000)⟩, ⟨136, true, (81401/500000)⟩, ⟨256, true, (7347/50000)⟩, ⟨489, true, (56133/500000)⟩, ⟨689, true, (57357/500000)⟩, ⟨189, true, (117443/1000000)⟩, ⟨149, true, (124101/1000000)⟩, ⟨18, true, (29101/250000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 103, [92, 101, 21, 98, 96, 2, 78], ⟨268, true, (20347/200000)⟩⟩, ⟨.polynomial 66, [9, 71, 92, 110, 38, 25, 59], ⟨47, true, (18483/125000)⟩⟩, ⟨.polynomial 15, [92, 111, 106, 26, 14, 96, 79], ⟨46, true, (76363/500000)⟩⟩, ⟨.polynomial 118, [40, 24, 75, 112, 10, 73, 61], ⟨78, true, (162733/1000000)⟩⟩, ⟨.polynomial 20, [89, 99, 9, 74, 53, 25, 80], ⟨178, true, (14703/125000)⟩⟩, ⟨.polynomial 120, [40, 99, 36, 106, 39, 76, 84], ⟨36, true, (166397/1000000)⟩⟩, ⟨.polynomial 67, [117, 96, 106, 3, 38, 104, 88], ⟨346, true, (103051/1000000)⟩⟩, ⟨.polynomial 113, [118, 16, 107, 113, 39, 104, 89], ⟨357, true, (96313/1000000)⟩⟩]
def state107 : List Endpoint := [⟨357, true, (96313/1000000)⟩, ⟨346, true, (103051/1000000)⟩, ⟨36, true, (166397/1000000)⟩, ⟨178, true, (14703/125000)⟩, ⟨78, true, (162733/1000000)⟩, ⟨46, true, (76363/500000)⟩, ⟨47, true, (18483/125000)⟩, ⟨268, true, (20347/200000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 104, [43, 97, 37, 45, 42, 99, 88], ⟨127, true, (175211/1000000)⟩⟩, ⟨.polynomial 105, [74, 58, 31, 46, 70, 100, 56], ⟨49, true, (57487/250000)⟩⟩, ⟨.polynomial 121, [38, 114, 18, 9, 120, 100, 94], ⟨168, true, (2363/25000)⟩⟩, ⟨.polynomial 69, [35, 0, 29, 68, 106, 101, 70], ⟨568, true, (32837/200000)⟩⟩, ⟨.polynomial 107, [121, 61, 119, 78, 120, 98, 70], ⟨79, true, (21163/200000)⟩⟩, ⟨.polynomial 70, [77, 98, 38, 99, 76, 62, 73], ⟨279, true, (148609/1000000)⟩⟩, ⟨.polynomial 71, [109, 99, 34, 100, 35, 63, 74], ⟨379, true, (19061/125000)⟩⟩, ⟨.polynomial 25, [59, 12, 113], ⟨24, true, (228773/500000)⟩⟩]
def state108 : List Endpoint := [⟨24, true, (228773/500000)⟩, ⟨379, true, (19061/125000)⟩, ⟨279, true, (148609/1000000)⟩, ⟨79, true, (21163/200000)⟩, ⟨568, true, (32837/200000)⟩, ⟨168, true, (2363/25000)⟩, ⟨49, true, (57487/250000)⟩, ⟨127, true, (175211/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨24, true, (228773/500000)⟩, ⟨379, true, (19061/125000)⟩, ⟨279, true, (148609/1000000)⟩, ⟨79, true, (21163/200000)⟩, ⟨568, true, (32837/200000)⟩, ⟨168, true, (2363/25000)⟩, ⟨49, true, (57487/250000)⟩, ⟨127, true, (175211/1000000)⟩, ⟨357, true, (96313/1000000)⟩, ⟨346, true, (103051/1000000)⟩, ⟨36, true, (166397/1000000)⟩, ⟨178, true, (14703/125000)⟩, ⟨78, true, (162733/1000000)⟩, ⟨46, true, (76363/500000)⟩, ⟨47, true, (18483/125000)⟩, ⟨268, true, (20347/200000)⟩, ⟨369, true, (150659/1000000)⟩, ⟨136, true, (81401/500000)⟩, ⟨256, true, (7347/50000)⟩, ⟨489, true, (56133/500000)⟩, ⟨689, true, (57357/500000)⟩, ⟨149, true, (124101/1000000)⟩, ⟨18, true, (29101/250000)⟩, ⟨14, true, (30731/250000)⟩, ⟨578, true, (55511/500000)⟩, ⟨457, true, (107703/1000000)⟩, ⟨148, true, (118787/1000000)⟩, ⟨235, true, (34441/250000)⟩, ⟨247, true, (391913/1000000)⟩, ⟨124, true, (47381/100000)⟩, ⟨25, true, (388553/1000000)⟩, ⟨167, true, (6183/50000)⟩, ⟨478, true, (97837/1000000)⟩, ⟨237, true, (104263/1000000)⟩, ⟨27, true, (202553/1000000)⟩, ⟨568, false, (87323/250000)⟩, ⟨269, true, (200729/1000000)⟩, ⟨126, true, (51137/250000)⟩, ⟨26, true, (10591/50000)⟩, ⟨156, false, (61113/125000)⟩, ⟨456, true, (200767/1000000)⟩, ⟨378, false, (25643/50000)⟩, ⟨469, true, (96159/500000)⟩, ⟨146, true, (88131/500000)⟩, ⟨368, true, (13329/100000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 43, 44, 50, 52, 54, 55, 56, 57, 58, 59, 60, 64, 68, 70, 71, 72, 73, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 27, [38, 72, 15], ⟨28, true, (81311/200000)⟩⟩, ⟨.polynomial 28, [11, 14, 10], ⟨34, true, (211087/500000)⟩⟩, ⟨.polynomial 29, [12, 74, 46], ⟨38, true, (392687/1000000)⟩⟩, ⟨.polynomial 73, [17, 77, 28], ⟨45, true, (348567/1000000)⟩⟩, ⟨.polynomial 31, [69, 11, 62], ⟨125, true, (361211/1000000)⟩⟩, ⟨.polynomial 32, [23, 20, 9], ⟨258, true, (20643/50000)⟩⟩, ⟨.polynomial 76, [71, 8, 61], ⟨259, true, (334609/1000000)⟩⟩, ⟨.polynomial 33, [44, 22, 12], ⟨128, true, (400803/1000000)⟩⟩]
def state109 : List Endpoint := [⟨128, true, (400803/1000000)⟩, ⟨259, true, (334609/1000000)⟩, ⟨258, true, (20643/50000)⟩, ⟨125, true, (361211/1000000)⟩, ⟨45, true, (348567/1000000)⟩, ⟨38, true, (392687/1000000)⟩, ⟨34, true, (211087/500000)⟩, ⟨28, true, (81311/200000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 34, [23, 44, 28], ⟨289, true, (208589/500000)⟩⟩, ⟨.polynomial 35, [18, 71, 49], ⟨345, true, (198409/500000)⟩⟩, ⟨.polynomial 115, [19, 27, 53], ⟨134, true, (88423/200000)⟩⟩, ⟨.polynomial 124, [20, 27, 53], ⟨349, true, (111507/250000)⟩⟩, ⟨.polynomial 77, [74, 56, 16], ⟨358, true, (15619/40000)⟩⟩, ⟨.polynomial 36, [21, 14, 68], ⟨359, true, (341801/1000000)⟩⟩, ⟨.polynomial 78, [31, 58, 19], ⟨138, true, (97653/250000)⟩⟩, ⟨.polynomial 109, [40, 75, 73], ⟨145, true, (293703/1000000)⟩⟩]
def state110 : List Endpoint := [⟨145, true, (293703/1000000)⟩, ⟨138, true, (97653/250000)⟩, ⟨359, true, (341801/1000000)⟩, ⟨358, true, (15619/40000)⟩, ⟨349, true, (111507/250000)⟩, ⟨134, true, (88423/200000)⟩, ⟨345, true, (198409/500000)⟩, ⟨289, true, (208589/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 80, [74, 40, 27], ⟨158, true, (160823/500000)⟩⟩, ⟨.polynomial 122, [56, 52], ⟨158, false, (742383/1000000)⟩⟩, ⟨.polynomial 86, [3, 59], ⟨137, true, (97393/500000)⟩⟩, ⟨.polynomial 39, [3], ⟨134, false, (706297/1000000)⟩⟩, ⟨.polynomial 39, [9], ⟨145, false, (111577/200000)⟩⟩, ⟨.polynomial 40, [11], ⟨135, false, (301591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 88, 35, 60, 19, 90, 86], ⟨368, true, (8337/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [75, 88, 97, 57, 33, 92, 85], ⟨367, true, (25723/250000)⟩⟩]
def state111 : List Endpoint := [⟨367, true, (25723/250000)⟩, ⟨368, true, (8337/62500)⟩, ⟨135, false, (301591/500000)⟩, ⟨145, false, (111577/200000)⟩, ⟨134, false, (706297/1000000)⟩, ⟨137, true, (97393/500000)⟩, ⟨158, false, (742383/1000000)⟩, ⟨158, true, (160823/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 39, 96, 62, 47, 53, 50], ⟨146, true, (176881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 40, 97, 63, 39, 53, 57], ⟨467, true, (77097/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [76, 3, 98, 36, 76], ⟨36, false, (34919/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [77, 4, 99, 37, 23, 17, 88], ⟨456, true, (201317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [78, 5, 100, 38, 34, 16, 47], ⟨469, true, (96733/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [79, 6, 101, 39, 32, 30, 83], ⟨679, true, (105581/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 55, 104, 44, 103, 51, 87], ⟨179, true, (97191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [78, 3, 93, 40, 64, 59, 96], ⟨267, true, (36309/250000)⟩⟩]
def state112 : List Endpoint := [⟨267, true, (36309/250000)⟩, ⟨179, true, (97191/1000000)⟩, ⟨679, true, (105581/1000000)⟩, ⟨469, true, (96733/500000)⟩, ⟨456, true, (201317/1000000)⟩, ⟨36, false, (34919/100000)⟩, ⟨467, true, (77097/500000)⟩, ⟨146, true, (176881/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨267, true, (36309/250000)⟩, ⟨179, true, (97191/1000000)⟩, ⟨679, true, (105581/1000000)⟩, ⟨469, true, (96733/500000)⟩, ⟨456, true, (201317/1000000)⟩, ⟨36, false, (34919/100000)⟩, ⟨467, true, (77097/500000)⟩, ⟨146, true, (176881/1000000)⟩, ⟨367, true, (25723/250000)⟩, ⟨368, true, (8337/62500)⟩, ⟨135, false, (301591/500000)⟩, ⟨145, false, (111577/200000)⟩, ⟨134, false, (706297/1000000)⟩, ⟨137, true, (97393/500000)⟩, ⟨158, false, (742383/1000000)⟩, ⟨158, true, (160823/500000)⟩, ⟨145, true, (293703/1000000)⟩, ⟨359, true, (341801/1000000)⟩, ⟨358, true, (15619/40000)⟩, ⟨345, true, (198409/500000)⟩, ⟨289, true, (208589/500000)⟩, ⟨128, true, (400803/1000000)⟩, ⟨259, true, (334609/1000000)⟩, ⟨258, true, (20643/50000)⟩, ⟨125, true, (361211/1000000)⟩, ⟨34, true, (211087/500000)⟩, ⟨28, true, (81311/200000)⟩, ⟨24, true, (228773/500000)⟩, ⟨379, true, (19061/125000)⟩, ⟨568, true, (32837/200000)⟩, ⟨168, true, (2363/25000)⟩, ⟨357, true, (96313/1000000)⟩, ⟨346, true, (103051/1000000)⟩, ⟨36, true, (166397/1000000)⟩, ⟨178, true, (14703/125000)⟩, ⟨78, true, (162733/1000000)⟩, ⟨46, true, (76363/500000)⟩, ⟨47, true, (18483/125000)⟩, ⟨268, true, (20347/200000)⟩, ⟨136, true, (81401/500000)⟩, ⟨18, true, (29101/250000)⟩, ⟨235, true, (34441/250000)⟩, ⟨25, true, (388553/1000000)⟩, ⟨167, true, (6183/50000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 49, 54, 59, 62, 63, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [46, 4, 59, 32, 10, 11], ⟨156, false, (487871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [11, 56, 14, 32, 11], ⟨137, false, (413869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [12, 57, 15, 33, 21, 18], ⟨457, true, (108079/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [13, 58, 16, 34, 21, 18], ⟨578, true, (111563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [49, 33, 13, 63, 80, 46, 30], ⟨26, true, (212157/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [50, 34, 14, 64, 72, 29, 26], ⟨126, true, (204891/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [51, 35, 15, 65, 70, 28, 26], ⟨269, true, (50343/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [18, 62, 64, 4, 34, 49, 82], ⟨27, true, (203039/1000000)⟩⟩]
def state113 : List Endpoint := [⟨27, true, (203039/1000000)⟩, ⟨269, true, (50343/250000)⟩, ⟨126, true, (204891/1000000)⟩, ⟨26, true, (212157/1000000)⟩, ⟨578, true, (111563/1000000)⟩, ⟨457, true, (108079/1000000)⟩, ⟨137, false, (413869/1000000)⟩, ⟨156, false, (487871/1000000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [7, 51, 61, 63, 49, 75, 74], ⟨237, true, (52173/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [53, 60, 61, 5, 81, 49, 79], ⟨17, true, (48037/500000)⟩⟩, ⟨.polynomial 41, [5, 46, 73], ⟨24, true, (457883/1000000)⟩⟩, ⟨.polynomial 42, [3, 82, 73], ⟨25, true, (389039/1000000)⟩⟩, ⟨.polynomial 43, [7, 81, 50], ⟨28, true, (101723/250000)⟩⟩, ⟨.polynomial 0, [46, 82, 22], ⟨38, true, (392789/1000000)⟩⟩, ⟨.polynomial 88, [51, 85, 11], ⟨45, true, (348943/1000000)⟩⟩, ⟨.polynomial 45, [86, 50, 11], ⟨58, true, (5739/15625)⟩⟩]
def state114 : List Endpoint := [⟨58, true, (5739/15625)⟩, ⟨45, true, (348943/1000000)⟩, ⟨38, true, (392789/1000000)⟩, ⟨28, true, (101723/250000)⟩, ⟨25, true, (389039/1000000)⟩, ⟨24, true, (457883/1000000)⟩, ⟨17, true, (48037/500000)⟩, ⟨237, true, (52173/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 47, [79, 10, 23], ⟨124, true, (118693/250000)⟩⟩, ⟨.polynomial 48, [80, 17, 23], ⟨247, true, (39243/100000)⟩⟩, ⟨.polynomial 49, [81, 11, 21], ⟨249, true, (243919/500000)⟩⟩, ⟨.polynomial 51, [13, 57, 49], ⟨128, true, (200573/500000)⟩⟩, ⟨.polynomial 53, [52, 79, 24], ⟨345, true, (49671/125000)⟩⟩, ⟨.polynomial 117, [53, 60, 28], ⟨134, true, (221367/500000)⟩⟩, ⟨.polynomial 55, [81, 31, 51], ⟨358, true, (390577/1000000)⟩⟩, ⟨.polynomial 56, [62, 32, 53], ⟨138, true, (195357/500000)⟩⟩]
def state115 : List Endpoint := [⟨138, true, (195357/500000)⟩, ⟨358, true, (390577/1000000)⟩, ⟨134, true, (221367/500000)⟩, ⟨345, true, (49671/125000)⟩, ⟨128, true, (200573/500000)⟩, ⟨249, true, (243919/500000)⟩, ⟨247, true, (39243/100000)⟩, ⟨124, true, (118693/250000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def kept116 : List Endpoint := [⟨138, true, (195357/500000)⟩, ⟨358, true, (390577/1000000)⟩, ⟨134, true, (221367/500000)⟩, ⟨345, true, (49671/125000)⟩, ⟨128, true, (200573/500000)⟩, ⟨249, true, (243919/500000)⟩, ⟨247, true, (39243/100000)⟩, ⟨124, true, (118693/250000)⟩, ⟨58, true, (5739/15625)⟩, ⟨45, true, (348943/1000000)⟩, ⟨38, true, (392789/1000000)⟩, ⟨28, true, (101723/250000)⟩, ⟨25, true, (389039/1000000)⟩, ⟨24, true, (457883/1000000)⟩, ⟨17, true, (48037/500000)⟩, ⟨237, true, (52173/500000)⟩, ⟨26, true, (212157/1000000)⟩, ⟨578, true, (111563/1000000)⟩, ⟨457, true, (108079/1000000)⟩, ⟨137, false, (413869/1000000)⟩, ⟨179, true, (97191/1000000)⟩, ⟨679, true, (105581/1000000)⟩, ⟨456, true, (201317/1000000)⟩, ⟨36, false, (34919/100000)⟩, ⟨467, true, (77097/500000)⟩, ⟨367, true, (25723/250000)⟩, ⟨368, true, (8337/62500)⟩, ⟨135, false, (301591/500000)⟩, ⟨134, false, (706297/1000000)⟩, ⟨158, false, (742383/1000000)⟩, ⟨359, true, (341801/1000000)⟩, ⟨258, true, (20643/50000)⟩, ⟨125, true, (361211/1000000)⟩, ⟨34, true, (211087/500000)⟩, ⟨379, true, (19061/125000)⟩, ⟨357, true, (96313/1000000)⟩, ⟨346, true, (103051/1000000)⟩, ⟨178, true, (14703/125000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked116 : references state115 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 34, 36, 38, 41, 47, 48, 49, 52, 55, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept116 := by decide +kernel

def steps116 : List Step := [⟨.polynomial 91, [18, 50, 48], ⟨145, true, (294079/1000000)⟩⟩, ⟨.polynomial 92, [49, 18, 38], ⟨158, true, (322187/1000000)⟩⟩, ⟨.polynomial 60, [48, 47, 23], ⟨569, true, (291581/1000000)⟩⟩, ⟨.polynomial 1, [70, 55, 68, 61, 26], ⟨235, true, (34451/250000)⟩⟩, ⟨.polynomial 110, [37, 55, 13, 58, 43], ⟨48, true, (124593/1000000)⟩⟩, ⟨.polynomial 119, [8, 53, 40, 4, 32], ⟨457, true, (1691/15625)⟩⟩, ⟨.polynomial 95, [41, 4, 7, 54, 33], ⟨578, true, (22333/200000)⟩⟩, ⟨.polynomial 61, [71, 57, 21, 9, 26], ⟨14, true, (15459/125000)⟩⟩]
def state116 : List Endpoint := [⟨14, true, (15459/125000)⟩, ⟨578, true, (22333/200000)⟩, ⟨457, true, (1691/15625)⟩, ⟨48, true, (124593/1000000)⟩, ⟨235, true, (34451/250000)⟩, ⟨569, true, (291581/1000000)⟩, ⟨158, true, (322187/1000000)⟩, ⟨145, true, (294079/1000000)⟩] ++ kept116
theorem checked116 : replayWithCorners facts clauses kept116 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 8, [4, 68, 60, 19, 66, 16, 49], ⟨256, true, (29471/200000)⟩⟩, ⟨.polynomial 13, [61, 14, 6, 68, 39, 65, 49], ⟨369, true, (1889/12500)⟩⟩, ⟨.polynomial 103, [61, 68, 11, 66, 64, 1, 49], ⟨268, true, (101943/1000000)⟩⟩, ⟨.polynomial 66, [3, 46, 61, 76, 25, 14, 38], ⟨47, true, (148477/1000000)⟩⟩, ⟨.polynomial 15, [61, 77, 72, 15, 7, 64, 50], ⟨46, true, (152911/1000000)⟩⟩, ⟨.polynomial 120, [26, 65, 22, 71, 25, 49, 53], ⟨36, true, (2607/15625)⟩⟩, ⟨.polynomial 67, [81, 63, 71, 1, 24, 70, 56], ⟨346, true, (51599/500000)⟩⟩, ⟨.polynomial 113, [82, 8, 72, 77, 25, 70, 57], ⟨357, true, (48267/500000)⟩⟩]
def state117 : List Endpoint := [⟨357, true, (48267/500000)⟩, ⟨346, true, (51599/500000)⟩, ⟨36, true, (2607/15625)⟩, ⟨46, true, (152911/1000000)⟩, ⟨47, true, (148477/1000000)⟩, ⟨268, true, (101943/1000000)⟩, ⟨369, true, (1889/12500)⟩, ⟨256, true, (29471/200000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 121, [23, 76, 8, 5, 82, 65, 59], ⟨168, true, (94797/1000000)⟩⟩, ⟨.polynomial 69, [20, 0, 16, 43, 70, 66, 45], ⟨568, true, (164757/1000000)⟩⟩, ⟨.polynomial 107, [83, 38, 81, 52, 82, 63, 45], ⟨79, true, (26559/250000)⟩⟩, ⟨.polynomial 70, [51, 63, 23, 64, 50, 39, 48], ⟨279, true, (9347/62500)⟩⟩, ⟨.polynomial 71, [73, 64, 20, 65, 21, 40, 49], ⟨379, true, (76623/500000)⟩⟩, ⟨.polynomial 27, [37, 81, 10], ⟨28, true, (4071/10000)⟩⟩, ⟨.polynomial 29, [8, 82, 48], ⟨38, true, (9831/25000)⟩⟩, ⟨.polynomial 73, [11, 85, 17], ⟨45, true, (349701/1000000)⟩⟩]
def state118 : List Endpoint := [⟨45, true, (349701/1000000)⟩, ⟨38, true, (9831/25000)⟩, ⟨28, true, (4071/10000)⟩, ⟨379, true, (76623/500000)⟩, ⟨279, true, (9347/62500)⟩, ⟨79, true, (26559/250000)⟩, ⟨568, true, (164757/1000000)⟩, ⟨168, true, (94797/1000000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def kept119 : List Endpoint := [⟨45, true, (349701/1000000)⟩, ⟨38, true, (9831/25000)⟩, ⟨28, true, (4071/10000)⟩, ⟨379, true, (76623/500000)⟩, ⟨279, true, (9347/62500)⟩, ⟨79, true, (26559/250000)⟩, ⟨568, true, (164757/1000000)⟩, ⟨357, true, (48267/500000)⟩, ⟨346, true, (51599/500000)⟩, ⟨36, true, (2607/15625)⟩, ⟨46, true, (152911/1000000)⟩, ⟨268, true, (101943/1000000)⟩, ⟨369, true, (1889/12500)⟩, ⟨569, true, (291581/1000000)⟩, ⟨247, true, (39243/100000)⟩, ⟨237, true, (52173/500000)⟩, ⟨26, true, (212157/1000000)⟩, ⟨456, true, (201317/1000000)⟩, ⟨467, true, (77097/500000)⟩, ⟨367, true, (25723/250000)⟩, ⟨368, true, (8337/62500)⟩, ⟨345, false, (31657/55000)⟩, ⟨38, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked119 : references state118 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 21, 30, 39, 40, 46, 48, 49, 50, 63, 65, 67, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 90] = some kept119 := by decide +kernel

def steps119 : List Step := [⟨.polynomial 35, [8, 30, 17], ⟨345, true, (79503/200000)⟩⟩, ⟨.polynomial 125, [9, 20, 19], ⟨347, true, (90071/250000)⟩⟩, ⟨.polynomial 77, [32, 22, 8], ⟨358, true, (391149/1000000)⟩⟩, ⟨.polynomial 36, [10, 6, 27], ⟨359, true, (17139/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [27, 37, 14, 20, 5, 38, 35], ⟨368, true, (133467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [27, 0, 41, 14, 5, 4, 34], ⟨456, true, (100863/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [27, 0, 36, 14, 21, 20, 38], ⟨267, true, (145357/1000000)⟩⟩]
def state119 : List Endpoint := [⟨267, true, (145357/1000000)⟩, ⟨456, true, (100863/500000)⟩, ⟨368, true, (133467/1000000)⟩, ⟨359, true, (17139/50000)⟩, ⟨358, true, (391149/1000000)⟩, ⟨347, true, (90071/250000)⟩, ⟨345, true, (79503/200000)⟩] ++ kept119
theorem checked119 : replayWithCorners facts clauses kept119 steps119 = some state119 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-4071/10000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-9831/25000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-391149/1000000),[])]
def factor6 : Polynomial := [((120497/200000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-17139/50000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-291581/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-90071/250000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-145357/1000000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-1889/12500),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-26559/250000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-9347/62500),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-101943/1000000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor27 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
def factor29 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-51599/500000),[])]
def factor30 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2]),(-1,[4])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state119, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (4071/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((4071/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (9831/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((9831/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨358, true, (391149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((391149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (79503/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((79503/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (17139/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((17139/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (291581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((291581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (90071/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((90071/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (145357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((145357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (1889/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((1889/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (26559/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((26559/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (9347/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((9347/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (101943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((101943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨346, true, (51599/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((51599/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((3188/15625),(267281/500000)), ((142051/1000000),(267281/500000)), ((461159/1000000),(404573/500000)), ((54199/125000),(799247/1000000)), ((93471/200000),(799247/1000000)), ((431911/1000000),(34349/40000)), ((2737/5000),(82193/100000)), ((217103/1000000),(477411/1000000)), ((228149/1000000),(675037/1000000)), ((523319/1000000),(220/251)), ((845759/1000000),1), ((52011/250000),(571301/1000000)), ((142051/1000000),(55937/125000)), ((161701/250000),1)]

def box0 : Box := [((17861/100000),(31657/55000)), ((133259/1000000),(31657/55000)), ((23343/55000),(858973/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((26611/100000),(220/251)), ((31/251),(309651/500000)), ((7419/50000),(77039/100000)), ((258709/500000),(220/251)), ((815567/1000000),1), ((72977/500000),(31657/55000)), ((133259/1000000),(516207/1000000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(17861/100000)⟩, ⟨0,10,true,(176821/250000)⟩, ⟨1,1,true,(133259/1000000)⟩, ⟨2,11,true,(72977/500000)⟩, ⟨3,12,true,(133259/1000000)⟩, ⟨4,2,false,(872697/1000000)⟩, ⟨5,2,false,(858973/1000000)⟩, ⟨5,10,true,(815567/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((17861/100000),(31657/55000)), ((133259/1000000),(31657/55000)), ((23343/55000),(858973/1000000)), ((23343/55000),(220/251)), ((23343/55000),(421987/500000)), ((23343/55000),(434573/500000)), ((26611/100000),(872697/1000000)), ((128149/1000000),(75609/125000)), ((7419/50000),(382101/500000)), ((258709/500000),(220/251)), ((815567/1000000),1), ((72977/500000),(31657/55000)), ((133259/1000000),(25351/50000)), ((156373/250000),1)]
def cutGroup1 : List Cut := [⟨6,4,false,(421987/500000)⟩, ⟨7,12,false,(25351/50000)⟩, ⟨8,5,false,(434573/500000)⟩, ⟨8,13,true,(156373/250000)⟩, ⟨9,7,true,(128149/1000000)⟩, ⟨10,6,false,(872697/1000000)⟩, ⟨11,7,false,(75609/125000)⟩, ⟨12,8,false,(382101/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((17861/100000),(31657/55000)), ((133259/1000000),(31657/55000)), ((23343/55000),(858973/1000000)), ((23343/55000),(220/251)), ((23343/55000),(421987/500000)), ((23343/55000),(434573/500000)), ((258709/500000),(872697/1000000)), ((80657/500000),(489359/1000000)), ((38971/200000),(753203/1000000)), ((258709/500000),(220/251)), ((815567/1000000),1), ((72977/500000),(31657/55000)), ((133259/1000000),(25351/50000)), ((156373/250000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(75327/250000)⟩, ⟨14,8,false,(753203/1000000)⟩, ⟨15,6,true,(384459/1000000)⟩, ⟨16,7,false,(489359/1000000)⟩, ⟨17,6,true,(258709/500000)⟩, ⟨18,8,true,(7233/40000)⟩, ⟨19,8,true,(38971/200000)⟩, ⟨20,7,true,(80657/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((17861/100000),(559229/1000000)), ((134677/1000000),(559229/1000000)), ((23343/55000),(858973/1000000)), ((429897/1000000),(421987/500000)), ((23343/55000),(421987/500000)), ((23343/55000),(434573/500000)), ((258709/500000),(872697/1000000)), ((80657/500000),(489359/1000000)), ((38971/200000),(358913/500000)), ((258709/500000),(220/251)), ((815567/1000000),1), ((72977/500000),(31657/55000)), ((134677/1000000),(25351/50000)), ((156373/250000),1)]
def cutGroup3 : List Cut := [⟨21,8,false,(358913/500000)⟩, ⟨22,3,false,(434573/500000)⟩, ⟨23,12,true,(134677/1000000)⟩, ⟨24,1,true,(134677/1000000)⟩, ⟨25,3,false,(421987/500000)⟩, ⟨26,1,false,(559229/1000000)⟩, ⟨26,3,true,(429897/1000000)⟩, ⟨27,0,false,(559229/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((96669/500000),(559229/1000000)), ((137613/1000000),(559229/1000000)), ((23343/55000),(820361/1000000)), ((429897/1000000),(421987/500000)), ((45289/100000),(421987/500000)), ((23343/55000),(434573/500000)), ((258709/500000),(872697/1000000)), ((80657/500000),(489359/1000000)), ((38971/200000),(358913/500000)), ((258709/500000),(220/251)), ((410177/500000),1), ((168131/1000000),(31657/55000)), ((137613/1000000),(495191/1000000)), ((156373/250000),1)]
def cutGroup4 : List Cut := [⟨27,4,true,(45289/100000)⟩, ⟨28,12,false,(495191/1000000)⟩, ⟨0,0,true,(96669/500000)⟩, ⟨1,1,true,(137613/1000000)⟩, ⟨2,11,true,(168131/1000000)⟩, ⟨3,12,true,(137613/1000000)⟩, ⟨5,2,false,(820361/1000000)⟩, ⟨5,10,true,(410177/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((96669/500000),(559229/1000000)), ((137613/1000000),(559229/1000000)), ((23343/55000),(820361/1000000)), ((429897/1000000),(421987/500000)), ((45289/100000),(838627/1000000)), ((23343/55000),(108417/125000)), ((522011/1000000),(20989/25000)), ((80657/500000),(479959/1000000)), ((38971/200000),(358913/500000)), ((103697/200000),(220/251)), ((410177/500000),1), ((168131/1000000),(31657/55000)), ((137613/1000000),(495191/1000000)), ((314881/500000),1)]
def cutGroup5 : List Cut := [⟨6,4,false,(838627/1000000)⟩, ⟨8,5,false,(108417/125000)⟩, ⟨8,13,true,(314881/500000)⟩, ⟨10,6,false,(172479/200000)⟩, ⟨29,6,false,(20989/25000)⟩, ⟨30,9,true,(103697/200000)⟩, ⟨16,7,false,(479959/1000000)⟩, ⟨17,6,true,(522011/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((96669/500000),(559229/1000000)), ((137613/1000000),(559229/1000000)), ((45289/100000),(820361/1000000)), ((429897/1000000),(421987/500000)), ((45289/100000),(820361/1000000)), ((429897/1000000),(431893/500000)), ((522011/1000000),(20989/25000)), ((91341/500000),(479959/1000000)), ((209903/1000000),(8889/12500)), ((103697/200000),(220/251)), ((410177/500000),1), ((168131/1000000),(31657/55000)), ((138713/1000000),(495191/1000000)), ((314881/500000),1)]
def cutGroup6 : List Cut := [⟨19,8,true,(209903/1000000)⟩, ⟨20,7,true,(91341/500000)⟩, ⟨21,8,false,(8889/12500)⟩, ⟨22,5,true,(429897/1000000)⟩, ⟨31,2,true,(45289/100000)⟩, ⟨31,4,false,(820361/1000000)⟩, ⟨32,5,false,(431893/500000)⟩, ⟨23,12,true,(138713/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3188/15625),(273271/500000)), ((138713/1000000),(273271/500000)), ((45289/100000),(820361/1000000)), ((431911/1000000),(820361/1000000)), ((461159/1000000),(820361/1000000)), ((429897/1000000),(431893/500000)), ((522011/1000000),(20989/25000)), ((91341/500000),(479959/1000000)), ((209903/1000000),(8889/12500)), ((103697/200000),(220/251)), ((410177/500000),1), ((168131/1000000),(31657/55000)), ((138713/1000000),(464757/1000000)), ((314881/500000),1)]
def cutGroup7 : List Cut := [⟨24,1,true,(138713/1000000)⟩, ⟨25,3,false,(820361/1000000)⟩, ⟨26,1,false,(273271/500000)⟩, ⟨26,3,true,(431911/1000000)⟩, ⟨27,0,false,(273271/500000)⟩, ⟨27,4,true,(461159/1000000)⟩, ⟨28,12,false,(464757/1000000)⟩, ⟨0,0,true,(3188/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((3188/15625),(273271/500000)), ((140961/1000000),(273271/500000)), ((45289/100000),(404573/500000)), ((431911/1000000),(820361/1000000)), ((461159/1000000),(799247/1000000)), ((429897/1000000),(34349/40000)), ((522011/1000000),(20989/25000)), ((91341/500000),(479959/1000000)), ((209903/1000000),(8889/12500)), ((103697/200000),(220/251)), ((845759/1000000),1), ((52011/250000),(31657/55000)), ((140961/1000000),(115033/250000)), ((314881/500000),1)]
def cutGroup8 : List Cut := [⟨1,1,true,(140961/1000000)⟩, ⟨2,11,true,(52011/250000)⟩, ⟨3,12,true,(140961/1000000)⟩, ⟨5,2,false,(404573/500000)⟩, ⟨5,10,true,(845759/1000000)⟩, ⟨6,4,false,(799247/1000000)⟩, ⟨7,12,false,(115033/250000)⟩, ⟨8,5,false,(34349/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((3188/15625),(273271/500000)), ((140961/1000000),(273271/500000)), ((45289/100000),(404573/500000)), ((431911/1000000),(820361/1000000)), ((461159/1000000),(799247/1000000)), ((429897/1000000),(34349/40000)), ((2737/5000),(82193/100000)), ((91341/500000),(477411/1000000)), ((228149/1000000),(87353/125000)), ((523319/1000000),(220/251)), ((845759/1000000),1), ((52011/250000),(31657/55000)), ((140961/1000000),(91983/200000)), ((161701/250000),1)]
def cutGroup9 : List Cut := [⟨8,13,true,(161701/250000)⟩, ⟨11,12,false,(91983/200000)⟩, ⟨29,6,false,(82193/100000)⟩, ⟨14,8,false,(87353/125000)⟩, ⟨30,9,true,(523319/1000000)⟩, ⟨16,7,false,(477411/1000000)⟩, ⟨17,6,true,(2737/5000)⟩, ⟨19,8,true,(228149/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((3188/15625),(273271/500000)), ((142051/1000000),(267281/500000)), ((461159/1000000),(404573/500000)), ((431911/1000000),(799247/1000000)), ((461159/1000000),(799247/1000000)), ((431911/1000000),(34349/40000)), ((2737/5000),(82193/100000)), ((217103/1000000),(477411/1000000)), ((228149/1000000),(675037/1000000)), ((523319/1000000),(220/251)), ((845759/1000000),1), ((52011/250000),(31657/55000)), ((142051/1000000),(91983/200000)), ((161701/250000),1)]
def cutGroup10 : List Cut := [⟨20,7,true,(217103/1000000)⟩, ⟨21,8,false,(675037/1000000)⟩, ⟨22,5,true,(431911/1000000)⟩, ⟨31,2,true,(461159/1000000)⟩, ⟨23,12,true,(142051/1000000)⟩, ⟨24,1,true,(142051/1000000)⟩, ⟨25,3,false,(799247/1000000)⟩, ⟨26,1,false,(267281/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨26,3,true,(54199/125000)⟩, ⟨27,0,false,(267281/500000)⟩, ⟨27,4,true,(93471/200000)⟩, ⟨28,12,false,(55937/125000)⟩, ⟨33,11,false,(571301/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state119, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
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
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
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
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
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
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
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
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hkept116 := retain_endpoints hstate115 retainChecked116
  have hstate116 := replayWithCorners_sound hs hx hr hkept116 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hkept119 := retain_endpoints hstate118 retainChecked119
  have hstate119 := replayWithCorners_sound hs hx hr hkept119 checked119
  exact coordinate_bounds p hbox hs hstate119


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-17874279393/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5643127863/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-69559627501/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((36043184343/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-22993551189/1000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-15199985913/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-16621947853/1000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-544119191/20000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-31884166033/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-372193609/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,5,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨149, false, (567850212269/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨145, false, (113460675249/200000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨135, false, (804870513011/1000000000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨129, false, (248478618437/500000000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨125, false, (6094829013/8000000000)⟩, ⟨124, false, (425138045311/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨15, false, (523261416171/1000000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (432686208279/1000000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (15199985913/125000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (35319171993/125000000000)⟩, ⟨249, true, (310798845081/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (432149787731/1000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (6384823757/50000000000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨34, true, (7747391501/25000000000)⟩, ⟨26, true, (113543865421/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (147843867991/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((147843867991/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (93336454611/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((93336454611/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (747014028149/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((747014028149/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (567850212269/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((567850212269/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (110786557139/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((110786557139/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (113460675249/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((113460675249/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (165173071801/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((165173071801/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (33596997461/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((33596997461/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (804870513011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((804870513011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (198471777919/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((198471777919/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (16754826999/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((16754826999/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (248478618437/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((248478618437/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (164299/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((164299/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6094829013/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6094829013/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (425138045311/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((425138045311/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,5,8) false (39704648587/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((39704648587/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (523261416171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((523261416171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (19083969311/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((19083969311/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (3443409931/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((3443409931/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (282144607447/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((282144607447/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (6305674119/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((6305674119/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (4037482421/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((4037482421/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (277100636659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((277100636659/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (67605254297/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((67605254297/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (67605254297/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((67605254297/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (115958780139/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-115958780139/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (432686208279/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-432686208279/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (15199985913/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-15199985913/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (35319171993/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-35319171993/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (310798845081/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-310798845081/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (432149787731/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-432149787731/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (364284841909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-364284841909/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (6384823757/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-6384823757/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (7225362223/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-7225362223/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (7747391501/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-7747391501/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (113543865421/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-113543865421/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (-1,[35, 236]), (1,[36, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,3,6,9⟩
def clause : Clause := [[(-1,[235, 569]), (1,[256, 359]), (-1,[259, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,4,5,8,9⟩
def clause : Clause := [[(-1,[456, 689]), (-1,[468, 569]), (1,[469, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,5,6⟩
def clause : Clause := [[(1,[48, 568]), (-1,[58, 468]), (-1,[68, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 3 5 6
def clause : Clause := [[(-1,[235, 68]), (-1,[356, 28]), (1,[256, 38]), (-1,[236, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (1,[146, 38]), (-1,[136, 48]), (-1,[346, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (-1,[56, 234]), (1,[36, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (1,[136, 245]), (-1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (-1,[569, 234]), (1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(1,[46, 358]), (-1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(-1,[35, 368]), (1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (-1,[356, 138]), (1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(1,[137, 189]), (-1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(-1,[356, 689]), (-1,[368, 569]), (1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,4,5,6,9⟩
def clause : Clause := [[(-1,[458, 689]), (-1,[468, 589]), (1,[489, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 5 2 4 6 8
def clause : Clause := [[(-1,[246, 358]), (-1,[468, 235]), (1,[268, 345]), (-1,[248, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 5 4 1 6 8
def clause : Clause := [[(1,[146, 358]), (-1,[168, 345]), (-1,[468, 135]), (-1,[148, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (-1,[38, 257]), (1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(-1,[356, 389]), (1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,0,3,1,6⟩
def clause : Clause := [[(1,[38, 168]), (-1,[18, 368]), (-1,[68, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,0,3,6,9⟩
def clause : Clause := [[(1,[38, 689]), (-1,[68, 389]), (-1,[89, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(1,[156]), (1,[568]), (-1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C120

namespace C121
def rel : Relation := Relation.supportPent (1,6,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C121

namespace C122
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C122

namespace C123
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨4,0,5,6,8⟩
def clause : Clause := [[(-1,[45, 468]), (-1,[46, 458]), (1,[48, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,0,1,6,9⟩
def clause : Clause := [[(-1,[15, 569]), (-1,[56, 159]), (1,[59, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,4,5,1,6⟩
def clause : Clause := [[(-1,[458, 168]), (1,[148, 568]), (-1,[468, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.supportPent (5,1,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C135

namespace C136
def rel : Relation := Relation.supportPent (7,1,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 6 8 0 2 4 7
def clause : Clause := [[(1,[24, 678]), (-1,[247, 68]), (-1,[47, 268]), (-1,[27, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(-1,[15, 679]), (1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (-1,[25, 236]), (1,[26, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,0,5,6,9⟩
def clause : Clause := [[(1,[15, 169]), (-1,[16, 159]), (-1,[19, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [[(1,[156, 79]), (-1,[169, 57]), (-1,[569, 17]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 3 5 0 1 8 9
def clause : Clause := [[(-1,[18, 359]), (-1,[189, 35]), (1,[89, 135]), (-1,[19, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.supportPent (7,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C155

namespace C156
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨3,1,7,8,9⟩
def clause : Clause := [[(1,[137, 389]), (-1,[138, 379]), (-1,[139, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(1,[28, 168]), (-1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (-1,[567, 179]), (1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨8,3,1,7,9⟩
def clause : Clause := [[(-1,[138, 789]), (-1,[378, 189]), (1,[389, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 0 5 2 1 7 8
def clause : Clause := [[(1,[127, 58]), (-1,[178, 25]), (-1,[278, 15]), (-1,[128, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (-1,[57, 126]), (1,[27, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 1 6 0 3 5 7
def clause : Clause := [[(-1,[35, 167]), (-1,[357, 16]), (-1,[57, 136]), (1,[37, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(1,[568]), (-1,[589]), (1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (1,[456, 38]), (-1,[356, 48]), (-1,[346, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.2
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C122.terms (by simpa [C122.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,1,0,6,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,1,0,6,8) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C137.terms (by simpa [C137.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [90, 85, 67], ⟨24, true, (299543/1000000)⟩⟩, ⟨.polynomial 1, [91, 77, 58], ⟨28, true, (299543/1000000)⟩⟩, ⟨.polynomial 1, [26, 78, 59], ⟨26, false, (184101/500000)⟩⟩, ⟨.polynomial 2, [24, 79, 50], ⟨36, false, (37829/100000)⟩⟩, ⟨.polynomial 3, [63, 61, 35], ⟨128, true, (307599/1000000)⟩⟩, ⟨.polynomial 4, [13, 56, 52], ⟨568, false, (5493/15625)⟩⟩, ⟨.polynomial 5, [99, 57, 94, 78, 2], ⟨235, true, (68273/500000)⟩⟩, ⟨.polynomial 6, [96, 58, 95, 61, 18], ⟨36, true, (33491/250000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (33491/250000)⟩, ⟨235, true, (68273/500000)⟩, ⟨568, false, (5493/15625)⟩, ⟨128, true, (307599/1000000)⟩, ⟨36, false, (37829/100000)⟩, ⟨26, false, (184101/500000)⟩, ⟨28, true, (299543/1000000)⟩, ⟨24, true, (299543/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [63, 59, 62, 60, 19], ⟨136, true, (38877/250000)⟩⟩, ⟨.polynomial 8, [64, 51, 62, 53, 20], ⟨148, true, (123447/1000000)⟩⟩, ⟨.polynomial 9, [3, 44, 70, 61, 17], ⟨256, true, (96933/1000000)⟩⟩, ⟨.polynomial 10, [102, 51, 88, 79, 23], ⟨14, true, (3931/40000)⟩⟩, ⟨.polynomial 11, [99, 48, 89, 64, 30], ⟨139, true, (98967/1000000)⟩⟩, ⟨.polynomial 12, [98, 2, 96, 80, 10], ⟨456, true, (11869/125000)⟩⟩, ⟨.polynomial 13, [0, 42, 53, 48, 8], ⟨469, true, (3957/40000)⟩⟩, ⟨.polynomial 14, [96, 54, 91, 57, 9], ⟨48, true, (12097/100000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (12097/100000)⟩, ⟨469, true, (3957/40000)⟩, ⟨456, true, (11869/125000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨14, true, (3931/40000)⟩, ⟨256, true, (96933/1000000)⟩, ⟨148, true, (123447/1000000)⟩, ⟨136, true, (38877/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [84, 98, 57, 108, 82, 100, 36], ⟨127, true, (13371/100000)⟩⟩, ⟨.polynomial 16, [73, 93, 59, 9, 70, 100, 25], ⟨46, true, (59857/500000)⟩⟩, ⟨.polynomial 17, [11, 94, 69, 16, 90, 99, 39], ⟨256, true, (32977/250000)⟩⟩, ⟨.polynomial 18, [88, 95, 0, 3, 86, 100, 43], ⟨456, true, (136741/1000000)⟩⟩, ⟨.polynomial 19, [75, 96, 11, 4, 74, 98, 41], ⟨146, true, (4799/40000)⟩⟩, ⟨.polynomial 20, [109, 88, 72, 20, 104, 95, 37], ⟨36, true, (8769/62500)⟩⟩, ⟨.polynomial 21, [105, 87, 98, 91, 103, 89, 48], ⟨568, true, (15859/125000)⟩⟩, ⟨.polynomial 22, [75, 90, 61, 97, 74, 91, 39], ⟨136, true, (158367/1000000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (158367/1000000)⟩, ⟨568, true, (15859/125000)⟩, ⟨36, true, (8769/62500)⟩, ⟨146, true, (4799/40000)⟩, ⟨456, true, (136741/1000000)⟩, ⟨256, true, (32977/250000)⟩, ⟨46, true, (59857/500000)⟩, ⟨127, true, (13371/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [75, 88, 58, 98, 73, 91, 40], ⟨369, true, (58549/500000)⟩⟩, ⟨.polynomial 24, [24, 76, 92, 113, 7, 18, 36], ⟨26, true, (162657/1000000)⟩⟩, ⟨.polynomial 25, [14, 76, 67, 114, 105, 82, 35], ⟨47, true, (1516/15625)⟩⟩, ⟨.polynomial 26, [66, 115, 103, 83, 11, 78, 35], ⟨46, true, (149199/1000000)⟩⟩, ⟨.polynomial 27, [96, 79, 7, 21, 95, 80, 39], ⟨126, true, (18597/100000)⟩⟩, ⟨.polynomial 28, [96, 78, 14, 22, 93, 80, 40], ⟨269, true, (63749/500000)⟩⟩, ⟨.polynomial 29, [122, 71, 92, 18, 112, 98, 35], ⟨27, true, (132691/1000000)⟩⟩, ⟨.polynomial 30, [119, 72, 81, 19, 113, 86, 36], ⟨37, true, (5089/31250)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (5089/31250)⟩, ⟨27, true, (132691/1000000)⟩, ⟨269, true, (63749/500000)⟩, ⟨126, true, (18597/100000)⟩, ⟨46, true, (149199/1000000)⟩, ⟨47, true, (1516/15625)⟩, ⟨26, true, (162657/1000000)⟩, ⟨369, true, (58549/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [78, 68, 59, 84, 77, 69, 34], ⟨379, true, (63607/500000)⟩⟩, ⟨.polynomial 32, [121, 62, 113, 81, 119, 68, 40], ⟨67, true, (24039/250000)⟩⟩, ⟨.polynomial 33, [86, 61, 70, 80, 21, 67, 41], ⟨178, true, (118493/1000000)⟩⟩, ⟨.polynomial 34, [98, 62, 30, 67, 96, 65, 37], ⟨279, true, (21641/200000)⟩⟩, ⟨.polynomial 35, [5, 118, 98], ⟨25, true, (318691/1000000)⟩⟩, ⟨.polynomial 36, [11, 113, 94], ⟨28, true, (348657/1000000)⟩⟩, ⟨.polynomial 37, [16, 114, 85], ⟨38, true, (10197/31250)⟩⟩, ⟨.polynomial 38, [12, 121, 82], ⟨45, true, (17689/62500)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (17689/62500)⟩, ⟨38, true, (10197/31250)⟩, ⟨28, true, (348657/1000000)⟩, ⟨25, true, (318691/1000000)⟩, ⟨279, true, (21641/200000)⟩, ⟨178, true, (118493/1000000)⟩, ⟨67, true, (24039/250000)⟩, ⟨379, true, (63607/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (17689/62500)⟩, ⟨38, true, (10197/31250)⟩, ⟨28, true, (348657/1000000)⟩, ⟨25, true, (318691/1000000)⟩, ⟨279, true, (21641/200000)⟩, ⟨178, true, (118493/1000000)⟩, ⟨67, true, (24039/250000)⟩, ⟨379, true, (63607/500000)⟩, ⟨37, true, (5089/31250)⟩, ⟨27, true, (132691/1000000)⟩, ⟨269, true, (63749/500000)⟩, ⟨126, true, (18597/100000)⟩, ⟨46, true, (149199/1000000)⟩, ⟨47, true, (1516/15625)⟩, ⟨26, true, (162657/1000000)⟩, ⟨369, true, (58549/500000)⟩, ⟨136, true, (158367/1000000)⟩, ⟨568, true, (15859/125000)⟩, ⟨36, true, (8769/62500)⟩, ⟨456, true, (136741/1000000)⟩, ⟨256, true, (32977/250000)⟩, ⟨127, true, (13371/100000)⟩, ⟨48, true, (12097/100000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨14, true, (3931/40000)⟩, ⟨148, true, (123447/1000000)⟩, ⟨235, true, (68273/500000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨149, false, (567850212269/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨145, false, (113460675249/200000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨129, false, (248478618437/500000000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨125, false, (6094829013/8000000000)⟩, ⟨124, false, (425138045311/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (432686208279/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (432149787731/1000000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 27, 28, 30, 33, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 90, 91, 92, 93, 94, 95, 97, 98, 102, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 121, 122, 124, 127, 128, 131, 133] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [89, 6, 57], ⟨56, true, (70539/250000)⟩⟩, ⟨.polynomial 40, [77, 22, 60], ⟨125, true, (31971/100000)⟩⟩, ⟨.polynomial 41, [22, 76, 19], ⟨258, true, (17589/50000)⟩⟩, ⟨.polynomial 42, [79, 7, 58], ⟨259, true, (58841/200000)⟩⟩, ⟨.polynomial 43, [15, 78, 58], ⟨128, true, (37197/100000)⟩⟩, ⟨.polynomial 44, [79, 15, 58], ⟨289, true, (156749/500000)⟩⟩, ⟨.polynomial 45, [78, 75, 25], ⟨345, true, (322741/1000000)⟩⟩, ⟨.polynomial 46, [76, 74, 24], ⟨358, true, (39109/125000)⟩⟩]
def state5 : List Endpoint := [⟨358, true, (39109/125000)⟩, ⟨345, true, (322741/1000000)⟩, ⟨289, true, (156749/500000)⟩, ⟨128, true, (37197/100000)⟩, ⟨259, true, (58841/200000)⟩, ⟨258, true, (17589/50000)⟩, ⟨125, true, (31971/100000)⟩, ⟨56, true, (70539/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [76, 15, 63], ⟨359, true, (156607/500000)⟩⟩, ⟨.polynomial 48, [25, 76, 63], ⟨138, true, (344367/1000000)⟩⟩, ⟨.polynomial 49, [77, 25, 63], ⟨389, true, (151549/500000)⟩⟩, ⟨.polynomial 50, [14, 50], ⟨29, true, (113957/1000000)⟩⟩, ⟨.polynomial 51, [104, 46], ⟨39, true, (40943/250000)⟩⟩, ⟨.polynomial 52, [13, 44], ⟨49, true, (80211/500000)⟩⟩, ⟨.polynomial 53, [70, 45], ⟨469, true, (158141/1000000)⟩⟩, ⟨.polynomial 54, [81], ⟨134, false, (721/1000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨469, true, (158141/1000000)⟩, ⟨49, true, (80211/500000)⟩, ⟨39, true, (40943/250000)⟩, ⟨29, true, (113957/1000000)⟩, ⟨389, true, (151549/500000)⟩, ⟨138, true, (344367/1000000)⟩, ⟨359, true, (156607/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [9], ⟨135, false, (677259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [68, 96, 29, 31, 67, 62], ⟨56, false, (295579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [69, 97, 30, 32, 19, 100, 89], ⟨368, true, (62547/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [69, 95, 108, 28, 113, 66], ⟨37, false, (35767/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [70, 96, 109, 29, 71, 62], ⟨247, false, (593163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [71, 97, 110, 30, 112, 105, 4], ⟨137, false, (465341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [72, 98, 111, 31, 44, 99, 86], ⟨478, true, (96847/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 99, 112, 32, 111, 20], ⟨578, true, (12313/125000)⟩⟩]
def state7 : List Endpoint := [⟨578, true, (12313/125000)⟩, ⟨478, true, (96847/1000000)⟩, ⟨137, false, (465341/1000000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨368, true, (62547/500000)⟩, ⟨56, false, (295579/500000)⟩, ⟨135, false, (677259/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [73, 98, 110, 38, 48, 104, 49], ⟨146, true, (16169/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [74, 99, 111, 39, 38, 103, 2], ⟨467, true, (127443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 94, 115, 34, 113, 49, 84], ⟨179, true, (93687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [73, 8, 113, 45, 73], ⟨36, false, (86549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [74, 9, 114, 46, 28, 21, 92], ⟨456, true, (43247/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, true⟩, [75, 10, 115, 47, 117, 21], ⟨568, true, (827/6250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [76, 11, 116, 48, 115, 37, 82], ⟨679, true, (49319/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [13, 88, 37, 120, 125, 57, 114], ⟨237, true, (100083/1000000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (100083/1000000)⟩, ⟨679, true, (49319/500000)⟩, ⟨568, true, (827/6250)⟩, ⟨456, true, (43247/250000)⟩, ⟨36, false, (86549/250000)⟩, ⟨179, true, (93687/1000000)⟩, ⟨467, true, (127443/1000000)⟩, ⟨146, true, (16169/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 3, 52, 111, 125, 56, 122], ⟨16, true, (11751/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [73, 92, 54, 109, 116, 102, 49], ⟨367, true, (100979/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [71, 5, 103, 106, 2, 112, 110], ⟨267, true, (31887/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [72, 6, 104, 107, 58, 97, 93], ⟨169, true, (3797/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [71, 6, 17, 105, 130, 39, 38], ⟨26, true, (189751/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [72, 7, 18, 106, 129, 38], ⟨36, true, (164063/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [73, 8, 19, 107, 122, 36, 33], ⟨126, true, (194021/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [74, 9, 20, 108, 120, 35, 33], ⟨269, true, (17797/100000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (17797/100000)⟩, ⟨126, true, (194021/1000000)⟩, ⟨36, true, (164063/1000000)⟩, ⟨26, true, (189751/1000000)⟩, ⟨169, true, (3797/40000)⟩, ⟨267, true, (31887/250000)⟩, ⟨367, true, (100979/1000000)⟩, ⟨16, true, (11751/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨269, true, (17797/100000)⟩, ⟨126, true, (194021/1000000)⟩, ⟨36, true, (164063/1000000)⟩, ⟨26, true, (189751/1000000)⟩, ⟨169, true, (3797/40000)⟩, ⟨267, true, (31887/250000)⟩, ⟨367, true, (100979/1000000)⟩, ⟨16, true, (11751/125000)⟩, ⟨679, true, (49319/500000)⟩, ⟨568, true, (827/6250)⟩, ⟨456, true, (43247/250000)⟩, ⟨36, false, (86549/250000)⟩, ⟨179, true, (93687/1000000)⟩, ⟨467, true, (127443/1000000)⟩, ⟨146, true, (16169/100000)⟩, ⟨578, true, (12313/125000)⟩, ⟨137, false, (465341/1000000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨368, true, (62547/500000)⟩, ⟨56, false, (295579/500000)⟩, ⟨135, false, (677259/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨469, true, (158141/1000000)⟩, ⟨49, true, (80211/500000)⟩, ⟨39, true, (40943/250000)⟩, ⟨29, true, (113957/1000000)⟩, ⟨389, true, (151549/500000)⟩, ⟨138, true, (344367/1000000)⟩, ⟨359, true, (156607/500000)⟩, ⟨128, true, (37197/100000)⟩, ⟨125, true, (31971/100000)⟩, ⟨56, true, (70539/250000)⟩, ⟨45, true, (17689/62500)⟩, ⟨38, true, (10197/31250)⟩, ⟨28, true, (348657/1000000)⟩, ⟨25, true, (318691/1000000)⟩, ⟨178, true, (118493/1000000)⟩, ⟨46, true, (149199/1000000)⟩, ⟨256, true, (32977/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨148, true, (123447/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨149, false, (567850212269/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨145, false, (113460675249/200000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨129, false, (248478618437/500000000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨124, false, (425138045311/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (432686208279/1000000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 38, 39, 40, 41, 42, 43, 45, 52, 60, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [50, 9, 19, 80, 81, 28], ⟨136, true, (167517/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [51, 10, 20, 81, 30, 28], ⟨369, true, (62663/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [52, 11, 21, 82, 52], ⟨568, false, (159729/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [53, 12, 22, 83, 52, 45], ⟨569, false, (9899/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 76, 79, 81, 42, 36, 11], ⟨67, true, (133899/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [52, 77, 80, 82, 57, 27], ⟨347, false, (286251/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [53, 78, 81, 83, 80, 15, 74], ⟨678, true, (19889/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [3, 15, 76, 77, 105, 14, 102], ⟨17, true, (93189/1000000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (93189/1000000)⟩, ⟨678, true, (19889/200000)⟩, ⟨347, false, (286251/500000)⟩, ⟨67, true, (133899/1000000)⟩, ⟨569, false, (9899/20000)⟩, ⟨568, false, (159729/500000)⟩, ⟨369, true, (62663/500000)⟩, ⟨136, true, (167517/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [50, 74, 77, 23, 44, 43, 34], ⟨27, true, (91531/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [51, 75, 78, 24, 109, 43, 34], ⟨37, true, (236297/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [52, 76, 79, 25, 41, 40, 96], ⟨127, true, (172523/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [53, 77, 80, 26, 84, 79, 15], ⟨167, true, (122571/1000000)⟩⟩, ⟨.polynomial 0, [15, 50, 101], ⟨24, true, (8639/20000)⟩⟩, ⟨.polynomial 56, [4, 110, 100], ⟨25, true, (184531/500000)⟩⟩, ⟨.polynomial 1, [17, 108, 99], ⟨28, true, (375751/1000000)⟩⟩, ⟨.polynomial 57, [17, 53, 98], ⟨34, true, (203131/500000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (203131/500000)⟩, ⟨28, true, (375751/1000000)⟩, ⟨25, true, (184531/500000)⟩, ⟨24, true, (8639/20000)⟩, ⟨167, true, (122571/1000000)⟩, ⟨127, true, (172523/1000000)⟩, ⟨37, true, (236297/1000000)⟩, ⟨27, true, (91531/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [18, 110, 35], ⟨38, true, (382157/1000000)⟩⟩, ⟨.polynomial 58, [114, 12, 87], ⟨56, true, (319899/1000000)⟩⟩, ⟨.polynomial 59, [107, 57, 28], ⟨245, true, (49737/125000)⟩⟩, ⟨.polynomial 60, [108, 20, 33], ⟨124, true, (448711/1000000)⟩⟩, ⟨.polynomial 61, [109, 25, 33], ⟨247, true, (347991/1000000)⟩⟩, ⟨.polynomial 62, [110, 21, 44], ⟨249, true, (429111/1000000)⟩⟩, ⟨.polynomial 63, [109, 11, 94], ⟨125, true, (358523/1000000)⟩⟩, ⟨.polynomial 64, [62, 108, 32], ⟨258, true, (89307/250000)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (89307/250000)⟩, ⟨125, true, (358523/1000000)⟩, ⟨249, true, (429111/1000000)⟩, ⟨247, true, (347991/1000000)⟩, ⟨124, true, (448711/1000000)⟩, ⟨245, true, (49737/125000)⟩, ⟨56, true, (319899/1000000)⟩, ⟨38, true, (382157/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [25, 109, 92], ⟨128, true, (380021/1000000)⟩⟩, ⟨.polynomial 65, [108, 105, 35], ⟨345, true, (89747/250000)⟩⟩, ⟨.polynomial 66, [109, 24, 49], ⟨349, true, (376467/1000000)⟩⟩, ⟨.polynomial 4, [107, 46, 36], ⟨358, true, (175207/500000)⟩⟩, ⟨.polynomial 67, [27, 47, 96], ⟨138, true, (385611/1000000)⟩⟩, ⟨.polynomial 68, [35, 48, 22], ⟨378, true, (162759/500000)⟩⟩, ⟨.polynomial 69, [49, 28, 97], ⟨389, true, (17171/50000)⟩⟩, ⟨.polynomial 70, [103, 101, 19], ⟨156, true, (308571/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (308571/1000000)⟩, ⟨389, true, (17171/50000)⟩, ⟨378, true, (162759/500000)⟩, ⟨138, true, (385611/1000000)⟩, ⟨358, true, (175207/500000)⟩, ⟨349, true, (376467/1000000)⟩, ⟨345, true, (89747/250000)⟩, ⟨128, true, (380021/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [102, 101, 40], ⟨569, true, (142319/500000)⟩⟩, ⟨.polynomial 72, [48, 102, 99], ⟨589, true, (35563/125000)⟩⟩, ⟨.polynomial 73, [21, 129, 135, 58, 96], ⟨14, true, (106599/1000000)⟩⟩, ⟨.polynomial 74, [136, 131, 20, 133, 99], ⟨18, true, (101801/1000000)⟩⟩, ⟨.polynomial 5, [138, 116, 136, 128, 47], ⟨235, true, (29841/200000)⟩⟩, ⟨.polynomial 75, [137, 56, 20, 117, 87], ⟨36, true, (86863/500000)⟩⟩, ⟨.polynomial 76, [119, 57, 118, 9, 88], ⟨136, true, (43663/250000)⟩⟩, ⟨.polynomial 77, [72, 126, 136, 20, 103], ⟨457, true, (93669/1000000)⟩⟩]
def state14 : List Endpoint := [⟨457, true, (93669/1000000)⟩, ⟨136, true, (43663/250000)⟩, ⟨36, true, (86863/500000)⟩, ⟨235, true, (29841/200000)⟩, ⟨18, true, (101801/1000000)⟩, ⟨14, true, (106599/1000000)⟩, ⟨589, true, (35563/125000)⟩, ⟨569, true, (142319/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨457, true, (93669/1000000)⟩, ⟨136, true, (43663/250000)⟩, ⟨36, true, (86863/500000)⟩, ⟨235, true, (29841/200000)⟩, ⟨18, true, (101801/1000000)⟩, ⟨14, true, (106599/1000000)⟩, ⟨589, true, (35563/125000)⟩, ⟨569, true, (142319/500000)⟩, ⟨156, true, (308571/1000000)⟩, ⟨389, true, (17171/50000)⟩, ⟨378, true, (162759/500000)⟩, ⟨138, true, (385611/1000000)⟩, ⟨358, true, (175207/500000)⟩, ⟨349, true, (376467/1000000)⟩, ⟨345, true, (89747/250000)⟩, ⟨128, true, (380021/1000000)⟩, ⟨258, true, (89307/250000)⟩, ⟨125, true, (358523/1000000)⟩, ⟨249, true, (429111/1000000)⟩, ⟨247, true, (347991/1000000)⟩, ⟨124, true, (448711/1000000)⟩, ⟨56, true, (319899/1000000)⟩, ⟨38, true, (382157/1000000)⟩, ⟨34, true, (203131/500000)⟩, ⟨28, true, (375751/1000000)⟩, ⟨25, true, (184531/500000)⟩, ⟨24, true, (8639/20000)⟩, ⟨167, true, (122571/1000000)⟩, ⟨37, true, (236297/1000000)⟩, ⟨17, true, (93189/1000000)⟩, ⟨347, false, (286251/500000)⟩, ⟨67, true, (133899/1000000)⟩, ⟨569, false, (9899/20000)⟩, ⟨568, false, (159729/500000)⟩, ⟨269, true, (17797/100000)⟩, ⟨267, true, (31887/250000)⟩, ⟨456, true, (43247/250000)⟩, ⟨179, true, (93687/1000000)⟩, ⟨146, true, (16169/100000)⟩, ⟨137, false, (465341/1000000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨368, true, (62547/500000)⟩, ⟨56, false, (295579/500000)⟩, ⟨135, false, (677259/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨39, true, (40943/250000)⟩, ⟨29, true, (113957/1000000)⟩, ⟨178, true, (118493/1000000)⟩, ⟨46, true, (149199/1000000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨148, true, (123447/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨149, false, (567850212269/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨129, false, (248478618437/500000000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨124, false, (425138045311/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (432686208279/1000000000000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 37, 40, 45, 50, 52, 54, 56, 57, 58, 59, 60, 61, 62, 65, 66, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [102, 16, 101, 92, 73], ⟨578, true, (99253/1000000)⟩⟩, ⟨.polynomial 79, [91, 38, 51, 84, 40], ⟨149, true, (106891/1000000)⟩⟩, ⟨.polynomial 80, [13, 39, 52, 50, 41], ⟨189, true, (20567/200000)⟩⟩, ⟨.polynomial 81, [90, 79, 45, 10, 36], ⟨369, true, (138533/1000000)⟩⟩, ⟨.polynomial 14, [105, 86, 103, 88, 37], ⟨48, true, (133123/1000000)⟩⟩, ⟨.polynomial 82, [89, 81, 87, 11, 38], ⟨489, true, (54949/500000)⟩⟩, ⟨.polynomial 17, [9, 105, 93, 30, 103, 107, 75], ⟨256, true, (73277/500000)⟩⟩, ⟨.polynomial 24, [33, 94, 101, 112, 56, 10, 68], ⟨26, true, (39331/200000)⟩⟩]
def state15 : List Endpoint := [⟨26, true, (39331/200000)⟩, ⟨256, true, (73277/500000)⟩, ⟨489, true, (54949/500000)⟩, ⟨48, true, (133123/1000000)⟩, ⟨369, true, (138533/1000000)⟩, ⟨189, true, (20567/200000)⟩, ⟨149, true, (106891/1000000)⟩, ⟨578, true, (99253/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [13, 94, 91, 113, 37, 22, 52], ⟨47, true, (31883/250000)⟩⟩, ⟨.polynomial 26, [91, 114, 108, 23, 4, 96, 68], ⟨46, true, (8257/50000)⟩⟩, ⟨.polynomial 27, [30, 97, 48, 13, 104, 98, 71], ⟨126, true, (50821/250000)⟩⟩, ⟨.polynomial 83, [105, 23, 93, 14, 104, 98, 72], ⟨268, true, (51397/500000)⟩⟩, ⟨.polynomial 84, [89, 26, 94, 100, 63, 99, 71], ⟨146, true, (16371/100000)⟩⟩, ⟨.polynomial 85, [88, 101, 10, 99, 50, 25, 71], ⟨178, true, (64727/500000)⟩⟩, ⟨.polynomial 86, [121, 96, 110, 4, 36, 108, 86], ⟨346, true, (107447/1000000)⟩⟩, ⟨.polynomial 31, [25, 95, 90, 103, 24, 96, 69], ⟨379, true, (5641/40000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (5641/40000)⟩, ⟨346, true, (107447/1000000)⟩, ⟨178, true, (64727/500000)⟩, ⟨146, true, (16371/100000)⟩, ⟨268, true, (51397/500000)⟩, ⟨126, true, (50821/250000)⟩, ⟨46, true, (8257/50000)⟩, ⟨47, true, (31883/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [123, 15, 112, 118, 38, 108, 88], ⟨357, true, (96391/1000000)⟩⟩, ⟨.polynomial 88, [40, 54, 30, 46, 63, 100, 56], ⟨49, true, (94957/500000)⟩⟩, ⟨.polynomial 89, [40, 55, 27, 47, 64, 4, 57], ⟨89, true, (23909/125000)⟩⟩, ⟨.polynomial 90, [37, 118, 1, 7, 66, 101, 93], ⟨689, true, (51791/500000)⟩⟩, ⟨.polynomial 91, [34, 97, 105, 62, 108, 102, 65], ⟨568, true, (7727/50000)⟩⟩, ⟨.polynomial 92, [126, 58, 124, 5, 125, 99, 65], ⟨79, true, (12013/125000)⟩⟩, ⟨.polynomial 34, [39, 97, 37, 100, 38, 59, 76], ⟨279, true, (136747/1000000)⟩⟩, ⟨.polynomial 93, [111, 98, 34, 101, 35, 60, 77], ⟨379, true, (149699/1000000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (149699/1000000)⟩, ⟨279, true, (136747/1000000)⟩, ⟨79, true, (12013/125000)⟩, ⟨568, true, (7727/50000)⟩, ⟨689, true, (51791/500000)⟩, ⟨89, true, (23909/125000)⟩, ⟨49, true, (94957/500000)⟩, ⟨357, true, (96391/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [16, 14, 118], ⟨24, true, (90959/200000)⟩⟩, ⟨.polynomial 36, [17, 124, 13], ⟨28, true, (392449/1000000)⟩⟩, ⟨.polynomial 37, [28, 125, 68], ⟨38, true, (19591/50000)⟩⟩, ⟨.polynomial 38, [18, 129, 27], ⟨45, true, (314201/1000000)⟩⟩, ⟨.polynomial 95, [122, 21, 64], ⟨245, true, (206271/500000)⟩⟩, ⟨.polynomial 96, [123, 18, 16], ⟨124, true, (229997/500000)⟩⟩, ⟨.polynomial 41, [23, 18, 9], ⟨258, true, (25243/62500)⟩⟩, ⟨.polynomial 42, [123, 8, 109], ⟨259, true, (322747/1000000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (322747/1000000)⟩, ⟨258, true, (25243/62500)⟩, ⟨124, true, (229997/500000)⟩, ⟨245, true, (206271/500000)⟩, ⟨45, true, (314201/1000000)⟩, ⟨38, true, (19591/50000)⟩, ⟨28, true, (392449/1000000)⟩, ⟨24, true, (90959/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [21, 20, 109], ⟨128, true, (199539/500000)⟩⟩, ⟨.polynomial 44, [21, 67, 13], ⟨289, true, (192173/500000)⟩⟩, ⟨.polynomial 45, [19, 121, 70], ⟨345, true, (74687/200000)⟩⟩, ⟨.polynomial 97, [20, 36, 22], ⟨134, true, (445809/1000000)⟩⟩, ⟨.polynomial 47, [19, 12, 114], ⟨359, true, (33909/100000)⟩⟩, ⟨.polynomial 48, [38, 79, 114], ⟨138, true, (196373/500000)⟩⟩, ⟨.polynomial 49, [80, 34, 18], ⟨389, true, (367209/1000000)⟩⟩, ⟨.polynomial 98, [39, 122, 120], ⟨145, true, (279669/1000000)⟩⟩]
def state19 : List Endpoint := [⟨145, true, (279669/1000000)⟩, ⟨389, true, (367209/1000000)⟩, ⟨138, true, (196373/500000)⟩, ⟨359, true, (33909/100000)⟩, ⟨134, true, (445809/1000000)⟩, ⟨345, true, (74687/200000)⟩, ⟨289, true, (192173/500000)⟩, ⟨128, true, (199539/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨145, true, (279669/1000000)⟩, ⟨389, true, (367209/1000000)⟩, ⟨138, true, (196373/500000)⟩, ⟨359, true, (33909/100000)⟩, ⟨134, true, (445809/1000000)⟩, ⟨345, true, (74687/200000)⟩, ⟨289, true, (192173/500000)⟩, ⟨128, true, (199539/500000)⟩, ⟨259, true, (322747/1000000)⟩, ⟨258, true, (25243/62500)⟩, ⟨124, true, (229997/500000)⟩, ⟨245, true, (206271/500000)⟩, ⟨45, true, (314201/1000000)⟩, ⟨38, true, (19591/50000)⟩, ⟨28, true, (392449/1000000)⟩, ⟨24, true, (90959/200000)⟩, ⟨379, true, (149699/1000000)⟩, ⟨79, true, (12013/125000)⟩, ⟨568, true, (7727/50000)⟩, ⟨89, true, (23909/125000)⟩, ⟨49, true, (94957/500000)⟩, ⟨357, true, (96391/1000000)⟩, ⟨346, true, (107447/1000000)⟩, ⟨178, true, (64727/500000)⟩, ⟨268, true, (51397/500000)⟩, ⟨126, true, (50821/250000)⟩, ⟨46, true, (8257/50000)⟩, ⟨47, true, (31883/250000)⟩, ⟨26, true, (39331/200000)⟩, ⟨256, true, (73277/500000)⟩, ⟨489, true, (54949/500000)⟩, ⟨48, true, (133123/1000000)⟩, ⟨149, true, (106891/1000000)⟩, ⟨36, true, (86863/500000)⟩, ⟨235, true, (29841/200000)⟩, ⟨18, true, (101801/1000000)⟩, ⟨14, true, (106599/1000000)⟩, ⟨569, true, (142319/500000)⟩, ⟨156, true, (308571/1000000)⟩, ⟨125, true, (358523/1000000)⟩, ⟨249, true, (429111/1000000)⟩, ⟨247, true, (347991/1000000)⟩, ⟨56, true, (319899/1000000)⟩, ⟨25, true, (184531/500000)⟩, ⟨167, true, (122571/1000000)⟩, ⟨37, true, (236297/1000000)⟩, ⟨17, true, (93189/1000000)⟩, ⟨347, false, (286251/500000)⟩, ⟨67, true, (133899/1000000)⟩, ⟨569, false, (9899/20000)⟩, ⟨267, true, (31887/250000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨56, false, (295579/500000)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨148, true, (123447/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨149, false, (567850212269/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨129, false, (248478618437/500000000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨124, false, (425138045311/500000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 38, 42, 43, 44, 45, 47, 48, 57, 58, 59, 61, 65, 67, 68, 69, 70, 71, 72, 75, 80, 81, 83, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 99, [15, 51], ⟨27, true, (47773/250000)⟩⟩, ⟨.polynomial 50, [44, 69], ⟨29, true, (131969/1000000)⟩⟩, ⟨.polynomial 100, [39, 55], ⟨59, true, (24031/200000)⟩⟩, ⟨.polynomial 101, [45, 52], ⟨69, true, (41281/250000)⟩⟩, ⟨.polynomial 54, [4], ⟨134, false, (720331/1000000)⟩⟩, ⟨.polynomial 54, [9], ⟨145, false, (554191/1000000)⟩⟩, ⟨.polynomial 55, [11], ⟨135, false, (125313/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [86, 102, 33, 35, 85, 80], ⟨56, false, (29543/50000)⟩⟩]
def state20 : List Endpoint := [⟨56, false, (29543/50000)⟩, ⟨135, false, (125313/200000)⟩, ⟨145, false, (554191/1000000)⟩, ⟨134, false, (720331/1000000)⟩, ⟨69, true, (41281/250000)⟩, ⟨59, true, (24031/200000)⟩, ⟨29, true, (131969/1000000)⟩, ⟨27, true, (47773/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 103, 34, 36, 21, 105, 99], ⟨368, true, (67053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [87, 102, 112, 8, 114, 108, 2], ⟨137, false, (214297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [88, 103, 113, 9, 43, 108, 99], ⟨367, true, (13013/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [89, 104, 114, 10, 23, 22], ⟨457, true, (99973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 105, 115, 11, 43, 106, 100], ⟨478, true, (98519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [91, 106, 116, 12, 115, 22], ⟨578, true, (13209/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 38, 114, 42, 50, 24, 70], ⟨146, true, (4297/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 39, 115, 43, 42, 56, 2], ⟨467, true, (36441/250000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (36441/250000)⟩, ⟨146, true, (4297/25000)⟩, ⟨578, true, (13209/125000)⟩, ⟨478, true, (98519/1000000)⟩, ⟨457, true, (99973/1000000)⟩, ⟨367, true, (13013/125000)⟩, ⟨137, false, (214297/500000)⟩, ⟨368, true, (67053/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [93, 40, 116, 44, 36, 56, 46], ⟨469, true, (89153/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [92, 38, 120, 62, 91, 81], ⟨378, false, (491443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [92, 9, 118, 51, 92], ⟨36, false, (10537/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [93, 10, 119, 52, 31, 24, 107], ⟨456, true, (191787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [94, 11, 120, 53, 37, 36, 100], ⟨679, true, (51541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [95, 12, 121, 54, 40, 22], ⟨689, true, (13247/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [95, 10, 125, 49, 123, 54, 106], ⟨179, true, (759/8000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [96, 11, 126, 50, 123, 109, 41], ⟨678, true, (26099/250000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (26099/250000)⟩, ⟨179, true, (759/8000)⟩, ⟨689, true, (13247/125000)⟩, ⟨679, true, (51541/500000)⟩, ⟨456, true, (191787/1000000)⟩, ⟨36, false, (10537/31250)⟩, ⟨378, false, (491443/1000000)⟩, ⟨469, true, (89153/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [16, 107, 72, 127, 132, 58, 122], ⟨237, true, (105737/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [17, 108, 73, 128, 56, 113, 111], ⟨478, true, (19863/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [95, 11, 51, 121, 93, 86], ⟨169, false, (491411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [78, 11, 77, 122, 134, 63, 73], ⟨16, true, (95953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [94, 8, 117, 50, 3, 69, 121], ⟨267, true, (70893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [95, 9, 118, 51, 22, 23], ⟨156, false, (244223/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [77, 14, 19, 52, 85, 62, 7], ⟨169, true, (98101/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [95, 49, 22, 120, 139, 74, 45], ⟨26, true, (213677/1000000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (213677/1000000)⟩, ⟨169, true, (98101/1000000)⟩, ⟨156, false, (244223/500000)⟩, ⟨267, true, (70893/500000)⟩, ⟨16, true, (95953/1000000)⟩, ⟨169, false, (491411/1000000)⟩, ⟨478, true, (19863/200000)⟩, ⟨237, true, (105737/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨26, true, (213677/1000000)⟩, ⟨169, true, (98101/1000000)⟩, ⟨156, false, (244223/500000)⟩, ⟨267, true, (70893/500000)⟩, ⟨16, true, (95953/1000000)⟩, ⟨169, false, (491411/1000000)⟩, ⟨478, true, (19863/200000)⟩, ⟨678, true, (26099/250000)⟩, ⟨179, true, (759/8000)⟩, ⟨689, true, (13247/125000)⟩, ⟨679, true, (51541/500000)⟩, ⟨456, true, (191787/1000000)⟩, ⟨36, false, (10537/31250)⟩, ⟨378, false, (491443/1000000)⟩, ⟨469, true, (89153/500000)⟩, ⟨467, true, (36441/250000)⟩, ⟨146, true, (4297/25000)⟩, ⟨578, true, (13209/125000)⟩, ⟨457, true, (99973/1000000)⟩, ⟨367, true, (13013/125000)⟩, ⟨137, false, (214297/500000)⟩, ⟨368, true, (67053/500000)⟩, ⟨56, false, (29543/50000)⟩, ⟨135, false, (125313/200000)⟩, ⟨145, false, (554191/1000000)⟩, ⟨134, false, (720331/1000000)⟩, ⟨69, true, (41281/250000)⟩, ⟨59, true, (24031/200000)⟩, ⟨29, true, (131969/1000000)⟩, ⟨389, true, (367209/1000000)⟩, ⟨138, true, (196373/500000)⟩, ⟨359, true, (33909/100000)⟩, ⟨289, true, (192173/500000)⟩, ⟨128, true, (199539/500000)⟩, ⟨259, true, (322747/1000000)⟩, ⟨258, true, (25243/62500)⟩, ⟨38, true, (19591/50000)⟩, ⟨28, true, (392449/1000000)⟩, ⟨568, true, (7727/50000)⟩, ⟨89, true, (23909/125000)⟩, ⟨357, true, (96391/1000000)⟩, ⟨346, true, (107447/1000000)⟩, ⟨178, true, (64727/500000)⟩, ⟨268, true, (51397/500000)⟩, ⟨46, true, (8257/50000)⟩, ⟨47, true, (31883/250000)⟩, ⟨256, true, (73277/500000)⟩, ⟨18, true, (101801/1000000)⟩, ⟨156, true, (308571/1000000)⟩, ⟨125, true, (358523/1000000)⟩, ⟨56, true, (319899/1000000)⟩, ⟨25, true, (184531/500000)⟩, ⟨167, true, (122571/1000000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 38, 39, 40, 41, 45, 46, 50, 51, 53, 54, 55, 56, 58, 59, 61, 67, 70, 71, 74, 75, 76, 83, 84, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [63, 38, 21, 86, 103, 36], ⟨36, true, (3663/20000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [64, 39, 22, 87, 97, 50, 34], ⟨126, true, (106097/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [65, 40, 23, 88, 95, 36, 34], ⟨269, true, (2509/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [66, 41, 24, 89, 90, 33], ⟨136, true, (183663/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [67, 42, 25, 90, 35, 33], ⟨369, true, (37031/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [68, 43, 26, 91, 68], ⟨568, false, (155223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 88, 90, 24, 50, 56, 10], ⟨67, true, (18143/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [9, 59, 87, 89, 9], ⟨167, false, (151223/500000)⟩⟩]
def state24 : List Endpoint := [⟨167, false, (151223/500000)⟩, ⟨67, true, (18143/125000)⟩, ⟨568, false, (155223/500000)⟩, ⟨369, true, (37031/250000)⟩, ⟨136, true, (183663/1000000)⟩, ⟨269, true, (2509/12500)⟩, ⟨126, true, (106097/500000)⟩, ⟨36, true, (3663/20000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 1,9, false⟩, [10, 60, 88, 90, 66, 13], ⟨179, false, (18411/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 86, 88, 26, 60, 46, 37], ⟨27, true, (210217/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [67, 87, 89, 27, 113, 46, 65], ⟨37, true, (1233/5000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [68, 88, 90, 28, 112, 58, 109], ⟨17, true, (5899/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [69, 89, 91, 29, 61, 45, 101], ⟨127, true, (18289/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [70, 90, 92, 30, 61, 91, 14], ⟨167, true, (31953/250000)⟩⟩, ⟨.polynomial 0, [14, 58, 106], ⟨24, true, (471817/1000000)⟩⟩, ⟨.polynomial 56, [5, 115, 105], ⟨25, true, (396217/1000000)⟩⟩]
def state25 : List Endpoint := [⟨25, true, (396217/1000000)⟩, ⟨24, true, (471817/1000000)⟩, ⟨167, true, (31953/250000)⟩, ⟨127, true, (18289/100000)⟩, ⟨17, true, (5899/62500)⟩, ⟨37, true, (1233/5000)⟩, ⟨27, true, (210217/1000000)⟩, ⟨179, false, (18411/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [16, 113, 59], ⟨28, true, (409471/1000000)⟩⟩, ⟨.polynomial 57, [16, 61, 58], ⟨34, true, (455737/1000000)⟩⟩, ⟨.polynomial 2, [17, 115, 39], ⟨38, true, (25641/62500)⟩⟩, ⟨.polynomial 102, [64, 119, 37], ⟨45, true, (64101/200000)⟩⟩, ⟨.polynomial 58, [120, 13, 100], ⟨56, true, (41393/125000)⟩⟩, ⟨.polynomial 59, [113, 67, 32], ⟨245, true, (431341/1000000)⟩⟩, ⟨.polynomial 60, [114, 20, 38], ⟨124, true, (238537/500000)⟩⟩, ⟨.polynomial 61, [115, 26, 38], ⟨247, true, (7611/20000)⟩⟩]
def state26 : List Endpoint := [⟨247, true, (7611/20000)⟩, ⟨124, true, (238537/500000)⟩, ⟨245, true, (431341/1000000)⟩, ⟨56, true, (41393/125000)⟩, ⟨45, true, (64101/200000)⟩, ⟨38, true, (25641/62500)⟩, ⟨34, true, (455737/1000000)⟩, ⟨28, true, (409471/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 62, [116, 21, 38], ⟨249, true, (236013/500000)⟩⟩, ⟨.polynomial 63, [115, 12, 107], ⟨125, true, (36889/100000)⟩⟩, ⟨.polynomial 3, [24, 69, 104], ⟨128, true, (101997/250000)⟩⟩, ⟨.polynomial 65, [68, 113, 38], ⟨345, true, (196117/500000)⟩⟩, ⟨.polynomial 103, [69, 24, 44], ⟨134, true, (46299/100000)⟩⟩, ⟨.polynomial 66, [70, 24, 43], ⟨349, true, (433877/1000000)⟩⟩, ⟨.polynomial 4, [116, 51, 68], ⟨358, true, (190823/500000)⟩⟩, ⟨.polynomial 67, [27, 52, 109], ⟨138, true, (410769/1000000)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (410769/1000000)⟩, ⟨358, true, (190823/500000)⟩, ⟨349, true, (433877/1000000)⟩, ⟨134, true, (46299/100000)⟩, ⟨345, true, (196117/500000)⟩, ⟨128, true, (101997/250000)⟩, ⟨125, true, (36889/100000)⟩, ⟨249, true, (236013/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 68, [51, 53, 39], ⟨378, true, (171303/500000)⟩⟩, ⟨.polynomial 69, [54, 28, 42], ⟨389, true, (194103/500000)⟩⟩, ⟨.polynomial 104, [52, 118, 116], ⟨145, true, (285973/1000000)⟩⟩, ⟨.polynomial 70, [117, 115, 21], ⟨156, true, (78453/250000)⟩⟩, ⟨.polynomial 105, [118, 53, 78], ⟨158, true, (164063/500000)⟩⟩, ⟨.polynomial 71, [117, 116, 47], ⟨569, true, (144541/500000)⟩⟩, ⟨.polynomial 72, [55, 117, 115], ⟨589, true, (36459/125000)⟩⟩, ⟨.polynomial 106, [144, 130, 24, 133, 113], ⟨234, true, (94781/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (94781/1000000)⟩, ⟨589, true, (36459/125000)⟩, ⟨569, true, (144541/500000)⟩, ⟨158, true, (164063/500000)⟩, ⟨156, true, (78453/250000)⟩, ⟨145, true, (285973/1000000)⟩, ⟨389, true, (194103/500000)⟩, ⟨378, true, (171303/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨234, true, (94781/1000000)⟩, ⟨589, true, (36459/125000)⟩, ⟨569, true, (144541/500000)⟩, ⟨158, true, (164063/500000)⟩, ⟨156, true, (78453/250000)⟩, ⟨145, true, (285973/1000000)⟩, ⟨389, true, (194103/500000)⟩, ⟨378, true, (171303/500000)⟩, ⟨138, true, (410769/1000000)⟩, ⟨358, true, (190823/500000)⟩, ⟨349, true, (433877/1000000)⟩, ⟨134, true, (46299/100000)⟩, ⟨345, true, (196117/500000)⟩, ⟨128, true, (101997/250000)⟩, ⟨125, true, (36889/100000)⟩, ⟨249, true, (236013/500000)⟩, ⟨247, true, (7611/20000)⟩, ⟨124, true, (238537/500000)⟩, ⟨245, true, (431341/1000000)⟩, ⟨56, true, (41393/125000)⟩, ⟨45, true, (64101/200000)⟩, ⟨38, true, (25641/62500)⟩, ⟨34, true, (455737/1000000)⟩, ⟨28, true, (409471/1000000)⟩, ⟨25, true, (396217/1000000)⟩, ⟨17, true, (5899/62500)⟩, ⟨37, true, (1233/5000)⟩, ⟨27, true, (210217/1000000)⟩, ⟨179, false, (18411/50000)⟩, ⟨167, false, (151223/500000)⟩, ⟨67, true, (18143/125000)⟩, ⟨568, false, (155223/500000)⟩, ⟨269, true, (2509/12500)⟩, ⟨26, true, (213677/1000000)⟩, ⟨156, false, (244223/500000)⟩, ⟨267, true, (70893/500000)⟩, ⟨478, true, (19863/200000)⟩, ⟨179, true, (759/8000)⟩, ⟨456, true, (191787/1000000)⟩, ⟨36, false, (10537/31250)⟩, ⟨378, false, (491443/1000000)⟩, ⟨469, true, (89153/500000)⟩, ⟨146, true, (4297/25000)⟩, ⟨137, false, (214297/500000)⟩, ⟨368, true, (67053/500000)⟩, ⟨56, false, (29543/50000)⟩, ⟨135, false, (125313/200000)⟩, ⟨134, false, (720331/1000000)⟩, ⟨69, true, (41281/250000)⟩, ⟨59, true, (24031/200000)⟩, ⟨29, true, (131969/1000000)⟩, ⟨359, true, (33909/100000)⟩, ⟨258, true, (25243/62500)⟩, ⟨89, true, (23909/125000)⟩, ⟨357, true, (96391/1000000)⟩, ⟨178, true, (64727/500000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨158, false, (747014028149/1000000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (364284841909/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 37, 40, 42, 43, 46, 48, 51, 52, 53, 54, 56, 60, 61, 62, 63, 65, 66, 67, 68, 71, 75, 79, 80, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 5, [106, 88, 104, 97, 39], ⟨235, true, (153193/1000000)⟩⟩, ⟨.polynomial 75, [105, 45, 22, 89, 67], ⟨36, true, (9317/50000)⟩⟩, ⟨.polynomial 76, [91, 46, 90, 10, 68], ⟨136, true, (186781/1000000)⟩⟩, ⟨.polynomial 107, [91, 9, 54, 47, 69], ⟨369, true, (37939/250000)⟩⟩, ⟨.polynomial 8, [15, 91, 94, 9, 72], ⟨148, true, (129913/1000000)⟩⟩, ⟨.polynomial 77, [25, 97, 106, 23, 83], ⟨457, true, (51713/500000)⟩⟩, ⟨.polynomial 108, [60, 9, 15, 90, 52], ⟨578, true, (53563/500000)⟩⟩, ⟨.polynomial 109, [110, 93, 32, 18, 50], ⟨14, true, (61069/500000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (61069/500000)⟩, ⟨578, true, (53563/500000)⟩, ⟨457, true, (51713/500000)⟩, ⟨148, true, (129913/1000000)⟩, ⟨369, true, (37939/250000)⟩, ⟨136, true, (186781/1000000)⟩, ⟨36, true, (9317/50000)⟩, ⟨235, true, (153193/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 110, [111, 63, 33, 16, 51], ⟨18, true, (29637/250000)⟩⟩, ⟨.polynomial 79, [20, 46, 68, 95, 52], ⟨149, true, (123963/1000000)⟩⟩, ⟨.polynomial 80, [18, 47, 69, 65, 53], ⟨189, true, (120821/1000000)⟩⟩, ⟨.polynomial 111, [109, 7, 59, 55, 50], ⟨689, true, (10753/100000)⟩⟩, ⟨.polynomial 81, [100, 0, 56, 14, 43], ⟨369, true, (157089/1000000)⟩⟩, ⟨.polynomial 112, [4, 57, 111, 21, 87], ⟨168, true, (95871/1000000)⟩⟩, ⟨.polynomial 113, [112, 20, 67, 58, 88], ⟨689, true, (27359/250000)⟩⟩, ⟨.polynomial 14, [115, 100, 113, 102, 46], ⟨48, true, (34247/250000)⟩⟩]
def state30 : List Endpoint := [⟨48, true, (34247/250000)⟩, ⟨689, true, (27359/250000)⟩, ⟨168, true, (95871/1000000)⟩, ⟨369, true, (157089/1000000)⟩, ⟨689, true, (10753/100000)⟩, ⟨189, true, (120821/1000000)⟩, ⟨149, true, (123963/1000000)⟩, ⟨18, true, (29637/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [103, 1, 101, 17, 47], ⟨489, true, (120159/1000000)⟩⟩, ⟨.polynomial 114, [24, 66, 97, 121, 23, 118, 88], ⟨379, true, (151461/1000000)⟩⟩, ⟨.polynomial 17, [17, 116, 106, 41, 115, 118, 92], ⟨256, true, (152769/1000000)⟩⟩, ⟨.polynomial 25, [11, 73, 105, 123, 44, 31, 65], ⟨47, true, (146511/1000000)⟩⟩, ⟨.polynomial 26, [105, 124, 118, 32, 4, 108, 86], ⟨46, true, (171561/1000000)⟩⟩, ⟨.polynomial 27, [38, 109, 63, 20, 115, 110, 89], ⟨126, true, (106159/500000)⟩⟩, ⟨.polynomial 83, [116, 31, 107, 21, 115, 110, 90], ⟨268, true, (108903/1000000)⟩⟩, ⟨.polynomial 84, [9, 35, 108, 112, 18, 111, 89], ⟨146, true, (43169/250000)⟩⟩]
def state31 : List Endpoint := [⟨146, true, (43169/250000)⟩, ⟨268, true, (108903/1000000)⟩, ⟨126, true, (106159/500000)⟩, ⟨46, true, (171561/1000000)⟩, ⟨47, true, (146511/1000000)⟩, ⟨256, true, (152769/1000000)⟩, ⟨379, true, (151461/1000000)⟩, ⟨489, true, (120159/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 85, [104, 113, 13, 78, 61, 33, 89], ⟨178, true, (137721/1000000)⟩⟩, ⟨.polynomial 86, [131, 110, 121, 4, 46, 119, 102], ⟨346, true, (2831/25000)⟩⟩, ⟨.polynomial 87, [132, 19, 122, 127, 47, 118, 103], ⟨357, true, (102427/1000000)⟩⟩, ⟨.polynomial 88, [49, 64, 37, 52, 85, 113, 70], ⟨49, true, (231967/1000000)⟩⟩, ⟨.polynomial 89, [49, 65, 34, 53, 86, 3, 71], ⟨89, true, (22893/100000)⟩⟩, ⟨.polynomial 115, [46, 127, 21, 6, 134, 114, 108], ⟨168, true, (6131/62500)⟩⟩, ⟨.polynomial 90, [45, 128, 2, 7, 80, 115, 109], ⟨689, true, (60227/500000)⟩⟩, ⟨.polynomial 91, [43, 1, 36, 75, 120, 116, 78], ⟨568, true, (8327/50000)⟩⟩]
def state32 : List Endpoint := [⟨568, true, (8327/50000)⟩, ⟨689, true, (60227/500000)⟩, ⟨168, true, (6131/62500)⟩, ⟨89, true, (22893/100000)⟩, ⟨49, true, (231967/1000000)⟩, ⟨357, true, (102427/1000000)⟩, ⟨346, true, (2831/25000)⟩, ⟨178, true, (137721/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 116, [54, 112, 4, 39, 90, 68, 99], ⟨78, true, (173981/1000000)⟩⟩, ⟨.polynomial 92, [137, 70, 135, 15, 136, 114, 79], ⟨79, true, (21261/200000)⟩⟩, ⟨.polynomial 34, [48, 114, 47, 115, 86, 71, 96], ⟨279, true, (148013/1000000)⟩⟩, ⟨.polynomial 93, [124, 115, 43, 116, 44, 72, 97], ⟨379, true, (31471/200000)⟩⟩, ⟨.polynomial 36, [69, 113, 13], ⟨68, false, (115811/500000)⟩⟩, ⟨.polynomial 36, [70, 135, 14], ⟨28, true, (20779/50000)⟩⟩, ⟨.polynomial 37, [36, 136, 82], ⟨38, true, (206723/500000)⟩⟩, ⟨.polynomial 38, [19, 140, 33], ⟨45, true, (342937/1000000)⟩⟩]
def state33 : List Endpoint := [⟨45, true, (342937/1000000)⟩, ⟨38, true, (206723/500000)⟩, ⟨28, true, (20779/50000)⟩, ⟨68, false, (115811/500000)⟩, ⟨379, true, (31471/200000)⟩, ⟨279, true, (148013/1000000)⟩, ⟨79, true, (21261/200000)⟩, ⟨78, true, (173981/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨45, true, (342937/1000000)⟩, ⟨38, true, (206723/500000)⟩, ⟨28, true, (20779/50000)⟩, ⟨68, false, (115811/500000)⟩, ⟨379, true, (31471/200000)⟩, ⟨279, true, (148013/1000000)⟩, ⟨79, true, (21261/200000)⟩, ⟨78, true, (173981/1000000)⟩, ⟨568, true, (8327/50000)⟩, ⟨689, true, (60227/500000)⟩, ⟨168, true, (6131/62500)⟩, ⟨89, true, (22893/100000)⟩, ⟨49, true, (231967/1000000)⟩, ⟨357, true, (102427/1000000)⟩, ⟨346, true, (2831/25000)⟩, ⟨178, true, (137721/1000000)⟩, ⟨146, true, (43169/250000)⟩, ⟨268, true, (108903/1000000)⟩, ⟨126, true, (106159/500000)⟩, ⟨46, true, (171561/1000000)⟩, ⟨47, true, (146511/1000000)⟩, ⟨256, true, (152769/1000000)⟩, ⟨489, true, (120159/1000000)⟩, ⟨369, true, (157089/1000000)⟩, ⟨189, true, (120821/1000000)⟩, ⟨149, true, (123963/1000000)⟩, ⟨18, true, (29637/250000)⟩, ⟨14, true, (61069/500000)⟩, ⟨578, true, (53563/500000)⟩, ⟨457, true, (51713/500000)⟩, ⟨148, true, (129913/1000000)⟩, ⟨136, true, (186781/1000000)⟩, ⟨36, true, (9317/50000)⟩, ⟨235, true, (153193/1000000)⟩, ⟨234, true, (94781/1000000)⟩, ⟨569, true, (144541/500000)⟩, ⟨156, true, (78453/250000)⟩, ⟨125, true, (36889/100000)⟩, ⟨247, true, (7611/20000)⟩, ⟨56, true, (41393/125000)⟩, ⟨25, true, (396217/1000000)⟩, ⟨17, true, (5899/62500)⟩, ⟨37, true, (1233/5000)⟩, ⟨27, true, (210217/1000000)⟩, ⟨179, false, (18411/50000)⟩, ⟨167, false, (151223/500000)⟩, ⟨67, true, (18143/125000)⟩, ⟨568, false, (155223/500000)⟩, ⟨269, true, (2509/12500)⟩, ⟨26, true, (213677/1000000)⟩, ⟨156, false, (244223/500000)⟩, ⟨267, true, (70893/500000)⟩, ⟨478, true, (19863/200000)⟩, ⟨456, true, (191787/1000000)⟩, ⟨378, false, (491443/1000000)⟩, ⟨469, true, (89153/500000)⟩, ⟨368, true, (67053/500000)⟩, ⟨56, false, (29543/50000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 44, 54, 56, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 84, 85, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 145, 146] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 95, [95, 21, 53], ⟨245, true, (109389/250000)⟩⟩, ⟨.polynomial 96, [96, 19, 17], ⟨124, true, (238997/500000)⟩⟩, ⟨.polynomial 41, [23, 19, 10], ⟨258, true, (107053/250000)⟩⟩, ⟨.polynomial 42, [96, 8, 85], ⟨259, true, (334013/1000000)⟩⟩, ⟨.polynomial 43, [22, 21, 14], ⟨128, true, (419317/1000000)⟩⟩, ⟨.polynomial 44, [22, 53, 14], ⟨289, true, (430077/1000000)⟩⟩, ⟨.polynomial 45, [20, 95, 59], ⟨345, true, (398027/1000000)⟩⟩, ⟨.polynomial 45, [76, 21, 96], ⟨456, false, (65983/200000)⟩⟩]
def state34 : List Endpoint := [⟨456, false, (65983/200000)⟩, ⟨345, true, (398027/1000000)⟩, ⟨289, true, (430077/1000000)⟩, ⟨128, true, (419317/1000000)⟩, ⟨259, true, (334013/1000000)⟩, ⟨258, true, (107053/250000)⟩, ⟨124, true, (238997/500000)⟩, ⟨245, true, (109389/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 97, [22, 39, 24], ⟨134, true, (472697/1000000)⟩⟩, ⟨.polynomial 117, [23, 32, 64], ⟨349, true, (89727/200000)⟩⟩, ⟨.polynomial 46, [99, 66, 18], ⟨358, true, (196823/500000)⟩⟩, ⟨.polynomial 47, [24, 15, 93], ⟨359, true, (176391/500000)⟩⟩, ⟨.polynomial 48, [43, 68, 22], ⟨138, true, (418983/1000000)⟩⟩, ⟨.polynomial 49, [69, 36, 22], ⟨389, true, (411649/1000000)⟩⟩, ⟨.polynomial 98, [43, 101, 99], ⟨145, true, (144713/500000)⟩⟩, ⟨.polynomial 118, [65, 62, 25], ⟨158, false, (175199/250000)⟩⟩]
def state35 : List Endpoint := [⟨158, false, (175199/250000)⟩, ⟨145, true, (144713/500000)⟩, ⟨389, true, (411649/1000000)⟩, ⟨138, true, (418983/1000000)⟩, ⟨359, true, (176391/500000)⟩, ⟨358, true, (196823/500000)⟩, ⟨349, true, (89727/200000)⟩, ⟨134, true, (472697/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 119, [101, 44, 31], ⟨158, true, (337847/1000000)⟩⟩, ⟨.polynomial 50, [57, 87], ⟨29, true, (141679/1000000)⟩⟩, ⟨.polynomial 100, [53, 75], ⟨59, true, (24423/200000)⟩⟩, ⟨.polynomial 120, [6, 73], ⟨137, true, (108853/500000)⟩⟩, ⟨.polynomial 121, [65, 64], ⟨169, false, (472529/1000000)⟩⟩, ⟨.polynomial 122, [55], ⟨123, true, (94781/1000000)⟩⟩, ⟨.polynomial 54, [7], ⟨134, false, (355287/500000)⟩⟩, ⟨.polynomial 54, [14], ⟨145, false, (527303/1000000)⟩⟩]
def state36 : List Endpoint := [⟨145, false, (527303/1000000)⟩, ⟨134, false, (355287/500000)⟩, ⟨123, true, (94781/1000000)⟩, ⟨169, false, (472529/1000000)⟩, ⟨137, true, (108853/500000)⟩, ⟨59, true, (24423/200000)⟩, ⟨29, true, (141679/1000000)⟩, ⟨158, true, (337847/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 55, [17], ⟨135, false, (601973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [105, 120, 44, 74, 104, 99], ⟨56, false, (29537/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [106, 121, 45, 75, 27, 123, 117], ⟨368, true, (137081/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [106, 120, 128, 70, 59, 125, 116], ⟨367, true, (1323/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [107, 121, 129, 71, 28, 27], ⟨457, true, (107367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 6,8, true⟩, [108, 122, 130, 72, 32, 46, 76], ⟨678, false, (60479/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [108, 47, 129, 79, 57, 28, 60], ⟨146, true, (184851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [109, 48, 130, 80, 51, 69, 83], ⟨467, true, (155783/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (155783/1000000)⟩, ⟨146, true, (184851/1000000)⟩, ⟨678, false, (60479/250000)⟩, ⟨457, true, (107367/1000000)⟩, ⟨367, true, (1323/12500)⟩, ⟨368, true, (137081/1000000)⟩, ⟨56, false, (29537/50000)⟩, ⟨135, false, (601973/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [110, 49, 131, 81, 132, 124, 56], ⟨169, true, (51863/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [109, 46, 134, 75, 108, 100], ⟨378, false, (491101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [109, 7, 133, 66, 109], ⟨36, false, (334209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [110, 8, 134, 67, 35, 28, 123], ⟨456, true, (203987/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [111, 9, 135, 68, 48, 26, 58], ⟨469, true, (12591/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [112, 10, 136, 69, 78, 17, 52], ⟨167, true, (129019/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [113, 11, 137, 70, 44, 42, 119], ⟨679, true, (53419/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [114, 12, 138, 71, 50, 25], ⟨689, true, (1929/15625)⟩⟩]
def state38 : List Endpoint := [⟨689, true, (1929/15625)⟩, ⟨679, true, (53419/500000)⟩, ⟨167, true, (129019/1000000)⟩, ⟨469, true, (12591/62500)⟩, ⟨456, true, (203987/1000000)⟩, ⟨36, false, (334209/1000000)⟩, ⟨378, false, (491101/1000000)⟩, ⟨169, true, (51863/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨689, true, (1929/15625)⟩, ⟨679, true, (53419/500000)⟩, ⟨167, true, (129019/1000000)⟩, ⟨469, true, (12591/62500)⟩, ⟨456, true, (203987/1000000)⟩, ⟨36, false, (334209/1000000)⟩, ⟨378, false, (491101/1000000)⟩, ⟨169, true, (51863/500000)⟩, ⟨467, true, (155783/1000000)⟩, ⟨146, true, (184851/1000000)⟩, ⟨678, false, (60479/250000)⟩, ⟨457, true, (107367/1000000)⟩, ⟨367, true, (1323/12500)⟩, ⟨368, true, (137081/1000000)⟩, ⟨56, false, (29537/50000)⟩, ⟨135, false, (601973/1000000)⟩, ⟨145, false, (527303/1000000)⟩, ⟨134, false, (355287/500000)⟩, ⟨123, true, (94781/1000000)⟩, ⟨169, false, (472529/1000000)⟩, ⟨137, true, (108853/500000)⟩, ⟨59, true, (24423/200000)⟩, ⟨29, true, (141679/1000000)⟩, ⟨158, true, (337847/1000000)⟩, ⟨158, false, (175199/250000)⟩, ⟨145, true, (144713/500000)⟩, ⟨389, true, (411649/1000000)⟩, ⟨138, true, (418983/1000000)⟩, ⟨359, true, (176391/500000)⟩, ⟨358, true, (196823/500000)⟩, ⟨456, false, (65983/200000)⟩, ⟨345, true, (398027/1000000)⟩, ⟨289, true, (430077/1000000)⟩, ⟨128, true, (419317/1000000)⟩, ⟨259, true, (334013/1000000)⟩, ⟨258, true, (107053/250000)⟩, ⟨38, true, (206723/500000)⟩, ⟨28, true, (20779/50000)⟩, ⟨78, true, (173981/1000000)⟩, ⟨568, true, (8327/50000)⟩, ⟨168, true, (6131/62500)⟩, ⟨89, true, (22893/100000)⟩, ⟨357, true, (102427/1000000)⟩, ⟨346, true, (2831/25000)⟩, ⟨178, true, (137721/1000000)⟩, ⟨268, true, (108903/1000000)⟩, ⟨46, true, (171561/1000000)⟩, ⟨47, true, (146511/1000000)⟩, ⟨256, true, (152769/1000000)⟩, ⟨149, true, (123963/1000000)⟩, ⟨18, true, (29637/250000)⟩, ⟨14, true, (61069/500000)⟩, ⟨148, true, (129913/1000000)⟩, ⟨235, true, (153193/1000000)⟩, ⟨156, true, (78453/250000)⟩, ⟨125, true, (36889/100000)⟩, ⟨247, true, (7611/20000)⟩, ⟨56, true, (41393/125000)⟩, ⟨25, true, (396217/1000000)⟩, ⟨17, true, (5899/62500)⟩, ⟨67, true, (18143/125000)⟩, ⟨267, true, (70893/500000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 41, 42, 47, 48, 50, 51, 53, 54, 55, 57, 59, 60, 61, 65, 66, 67, 70, 73, 76, 77, 78, 79, 80, 81, 86, 91, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [78, 11, 105, 47, 104, 49, 88], ⟨179, true, (97181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [79, 12, 106, 48, 104, 91, 40], ⟨678, true, (27161/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,3, false⟩, [16, 89, 62, 107, 112, 55, 104], ⟨237, true, (107789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [65, 11, 64, 102, 112, 54, 62], ⟨16, true, (100181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [77, 8, 97, 47, 1, 60, 101], ⟨267, true, (18563/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [78, 9, 98, 48, 20, 21], ⟨156, false, (11547/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [21, 95, 26, 48, 21], ⟨137, false, (203273/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [22, 96, 27, 49, 38, 32], ⟨457, true, (55369/500000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (55369/500000)⟩, ⟨137, false, (203273/500000)⟩, ⟨156, false, (11547/25000)⟩, ⟨267, true, (18563/125000)⟩, ⟨16, true, (100181/1000000)⟩, ⟨237, true, (107789/1000000)⟩, ⟨678, true, (27161/250000)⟩, ⟨179, true, (97181/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [23, 97, 28, 50, 37, 31], ⟨578, true, (1183/10000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [80, 48, 22, 102, 119, 67, 46], ⟨26, true, (226131/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [81, 49, 23, 103, 118, 46], ⟨36, true, (189451/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [82, 50, 24, 104, 29, 66, 44], ⟨126, true, (55207/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [83, 51, 25, 105, 112, 46, 44], ⟨269, true, (212777/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [84, 52, 26, 106, 107, 40], ⟨136, true, (190769/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [85, 53, 27, 107, 42, 40], ⟨369, true, (8059/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [86, 54, 28, 108, 86], ⟨568, false, (307471/1000000)⟩⟩]
def state40 : List Endpoint := [⟨568, false, (307471/1000000)⟩, ⟨369, true, (8059/50000)⟩, ⟨136, true, (190769/1000000)⟩, ⟨269, true, (212777/1000000)⟩, ⟨126, true, (55207/250000)⟩, ⟨36, true, (189451/1000000)⟩, ⟨26, true, (226131/1000000)⟩, ⟨578, true, (1183/10000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 105, 107, 8, 62, 73, 12], ⟨67, true, (4797/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [11, 19, 104, 106, 70, 35, 119], ⟨237, true, (27543/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [12, 20, 105, 107, 110, 70, 108], ⟨478, true, (6277/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,6, true⟩, [13, 21, 106, 108, 13], ⟨167, false, (6897/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,9, false⟩, [14, 22, 107, 109, 87, 39], ⟨179, false, (4371/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [87, 106, 107, 12, 79, 58, 43], ⟨27, true, (224781/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [88, 107, 108, 13, 130, 58, 86], ⟨37, true, (250001/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [89, 108, 109, 14, 129, 73, 127], ⟨17, true, (97017/1000000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (97017/1000000)⟩, ⟨37, true, (250001/1000000)⟩, ⟨27, true, (224781/1000000)⟩, ⟨179, false, (4371/12500)⟩, ⟨167, false, (6897/25000)⟩, ⟨478, true, (6277/62500)⟩, ⟨237, true, (27543/250000)⟩, ⟨67, true, (4797/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨17, true, (97017/1000000)⟩, ⟨37, true, (250001/1000000)⟩, ⟨27, true, (224781/1000000)⟩, ⟨179, false, (4371/12500)⟩, ⟨167, false, (6897/25000)⟩, ⟨478, true, (6277/62500)⟩, ⟨237, true, (27543/250000)⟩, ⟨67, true, (4797/31250)⟩, ⟨568, false, (307471/1000000)⟩, ⟨369, true, (8059/50000)⟩, ⟨136, true, (190769/1000000)⟩, ⟨269, true, (212777/1000000)⟩, ⟨126, true, (55207/250000)⟩, ⟨36, true, (189451/1000000)⟩, ⟨26, true, (226131/1000000)⟩, ⟨578, true, (1183/10000)⟩, ⟨457, true, (55369/500000)⟩, ⟨137, false, (203273/500000)⟩, ⟨156, false, (11547/25000)⟩, ⟨267, true, (18563/125000)⟩, ⟨678, true, (27161/250000)⟩, ⟨179, true, (97181/1000000)⟩, ⟨689, true, (1929/15625)⟩, ⟨679, true, (53419/500000)⟩, ⟨469, true, (12591/62500)⟩, ⟨456, true, (203987/1000000)⟩, ⟨36, false, (334209/1000000)⟩, ⟨378, false, (491101/1000000)⟩, ⟨169, true, (51863/500000)⟩, ⟨467, true, (155783/1000000)⟩, ⟨146, true, (184851/1000000)⟩, ⟨678, false, (60479/250000)⟩, ⟨367, true, (1323/12500)⟩, ⟨368, true, (137081/1000000)⟩, ⟨135, false, (601973/1000000)⟩, ⟨134, false, (355287/500000)⟩, ⟨59, true, (24423/200000)⟩, ⟨29, true, (141679/1000000)⟩, ⟨158, false, (175199/250000)⟩, ⟨456, false, (65983/200000)⟩, ⟨128, true, (419317/1000000)⟩, ⟨258, true, (107053/250000)⟩, ⟨78, true, (173981/1000000)⟩, ⟨568, true, (8327/50000)⟩, ⟨168, true, (6131/62500)⟩, ⟨89, true, (22893/100000)⟩, ⟨357, true, (102427/1000000)⟩, ⟨346, true, (2831/25000)⟩, ⟨178, true, (137721/1000000)⟩, ⟨268, true, (108903/1000000)⟩, ⟨46, true, (171561/1000000)⟩, ⟨47, true, (146511/1000000)⟩, ⟨256, true, (152769/1000000)⟩, ⟨156, true, (78453/250000)⟩, ⟨125, true, (36889/100000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 41, 45, 46, 48, 54, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 78, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 131, 132, 133, 134] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [59, 78, 79, 15, 54, 40, 89], ⟨127, true, (187703/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [60, 79, 80, 16, 54, 45, 29], ⟨167, true, (26629/200000)⟩⟩, ⟨.polynomial 0, [16, 52, 94], ⟨24, true, (122673/250000)⟩⟩, ⟨.polynomial 56, [5, 100, 93], ⟨25, true, (410781/1000000)⟩⟩, ⟨.polynomial 1, [18, 99, 53], ⟨28, true, (214017/500000)⟩⟩, ⟨.polynomial 57, [18, 55, 52], ⟨34, true, (118563/250000)⟩⟩, ⟨.polynomial 2, [19, 101, 39], ⟨38, true, (104883/250000)⟩⟩, ⟨.polynomial 102, [58, 104, 23], ⟨45, true, (350249/1000000)⟩⟩]
def state42 : List Endpoint := [⟨45, true, (350249/1000000)⟩, ⟨38, true, (104883/250000)⟩, ⟨34, true, (118563/250000)⟩, ⟨28, true, (214017/500000)⟩, ⟨25, true, (410781/1000000)⟩, ⟨24, true, (122673/250000)⟩, ⟨167, true, (26629/200000)⟩, ⟨127, true, (187703/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [105, 15, 88], ⟨56, true, (21219/62500)⟩⟩, ⟨.polynomial 123, [106, 51, 24], ⟨58, true, (385281/1000000)⟩⟩, ⟨.polynomial 59, [102, 62, 35], ⟨245, true, (112439/250000)⟩⟩, ⟨.polynomial 60, [103, 23, 41], ⟨124, true, (498679/1000000)⟩⟩, ⟨.polynomial 61, [104, 31, 41], ⟨247, true, (397287/1000000)⟩⟩, ⟨.polynomial 62, [105, 24, 37], ⟨249, true, (507233/1000000)⟩⟩, ⟨.polynomial 63, [104, 13, 96], ⟨125, true, (373703/1000000)⟩⟩, ⟨.polynomial 3, [27, 64, 59], ⟨128, true, (427827/1000000)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (427827/1000000)⟩, ⟨125, true, (373703/1000000)⟩, ⟨249, true, (507233/1000000)⟩, ⟨247, true, (397287/1000000)⟩, ⟨124, true, (498679/1000000)⟩, ⟨245, true, (112439/250000)⟩, ⟨58, true, (385281/1000000)⟩, ⟨56, true, (21219/62500)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 124, [65, 27, 38], ⟨289, true, (27821/62500)⟩⟩, ⟨.polynomial 65, [64, 103, 42], ⟨345, true, (410227/1000000)⟩⟩, ⟨.polynomial 103, [65, 28, 48], ⟨134, true, (24443/50000)⟩⟩, ⟨.polynomial 125, [66, 51, 48], ⟨347, true, (374863/1000000)⟩⟩, ⟨.polynomial 66, [67, 29, 44], ⟨349, true, (118969/250000)⟩⟩, ⟨.polynomial 4, [107, 54, 64], ⟨358, true, (396621/1000000)⟩⟩, ⟨.polynomial 67, [32, 55, 66], ⟨138, true, (212973/500000)⟩⟩, ⟨.polynomial 68, [55, 56, 43], ⟨378, true, (70313/200000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (70313/200000)⟩, ⟨138, true, (212973/500000)⟩, ⟨358, true, (396621/1000000)⟩, ⟨349, true, (118969/250000)⟩, ⟨347, true, (374863/1000000)⟩, ⟨134, true, (24443/50000)⟩, ⟨345, true, (410227/1000000)⟩, ⟨289, true, (27821/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 69, [57, 33, 46], ⟨389, true, (421717/1000000)⟩⟩, ⟨.polynomial 104, [41, 109, 107], ⟨145, true, (148369/500000)⟩⟩, ⟨.polynomial 70, [108, 106, 24], ⟨156, true, (63829/200000)⟩⟩, ⟨.polynomial 105, [109, 42, 75], ⟨158, true, (349021/1000000)⟩⟩, ⟨.polynomial 71, [108, 107, 51], ⟨569, true, (146419/500000)⟩⟩, ⟨.polynomial 72, [44, 108, 107], ⟨589, true, (3043/10000)⟩⟩, ⟨.polynomial 126, [26, 126, 130, 66, 104], ⟨15, true, (11987/125000)⟩⟩, ⟨.polynomial 106, [132, 122, 28, 124, 106], ⟨234, true, (24487/250000)⟩⟩]
def state45 : List Endpoint := [⟨234, true, (24487/250000)⟩, ⟨15, true, (11987/125000)⟩, ⟨589, true, (3043/10000)⟩, ⟨569, true, (146419/500000)⟩, ⟨158, true, (349021/1000000)⟩, ⟨156, true, (63829/200000)⟩, ⟨145, true, (148369/500000)⟩, ⟨389, true, (421717/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 127, [133, 15, 69, 125, 107], ⟨239, true, (12309/125000)⟩⟩, ⟨.polynomial 5, [134, 119, 132, 127, 59], ⟨235, true, (154557/1000000)⟩⟩, ⟨.polynomial 75, [133, 67, 27, 120, 98], ⟨36, true, (23813/125000)⟩⟩, ⟨.polynomial 76, [122, 68, 121, 12, 99], ⟨136, true, (191973/1000000)⟩⟩, ⟨.polynomial 128, [28, 119, 86, 121, 75], ⟨48, true, (147093/1000000)⟩⟩, ⟨.polynomial 129, [5, 122, 26, 125, 103], ⟨248, true, (95003/1000000)⟩⟩, ⟨.polynomial 130, [7, 9, 29, 119, 56], ⟨59, true, (64579/500000)⟩⟩, ⟨.polynomial 131, [21, 121, 85, 13, 73], ⟨457, true, (113867/1000000)⟩⟩]
def state46 : List Endpoint := [⟨457, true, (113867/1000000)⟩, ⟨59, true, (64579/500000)⟩, ⟨248, true, (95003/1000000)⟩, ⟨48, true, (147093/1000000)⟩, ⟨136, true, (191973/1000000)⟩, ⟨36, true, (23813/125000)⟩, ⟨235, true, (154557/1000000)⟩, ⟨239, true, (12309/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨457, true, (113867/1000000)⟩, ⟨59, true, (64579/500000)⟩, ⟨248, true, (95003/1000000)⟩, ⟨48, true, (147093/1000000)⟩, ⟨136, true, (191973/1000000)⟩, ⟨36, true, (23813/125000)⟩, ⟨235, true, (154557/1000000)⟩, ⟨239, true, (12309/125000)⟩, ⟨234, true, (24487/250000)⟩, ⟨15, true, (11987/125000)⟩, ⟨589, true, (3043/10000)⟩, ⟨569, true, (146419/500000)⟩, ⟨158, true, (349021/1000000)⟩, ⟨156, true, (63829/200000)⟩, ⟨145, true, (148369/500000)⟩, ⟨389, true, (421717/1000000)⟩, ⟨378, true, (70313/200000)⟩, ⟨138, true, (212973/500000)⟩, ⟨358, true, (396621/1000000)⟩, ⟨349, true, (118969/250000)⟩, ⟨347, true, (374863/1000000)⟩, ⟨134, true, (24443/50000)⟩, ⟨345, true, (410227/1000000)⟩, ⟨128, true, (427827/1000000)⟩, ⟨125, true, (373703/1000000)⟩, ⟨249, true, (507233/1000000)⟩, ⟨247, true, (397287/1000000)⟩, ⟨124, true, (498679/1000000)⟩, ⟨58, true, (385281/1000000)⟩, ⟨56, true, (21219/62500)⟩, ⟨38, true, (104883/250000)⟩, ⟨34, true, (118563/250000)⟩, ⟨28, true, (214017/500000)⟩, ⟨25, true, (410781/1000000)⟩, ⟨17, true, (97017/1000000)⟩, ⟨37, true, (250001/1000000)⟩, ⟨27, true, (224781/1000000)⟩, ⟨179, false, (4371/12500)⟩, ⟨167, false, (6897/25000)⟩, ⟨478, true, (6277/62500)⟩, ⟨237, true, (27543/250000)⟩, ⟨568, false, (307471/1000000)⟩, ⟨269, true, (212777/1000000)⟩, ⟨126, true, (55207/250000)⟩, ⟨26, true, (226131/1000000)⟩, ⟨137, false, (203273/500000)⟩, ⟨156, false, (11547/25000)⟩, ⟨267, true, (18563/125000)⟩, ⟨179, true, (97181/1000000)⟩, ⟨689, true, (1929/15625)⟩, ⟨469, true, (12591/62500)⟩, ⟨456, true, (203987/1000000)⟩, ⟨378, false, (491101/1000000)⟩, ⟨146, true, (184851/1000000)⟩, ⟨678, false, (60479/250000)⟩, ⟨368, true, (137081/1000000)⟩, ⟨135, false, (601973/1000000)⟩, ⟨134, false, (355287/500000)⟩, ⟨29, true, (141679/1000000)⟩, ⟨158, false, (175199/250000)⟩, ⟨258, true, (107053/250000)⟩, ⟨89, true, (22893/100000)⟩, ⟨357, true, (102427/1000000)⟩, ⟨178, true, (137721/1000000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨139, true, (98967/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 48, 51, 52, 54, 57, 58, 59, 61, 62, 64, 65, 67, 70, 71, 73, 74, 75, 77, 78, 81, 85, 86, 88, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 108, [62, 12, 18, 91, 56], ⟨578, true, (120661/1000000)⟩⟩, ⟨.polynomial 109, [107, 94, 35, 22, 46], ⟨14, true, (68967/500000)⟩⟩, ⟨.polynomial 110, [108, 65, 36, 19, 47], ⟨18, true, (133151/1000000)⟩⟩, ⟨.polynomial 79, [24, 51, 70, 96, 48], ⟨149, true, (17437/125000)⟩⟩, ⟨.polynomial 80, [21, 52, 71, 67, 49], ⟨189, true, (8459/62500)⟩⟩, ⟨.polynomial 81, [100, 54, 60, 16, 46], ⟨369, true, (83949/500000)⟩⟩, ⟨.polynomial 112, [3, 61, 109, 23, 87], ⟨168, true, (20509/200000)⟩⟩, ⟨.polynomial 113, [110, 22, 68, 62, 88], ⟨689, true, (31279/250000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (31279/250000)⟩, ⟨168, true, (20509/200000)⟩, ⟨369, true, (83949/500000)⟩, ⟨189, true, (8459/62500)⟩, ⟨149, true, (17437/125000)⟩, ⟨18, true, (133151/1000000)⟩, ⟨14, true, (68967/500000)⟩, ⟨578, true, (120661/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 132, [102, 1, 100, 20, 49], ⟨148, true, (17073/125000)⟩⟩, ⟨.polynomial 82, [103, 1, 101, 19, 50], ⟨489, true, (32471/250000)⟩⟩, ⟨.polynomial 133, [55, 90, 31, 115, 103, 117, 30], ⟨15, false, (102177/200000)⟩⟩, ⟨.polynomial 17, [17, 114, 106, 43, 113, 39, 92], ⟨256, true, (79757/500000)⟩⟩, ⟨.polynomial 134, [106, 114, 30, 112, 109, 0, 87], ⟨268, true, (112597/1000000)⟩⟩, ⟨.polynomial 25, [11, 75, 106, 120, 47, 35, 69], ⟨47, true, (2516/15625)⟩⟩, ⟨.polynomial 26, [106, 121, 117, 36, 17, 109, 87], ⟨46, true, (88211/500000)⟩⟩, ⟨.polynomial 85, [102, 111, 10, 77, 63, 33, 87], ⟨178, true, (144611/1000000)⟩⟩]
def state48 : List Endpoint := [⟨178, true, (144611/1000000)⟩, ⟨46, true, (88211/500000)⟩, ⟨47, true, (2516/15625)⟩, ⟨268, true, (112597/1000000)⟩, ⟨256, true, (79757/500000)⟩, ⟨15, false, (102177/200000)⟩, ⟨489, true, (32471/250000)⟩, ⟨148, true, (17073/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 86, [125, 108, 117, 1, 46, 116, 100], ⟨346, true, (28903/250000)⟩⟩, ⟨.polynomial 31, [33, 107, 104, 113, 32, 108, 76], ⟨379, true, (164173/1000000)⟩⟩, ⟨.polynomial 87, [127, 17, 119, 123, 48, 117, 102], ⟨357, true, (21251/200000)⟩⟩, ⟨.polynomial 88, [50, 67, 38, 53, 85, 112, 64], ⟨49, true, (264391/1000000)⟩⟩, ⟨.polynomial 89, [50, 68, 35, 54, 86, 4, 65], ⟨89, true, (259177/1000000)⟩⟩, ⟨.polynomial 115, [48, 124, 19, 8, 129, 113, 107], ⟨168, true, (52183/500000)⟩⟩, ⟨.polynomial 90, [47, 125, 2, 9, 80, 114, 108], ⟨689, true, (1333/10000)⟩⟩, ⟨.polynomial 91, [45, 1, 37, 78, 119, 115, 80], ⟨568, true, (44551/250000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (44551/250000)⟩, ⟨689, true, (1333/10000)⟩, ⟨168, true, (52183/500000)⟩, ⟨89, true, (259177/1000000)⟩, ⟨49, true, (264391/1000000)⟩, ⟨357, true, (21251/200000)⟩, ⟨379, true, (164173/1000000)⟩, ⟨346, true, (28903/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 116, [55, 111, 4, 40, 90, 63, 98], ⟨78, true, (193357/1000000)⟩⟩, ⟨.polynomial 92, [132, 73, 34, 7, 131, 113, 81], ⟨79, true, (115173/1000000)⟩⟩, ⟨.polynomial 34, [50, 113, 49, 114, 86, 74, 85], ⟨279, true, (165749/1000000)⟩⟩, ⟨.polynomial 93, [123, 114, 44, 115, 45, 75, 86], ⟨379, true, (173079/1000000)⟩⟩, ⟨.polynomial 36, [72, 112, 15], ⟨68, false, (107737/500000)⟩⟩, ⟨.polynomial 36, [73, 132, 16], ⟨28, true, (26983/62500)⟩⟩, ⟨.polynomial 37, [35, 133, 85], ⟨38, true, (84117/200000)⟩⟩, ⟨.polynomial 38, [17, 136, 31], ⟨45, true, (367891/1000000)⟩⟩]
def state50 : List Endpoint := [⟨45, true, (367891/1000000)⟩, ⟨38, true, (84117/200000)⟩, ⟨28, true, (26983/62500)⟩, ⟨68, false, (107737/500000)⟩, ⟨379, true, (173079/1000000)⟩, ⟨279, true, (165749/1000000)⟩, ⟨79, true, (115173/1000000)⟩, ⟨78, true, (193357/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨45, true, (367891/1000000)⟩, ⟨38, true, (84117/200000)⟩, ⟨28, true, (26983/62500)⟩, ⟨68, false, (107737/500000)⟩, ⟨379, true, (173079/1000000)⟩, ⟨279, true, (165749/1000000)⟩, ⟨79, true, (115173/1000000)⟩, ⟨78, true, (193357/1000000)⟩, ⟨568, true, (44551/250000)⟩, ⟨689, true, (1333/10000)⟩, ⟨168, true, (52183/500000)⟩, ⟨89, true, (259177/1000000)⟩, ⟨49, true, (264391/1000000)⟩, ⟨357, true, (21251/200000)⟩, ⟨346, true, (28903/250000)⟩, ⟨178, true, (144611/1000000)⟩, ⟨46, true, (88211/500000)⟩, ⟨47, true, (2516/15625)⟩, ⟨268, true, (112597/1000000)⟩, ⟨256, true, (79757/500000)⟩, ⟨15, false, (102177/200000)⟩, ⟨489, true, (32471/250000)⟩, ⟨148, true, (17073/125000)⟩, ⟨369, true, (83949/500000)⟩, ⟨189, true, (8459/62500)⟩, ⟨149, true, (17437/125000)⟩, ⟨18, true, (133151/1000000)⟩, ⟨14, true, (68967/500000)⟩, ⟨578, true, (120661/1000000)⟩, ⟨457, true, (113867/1000000)⟩, ⟨59, true, (64579/500000)⟩, ⟨248, true, (95003/1000000)⟩, ⟨48, true, (147093/1000000)⟩, ⟨136, true, (191973/1000000)⟩, ⟨36, true, (23813/125000)⟩, ⟨235, true, (154557/1000000)⟩, ⟨239, true, (12309/125000)⟩, ⟨234, true, (24487/250000)⟩, ⟨15, true, (11987/125000)⟩, ⟨156, true, (63829/200000)⟩, ⟨125, true, (373703/1000000)⟩, ⟨247, true, (397287/1000000)⟩, ⟨124, true, (498679/1000000)⟩, ⟨56, true, (21219/62500)⟩, ⟨25, true, (410781/1000000)⟩, ⟨17, true, (97017/1000000)⟩, ⟨37, true, (250001/1000000)⟩, ⟨27, true, (224781/1000000)⟩, ⟨179, false, (4371/12500)⟩, ⟨167, false, (6897/25000)⟩, ⟨237, true, (27543/250000)⟩, ⟨568, false, (307471/1000000)⟩, ⟨269, true, (212777/1000000)⟩, ⟨126, true, (55207/250000)⟩, ⟨26, true, (226131/1000000)⟩, ⟨156, false, (11547/25000)⟩, ⟨267, true, (18563/125000)⟩, ⟨469, true, (12591/62500)⟩, ⟨456, true, (203987/1000000)⟩, ⟨378, false, (491101/1000000)⟩, ⟨146, true, (184851/1000000)⟩, ⟨678, false, (60479/250000)⟩, ⟨368, true, (137081/1000000)⟩, ⟨247, false, (593163/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 56, 58, 59, 61, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 82, 83, 84, 85, 86, 87, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 139, 140, 141] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [19, 18, 8], ⟨258, true, (90063/200000)⟩⟩, ⟨.polynomial 42, [98, 6, 87], ⟨259, true, (351749/1000000)⟩⟩, ⟨.polynomial 43, [55, 20, 12], ⟨128, true, (437791/1000000)⟩⟩, ⟨.polynomial 44, [21, 55, 12], ⟨289, true, (229337/500000)⟩⟩, ⟨.polynomial 45, [18, 97, 62], ⟨345, true, (412599/1000000)⟩⟩, ⟨.polynomial 45, [78, 19, 98], ⟨456, false, (327543/1000000)⟩⟩, ⟨.polynomial 97, [20, 39, 66], ⟨134, true, (123109/250000)⟩⟩, ⟨.polynomial 117, [21, 30, 64], ⟨349, true, (242483/500000)⟩⟩]
def state51 : List Endpoint := [⟨349, true, (242483/500000)⟩, ⟨134, true, (123109/250000)⟩, ⟨456, false, (327543/1000000)⟩, ⟨345, true, (412599/1000000)⟩, ⟨289, true, (229337/500000)⟩, ⟨128, true, (437791/1000000)⟩, ⟨259, true, (351749/1000000)⟩, ⟨258, true, (90063/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 46, [101, 70, 16], ⟨358, true, (81657/200000)⟩⟩, ⟨.polynomial 47, [22, 13, 95], ⟨359, true, (186167/500000)⟩⟩, ⟨.polynomial 48, [43, 72, 20], ⟨138, true, (21671/50000)⟩⟩, ⟨.polynomial 49, [73, 34, 20], ⟨389, true, (438279/1000000)⟩⟩, ⟨.polynomial 98, [41, 103, 101], ⟨145, true, (299867/1000000)⟩⟩, ⟨.polynomial 119, [102, 41, 28], ⟨158, true, (5598/15625)⟩⟩, ⟨.polynomial 50, [58, 88], ⟨29, true, (73443/500000)⟩⟩, ⟨.polynomial 135, [70, 66], ⟨158, false, (165089/250000)⟩⟩]
def state52 : List Endpoint := [⟨158, false, (165089/250000)⟩, ⟨29, true, (73443/500000)⟩, ⟨158, true, (5598/15625)⟩, ⟨145, true, (299867/1000000)⟩, ⟨389, true, (438279/1000000)⟩, ⟨138, true, (21671/50000)⟩, ⟨359, true, (186167/500000)⟩, ⟨358, true, (81657/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 136, [65, 77], ⟨178, false, (180663/500000)⟩⟩, ⟨.polynomial 120, [6, 76], ⟨137, true, (28169/125000)⟩⟩, ⟨.polynomial 121, [67, 66], ⟨169, false, (83831/200000)⟩⟩, ⟨.polynomial 122, [56], ⟨123, true, (24487/250000)⟩⟩, ⟨.polynomial 137, [58], ⟨13, true, (11987/125000)⟩⟩, ⟨.polynomial 54, [8], ⟨134, false, (700133/1000000)⟩⟩, ⟨.polynomial 54, [15], ⟨145, false, (126891/250000)⟩⟩, ⟨.polynomial 55, [18], ⟨135, false, (587401/1000000)⟩⟩]
def state53 : List Endpoint := [⟨135, false, (587401/1000000)⟩, ⟨145, false, (126891/250000)⟩, ⟨134, false, (700133/1000000)⟩, ⟨13, true, (11987/125000)⟩, ⟨123, true, (24487/250000)⟩, ⟨169, false, (83831/200000)⟩, ⟨137, true, (28169/125000)⟩, ⟨178, false, (180663/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [108, 122, 40, 78, 25, 123, 119], ⟨368, true, (138063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [108, 122, 128, 72, 59, 125, 118], ⟨367, true, (26603/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [109, 123, 129, 73, 58, 57, 118], ⟨478, true, (25179/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 6,8, true⟩, [110, 124, 130, 74, 30, 45, 78], ⟨678, false, (23703/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [110, 46, 129, 82, 55, 70, 50], ⟨146, true, (197621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [111, 47, 130, 83, 46, 70, 2], ⟨467, true, (10171/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [112, 48, 131, 84, 132, 126, 54], ⟨169, true, (110277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [111, 44, 134, 77, 110, 102], ⟨378, false, (490989/1000000)⟩⟩]
def state54 : List Endpoint := [⟨378, false, (490989/1000000)⟩, ⟨169, true, (110277/1000000)⟩, ⟨467, true, (10171/62500)⟩, ⟨146, true, (197621/1000000)⟩, ⟨678, false, (23703/100000)⟩, ⟨478, true, (25179/250000)⟩, ⟨367, true, (26603/250000)⟩, ⟨368, true, (138063/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [111, 7, 133, 66, 111], ⟨36, false, (333227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [112, 8, 134, 67, 33, 28, 125], ⟨456, true, (212929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [113, 9, 135, 68, 46, 26, 55], ⟨469, true, (110657/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [114, 10, 136, 69, 80, 17, 50], ⟨167, true, (26847/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [115, 11, 137, 70, 42, 40, 121], ⟨679, true, (55811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [116, 12, 138, 71, 48, 25], ⟨689, true, (33911/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [116, 67, 141, 55, 140, 63, 126], ⟨179, true, (49639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [102, 9, 95, 137, 144, 66, 84], ⟨16, true, (104879/1000000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (104879/1000000)⟩, ⟨179, true, (49639/500000)⟩, ⟨689, true, (33911/250000)⟩, ⟨679, true, (55811/500000)⟩, ⟨167, true, (26847/200000)⟩, ⟨469, true, (110657/500000)⟩, ⟨456, true, (212929/1000000)⟩, ⟨36, false, (333227/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨16, true, (104879/1000000)⟩, ⟨179, true, (49639/500000)⟩, ⟨689, true, (33911/250000)⟩, ⟨679, true, (55811/500000)⟩, ⟨167, true, (26847/200000)⟩, ⟨469, true, (110657/500000)⟩, ⟨456, true, (212929/1000000)⟩, ⟨36, false, (333227/1000000)⟩, ⟨378, false, (490989/1000000)⟩, ⟨169, true, (110277/1000000)⟩, ⟨467, true, (10171/62500)⟩, ⟨146, true, (197621/1000000)⟩, ⟨678, false, (23703/100000)⟩, ⟨367, true, (26603/250000)⟩, ⟨368, true, (138063/1000000)⟩, ⟨135, false, (587401/1000000)⟩, ⟨145, false, (126891/250000)⟩, ⟨134, false, (700133/1000000)⟩, ⟨13, true, (11987/125000)⟩, ⟨123, true, (24487/250000)⟩, ⟨169, false, (83831/200000)⟩, ⟨137, true, (28169/125000)⟩, ⟨178, false, (180663/500000)⟩, ⟨158, false, (165089/250000)⟩, ⟨29, true, (73443/500000)⟩, ⟨158, true, (5598/15625)⟩, ⟨145, true, (299867/1000000)⟩, ⟨389, true, (438279/1000000)⟩, ⟨138, true, (21671/50000)⟩, ⟨359, true, (186167/500000)⟩, ⟨358, true, (81657/200000)⟩, ⟨456, false, (327543/1000000)⟩, ⟨345, true, (412599/1000000)⟩, ⟨289, true, (229337/500000)⟩, ⟨128, true, (437791/1000000)⟩, ⟨259, true, (351749/1000000)⟩, ⟨258, true, (90063/200000)⟩, ⟨38, true, (84117/200000)⟩, ⟨28, true, (26983/62500)⟩, ⟨78, true, (193357/1000000)⟩, ⟨568, true, (44551/250000)⟩, ⟨168, true, (52183/500000)⟩, ⟨89, true, (259177/1000000)⟩, ⟨357, true, (21251/200000)⟩, ⟨346, true, (28903/250000)⟩, ⟨178, true, (144611/1000000)⟩, ⟨46, true, (88211/500000)⟩, ⟨47, true, (2516/15625)⟩, ⟨268, true, (112597/1000000)⟩, ⟨256, true, (79757/500000)⟩, ⟨15, false, (102177/200000)⟩, ⟨18, true, (133151/1000000)⟩, ⟨59, true, (64579/500000)⟩, ⟨248, true, (95003/1000000)⟩, ⟨235, true, (154557/1000000)⟩, ⟨239, true, (12309/125000)⟩, ⟨15, true, (11987/125000)⟩, ⟨156, true, (63829/200000)⟩, ⟨125, true, (373703/1000000)⟩, ⟨247, true, (397287/1000000)⟩, ⟨56, true, (21219/62500)⟩, ⟨25, true, (410781/1000000)⟩, ⟨237, true, (27543/250000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 41, 42, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 66, 70, 71, 75, 76, 78, 79, 80, 81, 83, 84, 90, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [72, 6, 92, 44, 62, 59, 96], ⟨267, true, (763/5000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [73, 7, 93, 45, 16, 17], ⟨156, false, (446891/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [17, 90, 23, 45, 74, 19], ⟨347, false, (65797/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [18, 91, 24, 46, 18], ⟨137, false, (194073/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [19, 92, 25, 47, 36, 30], ⟨457, true, (119567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [20, 93, 26, 48, 35, 30], ⟨578, true, (129449/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [76, 46, 20, 98, 111, 67, 44], ⟨26, true, (233219/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [77, 47, 21, 99, 110, 44], ⟨36, true, (191531/1000000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (191531/1000000)⟩, ⟨26, true, (233219/1000000)⟩, ⟨578, true, (129449/1000000)⟩, ⟨457, true, (119567/1000000)⟩, ⟨137, false, (194073/500000)⟩, ⟨347, false, (65797/125000)⟩, ⟨156, false, (446891/1000000)⟩, ⟨267, true, (763/5000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [78, 48, 22, 100, 27, 66, 42], ⟨126, true, (227567/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [79, 49, 23, 101, 64, 44, 42], ⟨269, true, (2823/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [80, 50, 24, 102, 103, 38], ⟨136, true, (97057/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [81, 51, 25, 103, 40, 38], ⟨369, true, (85727/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [82, 52, 26, 104, 82], ⟨568, false, (306489/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 1,7, false⟩, [83, 53, 27, 105, 9, 101, 35], ⟨167, false, (259931/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 102, 104, 9, 60, 74, 14], ⟨67, true, (160977/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [13, 19, 101, 103, 69, 34, 114], ⟨237, true, (112519/1000000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (112519/1000000)⟩, ⟨67, true, (160977/1000000)⟩, ⟨167, false, (259931/1000000)⟩, ⟨568, false, (306489/1000000)⟩, ⟨369, true, (85727/500000)⟩, ⟨136, true, (97057/500000)⟩, ⟨269, true, (2823/12500)⟩, ⟨126, true, (227567/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 1,9, false⟩, [14, 20, 102, 104, 82, 36], ⟨179, false, (39771/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [82, 101, 102, 11, 78, 55, 41], ⟨27, true, (11659/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [83, 102, 103, 12, 121, 55, 82], ⟨37, true, (62781/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [84, 103, 104, 13, 75, 70, 120], ⟨17, true, (99769/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [85, 104, 105, 14, 78, 54, 115], ⟨127, true, (38273/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [86, 105, 106, 15, 78, 62, 30], ⟨167, true, (34859/250000)⟩⟩, ⟨.polynomial 0, [15, 68, 119], ⟨24, true, (502641/1000000)⟩⟩, ⟨.polynomial 56, [5, 125, 119], ⟨25, true, (20959/50000)⟩⟩]
def state58 : List Endpoint := [⟨25, true, (20959/50000)⟩, ⟨24, true, (502641/1000000)⟩, ⟨167, true, (34859/250000)⟩, ⟨127, true, (38273/200000)⟩, ⟨17, true, (99769/1000000)⟩, ⟨37, true, (62781/250000)⟩, ⟨27, true, (11659/50000)⟩, ⟨179, false, (39771/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 1, [17, 124, 72], ⟨28, true, (13713/31250)⟩⟩, ⟨.polynomial 57, [17, 71, 69], ⟨34, true, (96713/200000)⟩⟩, ⟨.polynomial 2, [18, 126, 40], ⟨38, true, (211297/500000)⟩⟩, ⟨.polynomial 102, [74, 129, 22], ⟨45, true, (373591/1000000)⟩⟩, ⟨.polynomial 58, [130, 13, 114], ⟨56, true, (346977/1000000)⟩⟩, ⟨.polynomial 123, [131, 68, 23], ⟨58, true, (207903/500000)⟩⟩, ⟨.polynomial 59, [127, 79, 36], ⟨245, true, (465443/1000000)⟩⟩, ⟨.polynomial 60, [128, 22, 42], ⟨124, true, (129547/250000)⟩⟩]
def state59 : List Endpoint := [⟨124, true, (129547/250000)⟩, ⟨245, true, (465443/1000000)⟩, ⟨58, true, (207903/500000)⟩, ⟨56, true, (346977/1000000)⟩, ⟨45, true, (373591/1000000)⟩, ⟨38, true, (211297/500000)⟩, ⟨34, true, (96713/200000)⟩, ⟨28, true, (13713/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨124, true, (129547/250000)⟩, ⟨245, true, (465443/1000000)⟩, ⟨58, true, (207903/500000)⟩, ⟨56, true, (346977/1000000)⟩, ⟨45, true, (373591/1000000)⟩, ⟨38, true, (211297/500000)⟩, ⟨34, true, (96713/200000)⟩, ⟨28, true, (13713/31250)⟩, ⟨25, true, (20959/50000)⟩, ⟨24, true, (502641/1000000)⟩, ⟨167, true, (34859/250000)⟩, ⟨127, true, (38273/200000)⟩, ⟨17, true, (99769/1000000)⟩, ⟨37, true, (62781/250000)⟩, ⟨27, true, (11659/50000)⟩, ⟨179, false, (39771/125000)⟩, ⟨237, true, (112519/1000000)⟩, ⟨167, false, (259931/1000000)⟩, ⟨568, false, (306489/1000000)⟩, ⟨369, true, (85727/500000)⟩, ⟨136, true, (97057/500000)⟩, ⟨269, true, (2823/12500)⟩, ⟨126, true, (227567/1000000)⟩, ⟨26, true, (233219/1000000)⟩, ⟨578, true, (129449/1000000)⟩, ⟨457, true, (119567/1000000)⟩, ⟨137, false, (194073/500000)⟩, ⟨347, false, (65797/125000)⟩, ⟨156, false, (446891/1000000)⟩, ⟨267, true, (763/5000)⟩, ⟨16, true, (104879/1000000)⟩, ⟨179, true, (49639/500000)⟩, ⟨689, true, (33911/250000)⟩, ⟨679, true, (55811/500000)⟩, ⟨469, true, (110657/500000)⟩, ⟨456, true, (212929/1000000)⟩, ⟨36, false, (333227/1000000)⟩, ⟨378, false, (490989/1000000)⟩, ⟨467, true, (10171/62500)⟩, ⟨146, true, (197621/1000000)⟩, ⟨678, false, (23703/100000)⟩, ⟨367, true, (26603/250000)⟩, ⟨368, true, (138063/1000000)⟩, ⟨135, false, (587401/1000000)⟩, ⟨134, false, (700133/1000000)⟩, ⟨13, true, (11987/125000)⟩, ⟨158, false, (165089/250000)⟩, ⟨29, true, (73443/500000)⟩, ⟨456, false, (327543/1000000)⟩, ⟨258, true, (90063/200000)⟩, ⟨568, true, (44551/250000)⟩, ⟨168, true, (52183/500000)⟩, ⟨89, true, (259177/1000000)⟩, ⟨357, true, (21251/200000)⟩, ⟨346, true, (28903/250000)⟩, ⟨178, true, (144611/1000000)⟩, ⟨46, true, (88211/500000)⟩, ⟨268, true, (112597/1000000)⟩, ⟨15, false, (102177/200000)⟩, ⟨59, true, (64579/500000)⟩, ⟨248, true, (95003/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨29, false, (4037482421/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 55, 56, 63, 68, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 85, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 61, [94, 29, 38], ⟨247, true, (25521/62500)⟩⟩, ⟨.polynomial 62, [95, 22, 35], ⟨249, true, (270077/500000)⟩⟩, ⟨.polynomial 63, [95, 13, 88], ⟨125, true, (75473/200000)⟩⟩, ⟨.polynomial 3, [25, 60, 54], ⟨128, true, (44453/100000)⟩⟩, ⟨.polynomial 124, [61, 25, 36], ⟨289, true, (474081/1000000)⟩⟩, ⟨.polynomial 65, [59, 95, 40], ⟨345, true, (421541/1000000)⟩⟩, ⟨.polynomial 103, [60, 26, 45], ⟨134, true, (507347/1000000)⟩⟩, ⟨.polynomial 125, [61, 48, 45], ⟨347, true, (9619/25000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (9619/25000)⟩, ⟨134, true, (507347/1000000)⟩, ⟨345, true, (421541/1000000)⟩, ⟨289, true, (474081/1000000)⟩, ⟨128, true, (44453/100000)⟩, ⟨125, true, (75473/200000)⟩, ⟨249, true, (270077/500000)⟩, ⟨247, true, (25521/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [62, 27, 42], ⟨349, true, (25419/50000)⟩⟩, ⟨.polynomial 4, [99, 51, 59], ⟨358, true, (409267/1000000)⟩⟩, ⟨.polynomial 67, [30, 52, 61], ⟨138, true, (436543/1000000)⟩⟩, ⟨.polynomial 69, [53, 30, 43], ⟨389, true, (445161/1000000)⟩⟩, ⟨.polynomial 104, [37, 100, 98], ⟨145, true, (305567/1000000)⟩⟩, ⟨.polynomial 70, [99, 97, 23], ⟨156, true, (81359/250000)⟩⟩, ⟨.polynomial 105, [100, 38, 69], ⟨158, true, (18353/50000)⟩⟩, ⟨.polynomial 71, [99, 98, 48], ⟨569, true, (148811/500000)⟩⟩]
def state61 : List Endpoint := [⟨569, true, (148811/500000)⟩, ⟨158, true, (18353/50000)⟩, ⟨156, true, (81359/250000)⟩, ⟨145, true, (305567/1000000)⟩, ⟨389, true, (445161/1000000)⟩, ⟨138, true, (436543/1000000)⟩, ⟨358, true, (409267/1000000)⟩, ⟨349, true, (25419/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [40, 99, 98], ⟨589, true, (315449/1000000)⟩⟩, ⟨.polynomial 126, [25, 115, 118, 76, 95], ⟨15, true, (3947/40000)⟩⟩, ⟨.polynomial 106, [120, 78, 27, 113, 97], ⟨234, true, (10029/100000)⟩⟩, ⟨.polynomial 127, [121, 14, 66, 114, 98], ⟨239, true, (104203/1000000)⟩⟩, ⟨.polynomial 5, [122, 110, 120, 116, 56], ⟨235, true, (38753/250000)⟩⟩, ⟨.polynomial 75, [121, 63, 26, 111, 89], ⟨36, true, (95939/500000)⟩⟩, ⟨.polynomial 76, [113, 64, 112, 11, 90], ⟨136, true, (97327/500000)⟩⟩, ⟨.polynomial 128, [27, 110, 79, 112, 71], ⟨48, true, (78083/500000)⟩⟩]
def state62 : List Endpoint := [⟨48, true, (78083/500000)⟩, ⟨136, true, (97327/500000)⟩, ⟨36, true, (95939/500000)⟩, ⟨235, true, (38753/250000)⟩, ⟨239, true, (104203/1000000)⟩, ⟨234, true, (10029/100000)⟩, ⟨15, true, (3947/40000)⟩, ⟨589, true, (315449/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 129, [5, 113, 25, 116, 94], ⟨248, true, (9813/100000)⟩⟩, ⟨.polynomial 131, [19, 111, 78, 12, 68], ⟨457, true, (61007/500000)⟩⟩, ⟨.polynomial 108, [79, 11, 16, 112, 69], ⟨578, true, (65597/500000)⟩⟩, ⟨.polynomial 109, [72, 115, 39, 20, 53], ⟨14, true, (30677/200000)⟩⟩, ⟨.polynomial 11, [73, 113, 126, 119, 86], ⟨139, true, (101891/1000000)⟩⟩, ⟨.polynomial 110, [74, 84, 41, 18, 55], ⟨18, true, (4623/31250)⟩⟩, ⟨.polynomial 79, [23, 61, 1, 118, 56], ⟨149, true, (154179/1000000)⟩⟩, ⟨.polynomial 80, [20, 62, 2, 86, 57], ⟨189, true, (74809/500000)⟩⟩]
def state63 : List Endpoint := [⟨189, true, (74809/500000)⟩, ⟨149, true, (154179/1000000)⟩, ⟨18, true, (4623/31250)⟩, ⟨139, true, (101891/1000000)⟩, ⟨14, true, (30677/200000)⟩, ⟨578, true, (65597/500000)⟩, ⟨457, true, (61007/500000)⟩, ⟨248, true, (9813/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 81, [122, 64, 74, 16, 50], ⟨369, true, (43807/250000)⟩⟩, ⟨.polynomial 112, [3, 75, 130, 22, 109], ⟨168, true, (108141/1000000)⟩⟩, ⟨.polynomial 113, [131, 22, 86, 76, 110], ⟨689, true, (68389/500000)⟩⟩, ⟨.polynomial 132, [124, 1, 122, 20, 53], ⟨148, true, (144193/1000000)⟩⟩, ⟨.polynomial 82, [125, 1, 123, 19, 54], ⟨489, true, (68611/500000)⟩⟩, ⟨.polynomial 138, [84, 6, 135, 35, 111], ⟨129, true, (47737/500000)⟩⟩, ⟨.polynomial 133, [64, 113, 31, 137, 126, 138, 30], ⟨15, false, (460341/1000000)⟩⟩, ⟨.polynomial 17, [18, 136, 129, 46, 135, 41, 115], ⟨256, true, (41599/250000)⟩⟩]
def state64 : List Endpoint := [⟨256, true, (41599/250000)⟩, ⟨15, false, (460341/1000000)⟩, ⟨129, true, (47737/500000)⟩, ⟨489, true, (68611/500000)⟩, ⟨148, true, (144193/1000000)⟩, ⟨689, true, (68389/500000)⟩, ⟨168, true, (108141/1000000)⟩, ⟨369, true, (43807/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨256, true, (41599/250000)⟩, ⟨15, false, (460341/1000000)⟩, ⟨129, true, (47737/500000)⟩, ⟨489, true, (68611/500000)⟩, ⟨148, true, (144193/1000000)⟩, ⟨369, true, (43807/250000)⟩, ⟨189, true, (74809/500000)⟩, ⟨149, true, (154179/1000000)⟩, ⟨18, true, (4623/31250)⟩, ⟨14, true, (30677/200000)⟩, ⟨578, true, (65597/500000)⟩, ⟨457, true, (61007/500000)⟩, ⟨248, true, (9813/100000)⟩, ⟨48, true, (78083/500000)⟩, ⟨136, true, (97327/500000)⟩, ⟨36, true, (95939/500000)⟩, ⟨235, true, (38753/250000)⟩, ⟨239, true, (104203/1000000)⟩, ⟨234, true, (10029/100000)⟩, ⟨15, true, (3947/40000)⟩, ⟨156, true, (81359/250000)⟩, ⟨145, true, (305567/1000000)⟩, ⟨389, true, (445161/1000000)⟩, ⟨138, true, (436543/1000000)⟩, ⟨358, true, (409267/1000000)⟩, ⟨349, true, (25419/50000)⟩, ⟨345, true, (421541/1000000)⟩, ⟨128, true, (44453/100000)⟩, ⟨125, true, (75473/200000)⟩, ⟨249, true, (270077/500000)⟩, ⟨247, true, (25521/62500)⟩, ⟨124, true, (129547/250000)⟩, ⟨245, true, (465443/1000000)⟩, ⟨56, true, (346977/1000000)⟩, ⟨38, true, (211297/500000)⟩, ⟨34, true, (96713/200000)⟩, ⟨25, true, (20959/50000)⟩, ⟨24, true, (502641/1000000)⟩, ⟨167, true, (34859/250000)⟩, ⟨17, true, (99769/1000000)⟩, ⟨37, true, (62781/250000)⟩, ⟨27, true, (11659/50000)⟩, ⟨179, false, (39771/125000)⟩, ⟨237, true, (112519/1000000)⟩, ⟨167, false, (259931/1000000)⟩, ⟨568, false, (306489/1000000)⟩, ⟨269, true, (2823/12500)⟩, ⟨126, true, (227567/1000000)⟩, ⟨26, true, (233219/1000000)⟩, ⟨137, false, (194073/500000)⟩, ⟨347, false, (65797/125000)⟩, ⟨156, false, (446891/1000000)⟩, ⟨16, true, (104879/1000000)⟩, ⟨179, true, (49639/500000)⟩, ⟨679, true, (55811/500000)⟩, ⟨456, true, (212929/1000000)⟩, ⟨378, false, (490989/1000000)⟩, ⟨146, true, (197621/1000000)⟩, ⟨678, false, (23703/100000)⟩, ⟨368, true, (138063/1000000)⟩, ⟨135, false, (587401/1000000)⟩, ⟨134, false, (700133/1000000)⟩, ⟨158, false, (165089/250000)⟩, ⟨29, true, (73443/500000)⟩, ⟨258, true, (90063/200000)⟩, ⟨357, true, (21251/200000)⟩, ⟨178, true, (144611/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 40, 41, 43, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 66, 67, 68, 70, 71, 73, 75, 77, 79, 80, 82, 83, 84, 86, 87, 89, 93, 95, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 134, [94, 101, 24, 99, 97, 0, 76], ⟨268, true, (7249/62500)⟩⟩, ⟨.polynomial 25, [10, 66, 94, 106, 40, 27, 61], ⟨47, true, (43139/250000)⟩⟩, ⟨.polynomial 26, [94, 107, 104, 28, 15, 97, 76], ⟨46, true, (179949/1000000)⟩⟩, ⟨.polynomial 139, [42, 27, 69, 108, 11, 68, 63], ⟨78, true, (52529/250000)⟩⟩, ⟨.polynomial 85, [91, 100, 10, 69, 57, 28, 77], ⟨178, true, (3017/20000)⟩⟩, ⟨.polynomial 86, [112, 97, 105, 2, 39, 104, 89], ⟨346, true, (58359/500000)⟩⟩, ⟨.polynomial 87, [113, 16, 106, 110, 40, 104, 90], ⟨357, true, (13567/125000)⟩⟩, ⟨.polynomial 140, [44, 98, 39, 46, 43, 100, 88], ⟨127, true, (191911/1000000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (191911/1000000)⟩, ⟨357, true, (13567/125000)⟩, ⟨346, true, (58359/500000)⟩, ⟨178, true, (3017/20000)⟩, ⟨78, true, (52529/250000)⟩, ⟨46, true, (179949/1000000)⟩, ⟨47, true, (43139/250000)⟩, ⟨268, true, (7249/62500)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 88, [43, 61, 33, 47, 76, 101, 57], ⟨49, true, (293597/1000000)⟩⟩, ⟨.polynomial 89, [43, 62, 31, 48, 77, 4, 58], ⟨89, true, (286161/1000000)⟩⟩, ⟨.polynomial 115, [41, 112, 19, 9, 116, 102, 96], ⟨168, true, (110391/1000000)⟩⟩, ⟨.polynomial 141, [41, 113, 9, 10, 52, 103, 97], ⟨678, true, (29463/250000)⟩⟩, ⟨.polynomial 90, [41, 114, 3, 11, 75, 104, 98], ⟨689, true, (144881/1000000)⟩⟩, ⟨.polynomial 91, [39, 2, 34, 72, 109, 105, 74], ⟨568, true, (188333/1000000)⟩⟩, ⟨.polynomial 142, [33, 68, 66, 102, 47, 67, 65], ⟨79, true, (61777/500000)⟩⟩, ⟨.polynomial 34, [43, 102, 42, 103, 79, 68, 77], ⟨279, true, (3669/20000)⟩⟩]
def state66 : List Endpoint := [⟨279, true, (3669/20000)⟩, ⟨79, true, (61777/500000)⟩, ⟨568, true, (188333/1000000)⟩, ⟨689, true, (144881/1000000)⟩, ⟨678, true, (29463/250000)⟩, ⟨168, true, (110391/1000000)⟩, ⟨89, true, (286161/1000000)⟩, ⟨49, true, (293597/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 93, [112, 103, 39, 104, 40, 69, 78], ⟨379, true, (47083/250000)⟩⟩, ⟨.polynomial 36, [101, 119, 16], ⟨26, false, (172609/500000)⟩⟩, ⟨.polynomial 36, [66, 120, 17], ⟨28, true, (442203/1000000)⟩⟩, ⟨.polynomial 37, [34, 121, 78], ⟨38, true, (422941/1000000)⟩⟩, ⟨.polynomial 38, [18, 124, 31], ⟨45, true, (38757/100000)⟩⟩, ⟨.polynomial 40, [119, 13, 112], ⟨125, true, (377911/1000000)⟩⟩, ⟨.polynomial 41, [22, 21, 8], ⟨258, true, (470713/1000000)⟩⟩, ⟨.polynomial 42, [121, 7, 111], ⟨259, true, (7389/20000)⟩⟩]
def state67 : List Endpoint := [⟨259, true, (7389/20000)⟩, ⟨258, true, (470713/1000000)⟩, ⟨125, true, (377911/1000000)⟩, ⟨45, true, (38757/100000)⟩, ⟨38, true, (422941/1000000)⟩, ⟨28, true, (442203/1000000)⟩, ⟨26, false, (172609/500000)⟩, ⟨379, true, (47083/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 43, [71, 23, 13], ⟨128, true, (226971/500000)⟩⟩, ⟨.polynomial 44, [24, 71, 12], ⟨289, true, (97341/200000)⟩⟩, ⟨.polynomial 45, [20, 121, 81], ⟨345, true, (422647/1000000)⟩⟩, ⟨.polynomial 45, [103, 21, 122], ⟨456, false, (326437/1000000)⟩⟩, ⟨.polynomial 97, [22, 42, 85], ⟨134, true, (508993/1000000)⟩⟩, ⟨.polynomial 46, [124, 88, 15], ⟨358, true, (104849/250000)⟩⟩, ⟨.polynomial 47, [23, 13, 118], ⟨359, true, (97467/250000)⟩⟩, ⟨.polynomial 48, [45, 90, 20], ⟨138, true, (110777/250000)⟩⟩]
def state68 : List Endpoint := [⟨138, true, (110777/250000)⟩, ⟨359, true, (97467/250000)⟩, ⟨358, true, (104849/250000)⟩, ⟨134, true, (508993/1000000)⟩, ⟨456, false, (326437/1000000)⟩, ⟨345, true, (422647/1000000)⟩, ⟨289, true, (97341/200000)⟩, ⟨128, true, (226971/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 49, [91, 37, 19], ⟨389, true, (114543/250000)⟩⟩, ⟨.polynomial 98, [44, 126, 124], ⟨145, true, (154007/500000)⟩⟩, ⟨.polynomial 119, [125, 44, 29], ⟨158, true, (93761/250000)⟩⟩, ⟨.polynomial 50, [71, 112], ⟨29, true, (14989/100000)⟩⟩, ⟨.polynomial 135, [87, 81], ⟨158, false, (12761/20000)⟩⟩, ⟨.polynomial 136, [81, 95], ⟨178, false, (338321/1000000)⟩⟩, ⟨.polynomial 120, [6, 94], ⟨137, true, (115219/500000)⟩⟩, ⟨.polynomial 121, [83, 81], ⟨169, false, (377267/1000000)⟩⟩]
def state69 : List Endpoint := [⟨169, false, (377267/1000000)⟩, ⟨137, true, (115219/500000)⟩, ⟨178, false, (338321/1000000)⟩, ⟨158, false, (12761/20000)⟩, ⟨29, true, (14989/100000)⟩, ⟨158, true, (93761/250000)⟩, ⟨145, true, (154007/500000)⟩, ⟨389, true, (114543/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨169, false, (377267/1000000)⟩, ⟨137, true, (115219/500000)⟩, ⟨178, false, (338321/1000000)⟩, ⟨158, false, (12761/20000)⟩, ⟨29, true, (14989/100000)⟩, ⟨158, true, (93761/250000)⟩, ⟨145, true, (154007/500000)⟩, ⟨389, true, (114543/250000)⟩, ⟨138, true, (110777/250000)⟩, ⟨359, true, (97467/250000)⟩, ⟨358, true, (104849/250000)⟩, ⟨134, true, (508993/1000000)⟩, ⟨456, false, (326437/1000000)⟩, ⟨345, true, (422647/1000000)⟩, ⟨289, true, (97341/200000)⟩, ⟨128, true, (226971/500000)⟩, ⟨259, true, (7389/20000)⟩, ⟨258, true, (470713/1000000)⟩, ⟨125, true, (377911/1000000)⟩, ⟨45, true, (38757/100000)⟩, ⟨38, true, (422941/1000000)⟩, ⟨28, true, (442203/1000000)⟩, ⟨26, false, (172609/500000)⟩, ⟨379, true, (47083/250000)⟩, ⟨79, true, (61777/500000)⟩, ⟨568, true, (188333/1000000)⟩, ⟨678, true, (29463/250000)⟩, ⟨168, true, (110391/1000000)⟩, ⟨89, true, (286161/1000000)⟩, ⟨49, true, (293597/1000000)⟩, ⟨357, true, (13567/125000)⟩, ⟨346, true, (58359/500000)⟩, ⟨178, true, (3017/20000)⟩, ⟨78, true, (52529/250000)⟩, ⟨46, true, (179949/1000000)⟩, ⟨47, true, (43139/250000)⟩, ⟨268, true, (7249/62500)⟩, ⟨256, true, (41599/250000)⟩, ⟨15, false, (460341/1000000)⟩, ⟨129, true, (47737/500000)⟩, ⟨489, true, (68611/500000)⟩, ⟨148, true, (144193/1000000)⟩, ⟨189, true, (74809/500000)⟩, ⟨149, true, (154179/1000000)⟩, ⟨18, true, (4623/31250)⟩, ⟨14, true, (30677/200000)⟩, ⟨457, true, (61007/500000)⟩, ⟨248, true, (9813/100000)⟩, ⟨48, true, (78083/500000)⟩, ⟨36, true, (95939/500000)⟩, ⟨235, true, (38753/250000)⟩, ⟨239, true, (104203/1000000)⟩, ⟨234, true, (10029/100000)⟩, ⟨15, true, (3947/40000)⟩, ⟨156, true, (81359/250000)⟩, ⟨249, true, (270077/500000)⟩, ⟨247, true, (25521/62500)⟩, ⟨124, true, (129547/250000)⟩, ⟨56, true, (346977/1000000)⟩, ⟨25, true, (20959/50000)⟩, ⟨167, true, (34859/250000)⟩, ⟨17, true, (99769/1000000)⟩, ⟨37, true, (62781/250000)⟩, ⟨27, true, (11659/50000)⟩, ⟨237, true, (112519/1000000)⟩, ⟨26, true, (233219/1000000)⟩, ⟨347, false, (65797/125000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨35, false, (6305674119/7812500000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 69, 70, 71, 73, 76, 78, 79, 80, 81, 83, 88, 90, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 122, [52], ⟨123, true, (10029/100000)⟩⟩, ⟨.polynomial 137, [54], ⟨13, true, (3947/40000)⟩⟩, ⟨.polynomial 54, [8], ⟨134, false, (345993/500000)⟩⟩, ⟨.polynomial 54, [14], ⟨145, false, (491007/1000000)⟩⟩, ⟨.polynomial 55, [17], ⟨135, false, (577353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 104, 39, 70, 25, 105, 102], ⟨368, true, (138387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [91, 104, 110, 69, 55, 107, 101], ⟨367, true, (106601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [92, 105, 111, 70, 55, 54, 101], ⟨478, true, (20479/200000)⟩⟩]
def state70 : List Endpoint := [⟨478, true, (20479/200000)⟩, ⟨367, true, (106601/1000000)⟩, ⟨368, true, (138387/1000000)⟩, ⟨135, false, (577353/1000000)⟩, ⟨145, false, (491007/1000000)⟩, ⟨134, false, (345993/500000)⟩, ⟨13, true, (3947/40000)⟩, ⟨123, true, (10029/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 44, 110, 73, 53, 65, 49], ⟨146, true, (52219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 45, 111, 74, 44, 65, 1], ⟨467, true, (84209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [94, 46, 112, 75, 39, 65, 50], ⟨469, true, (59391/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [95, 47, 113, 76, 114, 50, 53], ⟨169, true, (117241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [95, 42, 116, 74, 94, 86], ⟨378, false, (490951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [95, 7, 115, 62, 32, 26, 107], ⟨456, true, (219569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [96, 8, 116, 63, 38, 37, 101], ⟨679, true, (29051/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [97, 9, 117, 64, 43, 22], ⟨689, true, (145689/1000000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (145689/1000000)⟩, ⟨679, true, (29051/250000)⟩, ⟨456, true, (219569/1000000)⟩, ⟨378, false, (490951/1000000)⟩, ⟨169, true, (117241/1000000)⟩, ⟨469, true, (59391/250000)⟩, ⟨467, true, (84209/500000)⟩, ⟨146, true, (52219/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 62, 120, 51, 119, 59, 106], ⟨179, true, (101261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [93, 3, 112, 48, 16, 74, 35], ⟨126, true, (116607/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [94, 4, 113, 49, 82, 74, 116], ⟨267, true, (15569/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [95, 5, 114, 50, 14, 15], ⟨156, false, (436689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [86, 10, 13, 51, 18, 65, 81], ⟨16, true, (109997/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [16, 112, 22, 51, 16], ⟨137, false, (375817/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 113, 23, 52, 35, 28], ⟨457, true, (125983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [18, 114, 24, 53, 33, 28], ⟨578, true, (6903/50000)⟩⟩]
def state72 : List Endpoint := [⟨578, true, (6903/50000)⟩, ⟨457, true, (125983/1000000)⟩, ⟨137, false, (375817/1000000)⟩, ⟨16, true, (109997/1000000)⟩, ⟨156, false, (436689/1000000)⟩, ⟨267, true, (15569/100000)⟩, ⟨126, true, (116607/500000)⟩, ⟨179, true, (101261/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [98, 49, 18, 119, 131, 83, 45], ⟨26, true, (47477/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,3, false⟩, [99, 50, 19, 120, 130, 45], ⟨36, true, (192217/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [100, 51, 20, 121, 77, 42, 40], ⟨269, true, (238663/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [101, 52, 21, 122, 123, 35], ⟨136, true, (196069/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [102, 53, 22, 123, 37, 35], ⟨369, true, (89817/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [103, 54, 23, 124, 103], ⟨568, false, (61233/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 1,7, false⟩, [104, 55, 24, 125, 8, 121, 32], ⟨167, false, (248639/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 122, 124, 8, 65, 89, 10], ⟨67, true, (168131/1000000)⟩⟩]
def state73 : List Endpoint := [⟨67, true, (168131/1000000)⟩, ⟨167, false, (248639/1000000)⟩, ⟨568, false, (61233/200000)⟩, ⟨369, true, (89817/500000)⟩, ⟨136, true, (196069/1000000)⟩, ⟨269, true, (238663/1000000)⟩, ⟨36, true, (192217/1000000)⟩, ⟨26, true, (47477/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨67, true, (168131/1000000)⟩, ⟨167, false, (248639/1000000)⟩, ⟨568, false, (61233/200000)⟩, ⟨369, true, (89817/500000)⟩, ⟨136, true, (196069/1000000)⟩, ⟨269, true, (238663/1000000)⟩, ⟨36, true, (192217/1000000)⟩, ⟨26, true, (47477/200000)⟩, ⟨578, true, (6903/50000)⟩, ⟨457, true, (125983/1000000)⟩, ⟨137, false, (375817/1000000)⟩, ⟨16, true, (109997/1000000)⟩, ⟨156, false, (436689/1000000)⟩, ⟨267, true, (15569/100000)⟩, ⟨126, true, (116607/500000)⟩, ⟨179, true, (101261/1000000)⟩, ⟨689, true, (145689/1000000)⟩, ⟨679, true, (29051/250000)⟩, ⟨456, true, (219569/1000000)⟩, ⟨378, false, (490951/1000000)⟩, ⟨169, true, (117241/1000000)⟩, ⟨469, true, (59391/250000)⟩, ⟨467, true, (84209/500000)⟩, ⟨146, true, (52219/250000)⟩, ⟨367, true, (106601/1000000)⟩, ⟨368, true, (138387/1000000)⟩, ⟨135, false, (577353/1000000)⟩, ⟨134, false, (345993/500000)⟩, ⟨13, true, (3947/40000)⟩, ⟨123, true, (10029/100000)⟩, ⟨169, false, (377267/1000000)⟩, ⟨158, false, (12761/20000)⟩, ⟨29, true, (14989/100000)⟩, ⟨456, false, (326437/1000000)⟩, ⟨128, true, (226971/500000)⟩, ⟨258, true, (470713/1000000)⟩, ⟨125, true, (377911/1000000)⟩, ⟨28, true, (442203/1000000)⟩, ⟨26, false, (172609/500000)⟩, ⟨568, true, (188333/1000000)⟩, ⟨678, true, (29463/250000)⟩, ⟨168, true, (110391/1000000)⟩, ⟨89, true, (286161/1000000)⟩, ⟨357, true, (13567/125000)⟩, ⟨346, true, (58359/500000)⟩, ⟨178, true, (3017/20000)⟩, ⟨78, true, (52529/250000)⟩, ⟨46, true, (179949/1000000)⟩, ⟨47, true, (43139/250000)⟩, ⟨268, true, (7249/62500)⟩, ⟨256, true, (41599/250000)⟩, ⟨15, false, (460341/1000000)⟩, ⟨129, true, (47737/500000)⟩, ⟨148, true, (144193/1000000)⟩, ⟨18, true, (4623/31250)⟩, ⟨248, true, (9813/100000)⟩, ⟨235, true, (38753/250000)⟩, ⟨15, true, (3947/40000)⟩, ⟨156, true, (81359/250000)⟩, ⟨25, true, (20959/50000)⟩, ⟨167, true, (34859/250000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨159, false, (93336454611/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 35, 36, 44, 47, 49, 50, 53, 54, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 76, 79, 82, 85, 86, 91, 92, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [12, 60, 82, 84, 56, 29, 94], ⟨237, true, (114353/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [13, 61, 83, 85, 88, 54, 86], ⟨478, true, (51951/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,9, false⟩, [14, 62, 84, 86, 66, 32], ⟨179, false, (29567/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [66, 83, 84, 11, 62, 40, 35], ⟨27, true, (238207/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [67, 84, 85, 12, 61, 58, 100], ⟨17, true, (102531/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [68, 85, 86, 13, 41, 39, 57], ⟨127, true, (196263/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [69, 86, 87, 14, 64, 47, 26], ⟨167, true, (9113/62500)⟩⟩, ⟨.polynomial 0, [14, 54, 99], ⟨24, true, (255167/500000)⟩⟩]
def state74 : List Endpoint := [⟨24, true, (255167/500000)⟩, ⟨167, true, (9113/62500)⟩, ⟨127, true, (196263/1000000)⟩, ⟨17, true, (102531/1000000)⟩, ⟨27, true, (238207/1000000)⟩, ⟨179, false, (29567/100000)⟩, ⟨478, true, (51951/500000)⟩, ⟨237, true, (114353/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 56, [4, 105, 99], ⟨25, true, (424207/1000000)⟩⟩, ⟨.polynomial 1, [16, 104, 58], ⟨28, true, (446369/1000000)⟩⟩, ⟨.polynomial 2, [16, 105, 35], ⟨38, true, (105901/250000)⟩⟩, ⟨.polynomial 102, [59, 108, 20], ⟨45, true, (391539/1000000)⟩⟩, ⟨.polynomial 58, [109, 12, 94], ⟨56, true, (354131/1000000)⟩⟩, ⟨.polynomial 123, [110, 59, 21], ⟨58, true, (55147/125000)⟩⟩, ⟨.polynomial 59, [106, 64, 32], ⟨245, true, (95793/200000)⟩⟩, ⟨.polynomial 60, [107, 29, 38], ⟨124, true, (53509/100000)⟩⟩]
def state75 : List Endpoint := [⟨124, true, (53509/100000)⟩, ⟨245, true, (95793/200000)⟩, ⟨58, true, (55147/125000)⟩, ⟨56, true, (354131/1000000)⟩, ⟨45, true, (391539/1000000)⟩, ⟨38, true, (105901/250000)⟩, ⟨28, true, (446369/1000000)⟩, ⟨25, true, (424207/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 61, [108, 29, 38], ⟨247, true, (104277/250000)⟩⟩, ⟨.polynomial 62, [109, 22, 38], ⟨249, true, (569227/1000000)⟩⟩, ⟨.polynomial 63, [109, 12, 102], ⟨125, true, (382263/1000000)⟩⟩, ⟨.polynomial 3, [33, 68, 60], ⟨128, true, (459589/1000000)⟩⟩, ⟨.polynomial 124, [69, 25, 36], ⟨289, true, (31271/62500)⟩⟩, ⟨.polynomial 65, [65, 109, 39], ⟨345, true, (429287/1000000)⟩⟩, ⟨.polynomial 103, [66, 26, 45], ⟨134, true, (521663/1000000)⟩⟩, ⟨.polynomial 125, [67, 47, 45], ⟨347, true, (391737/1000000)⟩⟩]
def state76 : List Endpoint := [⟨347, true, (391737/1000000)⟩, ⟨134, true, (521663/1000000)⟩, ⟨345, true, (429287/1000000)⟩, ⟨289, true, (31271/62500)⟩, ⟨128, true, (459589/1000000)⟩, ⟨125, true, (382263/1000000)⟩, ⟨249, true, (569227/1000000)⟩, ⟨247, true, (104277/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 4, [112, 49, 63], ⟨358, true, (10493/25000)⟩⟩, ⟨.polynomial 67, [29, 50, 66], ⟨138, true, (444847/1000000)⟩⟩, ⟨.polynomial 68, [50, 51, 66], ⟨378, true, (9071/25000)⟩⟩, ⟨.polynomial 69, [52, 30, 43], ⟨389, true, (46371/100000)⟩⟩, ⟨.polynomial 104, [37, 114, 112], ⟨145, true, (311983/1000000)⟩⟩, ⟨.polynomial 70, [113, 111, 22], ⟨156, true, (10369/31250)⟩⟩, ⟨.polynomial 105, [114, 38, 75], ⟨158, true, (38191/100000)⟩⟩, ⟨.polynomial 71, [113, 112, 48], ⟨569, true, (75551/250000)⟩⟩]
def state77 : List Endpoint := [⟨569, true, (75551/250000)⟩, ⟨158, true, (38191/100000)⟩, ⟨156, true, (10369/31250)⟩, ⟨145, true, (311983/1000000)⟩, ⟨389, true, (46371/100000)⟩, ⟨378, true, (9071/25000)⟩, ⟨138, true, (444847/1000000)⟩, ⟨358, true, (10493/25000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 72, [40, 113, 112], ⟨589, true, (16203/50000)⟩⟩, ⟨.polynomial 106, [133, 88, 25, 126, 110], ⟨234, true, (20421/200000)⟩⟩, ⟨.polynomial 143, [134, 84, 25, 128, 72], ⟨235, true, (31821/200000)⟩⟩, ⟨.polynomial 127, [135, 14, 67, 128, 112], ⟨239, true, (109113/1000000)⟩⟩, ⟨.polynomial 76, [125, 61, 124, 10, 104], ⟨136, true, (19637/100000)⟩⟩, ⟨.polynomial 128, [25, 122, 84, 124, 70], ⟨48, true, (162813/1000000)⟩⟩, ⟨.polynomial 131, [16, 122, 81, 9, 64], ⟨457, true, (63899/500000)⟩⟩, ⟨.polynomial 108, [82, 8, 14, 123, 65], ⟨578, true, (139403/1000000)⟩⟩]
def state78 : List Endpoint := [⟨578, true, (139403/1000000)⟩, ⟨457, true, (63899/500000)⟩, ⟨48, true, (162813/1000000)⟩, ⟨136, true, (19637/100000)⟩, ⟨239, true, (109113/1000000)⟩, ⟨235, true, (31821/200000)⟩, ⟨234, true, (20421/200000)⟩, ⟨589, true, (16203/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨578, true, (139403/1000000)⟩, ⟨457, true, (63899/500000)⟩, ⟨48, true, (162813/1000000)⟩, ⟨136, true, (19637/100000)⟩, ⟨239, true, (109113/1000000)⟩, ⟨235, true, (31821/200000)⟩, ⟨234, true, (20421/200000)⟩, ⟨589, true, (16203/50000)⟩, ⟨569, true, (75551/250000)⟩, ⟨158, true, (38191/100000)⟩, ⟨156, true, (10369/31250)⟩, ⟨145, true, (311983/1000000)⟩, ⟨389, true, (46371/100000)⟩, ⟨378, true, (9071/25000)⟩, ⟨138, true, (444847/1000000)⟩, ⟨358, true, (10493/25000)⟩, ⟨347, true, (391737/1000000)⟩, ⟨134, true, (521663/1000000)⟩, ⟨345, true, (429287/1000000)⟩, ⟨128, true, (459589/1000000)⟩, ⟨125, true, (382263/1000000)⟩, ⟨249, true, (569227/1000000)⟩, ⟨247, true, (104277/250000)⟩, ⟨124, true, (53509/100000)⟩, ⟨245, true, (95793/200000)⟩, ⟨58, true, (55147/125000)⟩, ⟨56, true, (354131/1000000)⟩, ⟨45, true, (391539/1000000)⟩, ⟨38, true, (105901/250000)⟩, ⟨28, true, (446369/1000000)⟩, ⟨25, true, (424207/1000000)⟩, ⟨24, true, (255167/500000)⟩, ⟨167, true, (9113/62500)⟩, ⟨17, true, (102531/1000000)⟩, ⟨27, true, (238207/1000000)⟩, ⟨179, false, (29567/100000)⟩, ⟨478, true, (51951/500000)⟩, ⟨237, true, (114353/1000000)⟩, ⟨67, true, (168131/1000000)⟩, ⟨167, false, (248639/1000000)⟩, ⟨568, false, (61233/200000)⟩, ⟨269, true, (238663/1000000)⟩, ⟨26, true, (47477/200000)⟩, ⟨137, false, (375817/1000000)⟩, ⟨16, true, (109997/1000000)⟩, ⟨156, false, (436689/1000000)⟩, ⟨179, true, (101261/1000000)⟩, ⟨689, true, (145689/1000000)⟩, ⟨679, true, (29051/250000)⟩, ⟨456, true, (219569/1000000)⟩, ⟨378, false, (490951/1000000)⟩, ⟨169, true, (117241/1000000)⟩, ⟨146, true, (52219/250000)⟩, ⟨368, true, (138387/1000000)⟩, ⟨135, false, (577353/1000000)⟩, ⟨134, false, (345993/500000)⟩, ⟨13, true, (3947/40000)⟩, ⟨169, false, (377267/1000000)⟩, ⟨158, false, (12761/20000)⟩, ⟨29, true, (14989/100000)⟩, ⟨258, true, (470713/1000000)⟩, ⟨89, true, (286161/1000000)⟩, ⟨357, true, (13567/125000)⟩, ⟨346, true, (58359/500000)⟩, ⟨178, true, (3017/20000)⟩, ⟨15, false, (460341/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨39, true, (40943/250000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 45, 47, 50, 51, 52, 55, 56, 57, 58, 59, 60, 63, 65, 66, 67, 68, 70, 71, 72, 75, 82, 83, 84, 85, 91, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 109, [56, 90, 33, 17, 43], ⟨14, true, (166739/1000000)⟩⟩, ⟨.polynomial 11, [57, 88, 101, 94, 66], ⟨139, true, (2841/25000)⟩⟩, ⟨.polynomial 110, [58, 66, 35, 16, 45], ⟨18, true, (160971/1000000)⟩⟩, ⟨.polynomial 144, [47, 90, 103, 13, 60], ⟨15, true, (108909/1000000)⟩⟩, ⟨.polynomial 79, [21, 50, 2, 94, 47], ⟨149, true, (168679/1000000)⟩⟩, ⟨.polynomial 80, [19, 51, 3, 69, 48], ⟨189, true, (82737/500000)⟩⟩, ⟨.polynomial 81, [98, 53, 59, 14, 46], ⟨369, true, (3617/20000)⟩⟩, ⟨.polynomial 112, [4, 60, 106, 21, 87], ⟨168, true, (112791/1000000)⟩⟩]
def state79 : List Endpoint := [⟨168, true, (112791/1000000)⟩, ⟨369, true, (3617/20000)⟩, ⟨189, true, (82737/500000)⟩, ⟨149, true, (168679/1000000)⟩, ⟨15, true, (108909/1000000)⟩, ⟨18, true, (160971/1000000)⟩, ⟨139, true, (2841/25000)⟩, ⟨14, true, (166739/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 113, [107, 20, 69, 61, 88], ⟨689, true, (73301/500000)⟩⟩, ⟨.polynomial 132, [100, 1, 98, 18, 49], ⟨148, true, (150269/1000000)⟩⟩, ⟨.polynomial 82, [101, 1, 99, 17, 50], ⟨489, true, (142967/1000000)⟩⟩, ⟨.polynomial 138, [70, 6, 111, 32, 89], ⟨129, true, (10247/100000)⟩⟩, ⟨.polynomial 133, [55, 91, 29, 113, 102, 114, 28], ⟨15, false, (427069/1000000)⟩⟩, ⟨.polynomial 145, [64, 114, 21, 46, 100, 51, 58], ⟨79, true, (131729/1000000)⟩⟩, ⟨.polynomial 17, [19, 113, 106, 43, 112, 39, 94], ⟨256, true, (172497/1000000)⟩⟩, ⟨.polynomial 146, [32, 1, 105, 82, 31, 115, 58], ⟨49, true, (80079/250000)⟩⟩]
def state80 : List Endpoint := [⟨49, true, (80079/250000)⟩, ⟨256, true, (172497/1000000)⟩, ⟨79, true, (131729/1000000)⟩, ⟨15, false, (427069/1000000)⟩, ⟨129, true, (10247/100000)⟩, ⟨489, true, (142967/1000000)⟩, ⟨148, true, (150269/1000000)⟩, ⟨689, true, (73301/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 147, [80, 83, 29, 116, 30, 2, 59], ⟨89, true, (6229/20000)⟩⟩, ⟨.polynomial 134, [108, 115, 32, 113, 111, 2, 91], ⟨268, true, (14857/125000)⟩⟩, ⟨.polynomial 148, [102, 35, 12, 34, 64, 112, 91], ⟨178, true, (2416/15625)⟩⟩, ⟨.polynomial 25, [18, 81, 109, 121, 52, 37, 73], ⟨47, true, (45517/250000)⟩⟩, ⟨.polynomial 26, [109, 122, 119, 38, 22, 112, 92], ⟨46, true, (182439/1000000)⟩⟩, ⟨.polynomial 139, [54, 36, 2, 123, 18, 83, 75], ⟨78, true, (114321/500000)⟩⟩, ⟨.polynomial 27, [45, 114, 74, 27, 118, 115, 96], ⟨126, true, (47051/200000)⟩⟩, ⟨.polynomial 85, [107, 116, 17, 85, 69, 38, 94], ⟨178, true, (156801/1000000)⟩⟩]
def state81 : List Endpoint := [⟨178, true, (156801/1000000)⟩, ⟨126, true, (47051/200000)⟩, ⟨78, true, (114321/500000)⟩, ⟨46, true, (182439/1000000)⟩, ⟨47, true, (45517/250000)⟩, ⟨178, true, (2416/15625)⟩, ⟨268, true, (14857/125000)⟩, ⟨89, true, (6229/20000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 149, [55, 116, 51, 122, 54, 87, 100], ⟨36, true, (96657/500000)⟩⟩, ⟨.polynomial 86, [129, 114, 122, 4, 53, 121, 106], ⟨346, true, (23461/200000)⟩⟩, ⟨.polynomial 87, [130, 26, 123, 127, 54, 121, 107], ⟨357, true, (110083/1000000)⟩⟩, ⟨.polynomial 140, [58, 115, 51, 60, 57, 117, 106], ⟨127, true, (197509/1000000)⟩⟩, ⟨.polynomial 115, [51, 127, 27, 10, 131, 117, 111], ⟨168, true, (28929/250000)⟩⟩, ⟨.polynomial 90, [50, 128, 13, 11, 88, 118, 112], ⟨689, true, (77619/500000)⟩⟩, ⟨.polynomial 91, [48, 1, 41, 83, 123, 119, 85], ⟨568, true, (49129/250000)⟩⟩, ⟨.polynomial 142, [27, 79, 75, 116, 57, 77, 76], ⟨79, true, (134523/1000000)⟩⟩]
def state82 : List Endpoint := [⟨79, true, (134523/1000000)⟩, ⟨568, true, (49129/250000)⟩, ⟨689, true, (77619/500000)⟩, ⟨168, true, (28929/250000)⟩, ⟨127, true, (197509/1000000)⟩, ⟨357, true, (110083/1000000)⟩, ⟨346, true, (23461/200000)⟩, ⟨36, true, (96657/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨79, true, (134523/1000000)⟩, ⟨568, true, (49129/250000)⟩, ⟨689, true, (77619/500000)⟩, ⟨168, true, (28929/250000)⟩, ⟨127, true, (197509/1000000)⟩, ⟨357, true, (110083/1000000)⟩, ⟨346, true, (23461/200000)⟩, ⟨36, true, (96657/500000)⟩, ⟨178, true, (156801/1000000)⟩, ⟨126, true, (47051/200000)⟩, ⟨78, true, (114321/500000)⟩, ⟨46, true, (182439/1000000)⟩, ⟨47, true, (45517/250000)⟩, ⟨268, true, (14857/125000)⟩, ⟨89, true, (6229/20000)⟩, ⟨49, true, (80079/250000)⟩, ⟨256, true, (172497/1000000)⟩, ⟨15, false, (427069/1000000)⟩, ⟨129, true, (10247/100000)⟩, ⟨489, true, (142967/1000000)⟩, ⟨148, true, (150269/1000000)⟩, ⟨369, true, (3617/20000)⟩, ⟨189, true, (82737/500000)⟩, ⟨149, true, (168679/1000000)⟩, ⟨15, true, (108909/1000000)⟩, ⟨18, true, (160971/1000000)⟩, ⟨139, true, (2841/25000)⟩, ⟨14, true, (166739/1000000)⟩, ⟨578, true, (139403/1000000)⟩, ⟨457, true, (63899/500000)⟩, ⟨136, true, (19637/100000)⟩, ⟨239, true, (109113/1000000)⟩, ⟨235, true, (31821/200000)⟩, ⟨234, true, (20421/200000)⟩, ⟨156, true, (10369/31250)⟩, ⟨138, true, (444847/1000000)⟩, ⟨358, true, (10493/25000)⟩, ⟨128, true, (459589/1000000)⟩, ⟨125, true, (382263/1000000)⟩, ⟨249, true, (569227/1000000)⟩, ⟨247, true, (104277/250000)⟩, ⟨56, true, (354131/1000000)⟩, ⟨25, true, (424207/1000000)⟩, ⟨167, true, (9113/62500)⟩, ⟨27, true, (238207/1000000)⟩, ⟨179, false, (29567/100000)⟩, ⟨478, true, (51951/500000)⟩, ⟨237, true, (114353/1000000)⟩, ⟨167, false, (248639/1000000)⟩, ⟨568, false, (61233/200000)⟩, ⟨269, true, (238663/1000000)⟩, ⟨26, true, (47477/200000)⟩, ⟨156, false, (436689/1000000)⟩, ⟨179, true, (101261/1000000)⟩, ⟨456, true, (219569/1000000)⟩, ⟨378, false, (490951/1000000)⟩, ⟨146, true, (52219/250000)⟩, ⟨368, true, (138387/1000000)⟩, ⟨158, false, (12761/20000)⟩, ⟨258, true, (470713/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 42, 46, 47, 51, 52, 53, 54, 58, 62, 64, 66, 67, 68, 69, 71, 72, 73, 74, 77, 78, 81, 82, 84, 85, 90, 92, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 34, [38, 77, 37, 78, 59, 53, 58], ⟨279, true, (197409/1000000)⟩⟩, ⟨.polynomial 93, [87, 78, 36, 79, 37, 54, 59], ⟨379, true, (199057/1000000)⟩⟩, ⟨.polynomial 36, [76, 94, 15], ⟨26, false, (171173/500000)⟩⟩, ⟨.polynomial 36, [54, 95, 16], ⟨28, true, (449241/1000000)⟩⟩, ⟨.polynomial 150, [11, 15, 10], ⟨34, true, (246529/500000)⟩⟩, ⟨.polynomial 37, [12, 97, 62], ⟨38, true, (424701/1000000)⟩⟩, ⟨.polynomial 38, [18, 100, 35], ⟨45, true, (201433/500000)⟩⟩, ⟨.polynomial 95, [96, 23, 61], ⟨245, true, (242533/500000)⟩⟩]
def state83 : List Endpoint := [⟨245, true, (242533/500000)⟩, ⟨45, true, (201433/500000)⟩, ⟨38, true, (424701/1000000)⟩, ⟨34, true, (246529/500000)⟩, ⟨28, true, (449241/1000000)⟩, ⟨26, false, (171173/500000)⟩, ⟨379, true, (199057/1000000)⟩, ⟨279, true, (197409/1000000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 96, [97, 17, 64], ⟨124, true, (537131/1000000)⟩⟩, ⟨.polynomial 40, [97, 13, 90], ⟨125, true, (383509/1000000)⟩⟩, ⟨.polynomial 41, [26, 23, 11], ⟨258, true, (487869/1000000)⟩⟩, ⟨.polynomial 42, [99, 10, 89], ⟨259, true, (383409/1000000)⟩⟩, ⟨.polynomial 43, [21, 25, 15], ⟨128, true, (469827/1000000)⟩⟩, ⟨.polynomial 44, [26, 63, 15], ⟨289, true, (512757/1000000)⟩⟩, ⟨.polynomial 45, [20, 99, 68], ⟨345, true, (214937/500000)⟩⟩, ⟨.polynomial 45, [82, 21, 100], ⟨456, false, (6517/20000)⟩⟩]
def state84 : List Endpoint := [⟨456, false, (6517/20000)⟩, ⟨345, true, (214937/500000)⟩, ⟨289, true, (512757/1000000)⟩, ⟨128, true, (469827/1000000)⟩, ⟨259, true, (383409/1000000)⟩, ⟨258, true, (487869/1000000)⟩, ⟨125, true, (383509/1000000)⟩, ⟨124, true, (537131/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 97, [22, 46, 72], ⟨134, true, (522551/1000000)⟩⟩, ⟨.polynomial 46, [102, 74, 18], ⟨358, true, (427903/1000000)⟩⟩, ⟨.polynomial 47, [23, 16, 96], ⟨359, true, (20107/50000)⟩⟩, ⟨.polynomial 48, [49, 76, 22], ⟨138, true, (450473/1000000)⟩⟩, ⟨.polynomial 49, [77, 41, 22], ⟨389, true, (18979/40000)⟩⟩, ⟨.polynomial 98, [50, 104, 102], ⟨145, true, (156899/500000)⟩⟩, ⟨.polynomial 119, [103, 50, 30], ⟨158, true, (97301/250000)⟩⟩, ⟨.polynomial 50, [65, 91], ⟨29, true, (151687/1000000)⟩⟩]
def state85 : List Endpoint := [⟨29, true, (151687/1000000)⟩, ⟨158, true, (97301/250000)⟩, ⟨145, true, (156899/500000)⟩, ⟨389, true, (18979/40000)⟩, ⟨138, true, (450473/1000000)⟩, ⟨359, true, (20107/50000)⟩, ⟨358, true, (427903/1000000)⟩, ⟨134, true, (522551/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 135, [76, 73], ⟨158, false, (311601/500000)⟩⟩, ⟨.polynomial 120, [5, 80], ⟨137, true, (46857/200000)⟩⟩, ⟨.polynomial 121, [74, 71], ⟨169, false, (69943/200000)⟩⟩, ⟨.polynomial 122, [60], ⟨123, true, (20421/200000)⟩⟩, ⟨.polynomial 137, [52], ⟨13, true, (108909/1000000)⟩⟩, ⟨.polynomial 54, [7], ⟨134, false, (343101/500000)⟩⟩, ⟨.polynomial 54, [13], ⟨145, false, (477449/1000000)⟩⟩, ⟨.polynomial 55, [16], ⟨135, false, (285063/500000)⟩⟩]
def state86 : List Endpoint := [⟨135, false, (285063/500000)⟩, ⟨145, false, (477449/1000000)⟩, ⟨134, false, (343101/500000)⟩, ⟨13, true, (108909/1000000)⟩, ⟨123, true, (20421/200000)⟩, ⟨169, false, (69943/200000)⟩, ⟨137, true, (46857/200000)⟩, ⟨158, false, (311601/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [108, 121, 43, 83, 26, 122, 119], ⟨368, true, (138629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [108, 121, 127, 77, 29, 103], ⟨78, false, (256909/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [109, 122, 128, 78, 41, 125, 119], ⟨367, true, (106799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [109, 48, 127, 86, 28, 27, 119], ⟨456, true, (225247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [110, 49, 128, 87, 63, 27, 56], ⟨146, true, (1367/6250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [111, 50, 129, 88, 49, 77, 83], ⟨467, true, (21653/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [112, 51, 130, 89, 53, 77, 57], ⟨469, true, (63133/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [113, 52, 131, 90, 132, 57, 61], ⟨169, true, (1963/15625)⟩⟩]
def state87 : List Endpoint := [⟨169, true, (1963/15625)⟩, ⟨469, true, (63133/250000)⟩, ⟨467, true, (21653/125000)⟩, ⟨146, true, (1367/6250)⟩, ⟨456, true, (225247/1000000)⟩, ⟨367, true, (106799/1000000)⟩, ⟨78, false, (256909/500000)⟩, ⟨368, true, (138629/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨169, true, (1963/15625)⟩, ⟨469, true, (63133/250000)⟩, ⟨467, true, (21653/125000)⟩, ⟨146, true, (1367/6250)⟩, ⟨456, true, (225247/1000000)⟩, ⟨367, true, (106799/1000000)⟩, ⟨78, false, (256909/500000)⟩, ⟨368, true, (138629/1000000)⟩, ⟨135, false, (285063/500000)⟩, ⟨145, false, (477449/1000000)⟩, ⟨134, false, (343101/500000)⟩, ⟨13, true, (108909/1000000)⟩, ⟨123, true, (20421/200000)⟩, ⟨169, false, (69943/200000)⟩, ⟨137, true, (46857/200000)⟩, ⟨158, false, (311601/500000)⟩, ⟨29, true, (151687/1000000)⟩, ⟨158, true, (97301/250000)⟩, ⟨145, true, (156899/500000)⟩, ⟨389, true, (18979/40000)⟩, ⟨138, true, (450473/1000000)⟩, ⟨359, true, (20107/50000)⟩, ⟨358, true, (427903/1000000)⟩, ⟨456, false, (6517/20000)⟩, ⟨345, true, (214937/500000)⟩, ⟨289, true, (512757/1000000)⟩, ⟨128, true, (469827/1000000)⟩, ⟨259, true, (383409/1000000)⟩, ⟨258, true, (487869/1000000)⟩, ⟨125, true, (383509/1000000)⟩, ⟨124, true, (537131/1000000)⟩, ⟨34, true, (246529/500000)⟩, ⟨28, true, (449241/1000000)⟩, ⟨26, false, (171173/500000)⟩, ⟨379, true, (199057/1000000)⟩, ⟨79, true, (134523/1000000)⟩, ⟨568, true, (49129/250000)⟩, ⟨689, true, (77619/500000)⟩, ⟨168, true, (28929/250000)⟩, ⟨357, true, (110083/1000000)⟩, ⟨346, true, (23461/200000)⟩, ⟨36, true, (96657/500000)⟩, ⟨178, true, (156801/1000000)⟩, ⟨78, true, (114321/500000)⟩, ⟨46, true, (182439/1000000)⟩, ⟨47, true, (45517/250000)⟩, ⟨268, true, (14857/125000)⟩, ⟨89, true, (6229/20000)⟩, ⟨256, true, (172497/1000000)⟩, ⟨15, false, (427069/1000000)⟩, ⟨129, true, (10247/100000)⟩, ⟨148, true, (150269/1000000)⟩, ⟨149, true, (168679/1000000)⟩, ⟨15, true, (108909/1000000)⟩, ⟨18, true, (160971/1000000)⟩, ⟨139, true, (2841/25000)⟩, ⟨14, true, (166739/1000000)⟩, ⟨578, true, (139403/1000000)⟩, ⟨457, true, (63899/500000)⟩, ⟨239, true, (109113/1000000)⟩, ⟨235, true, (31821/200000)⟩, ⟨156, true, (10369/31250)⟩, ⟨247, true, (104277/250000)⟩, ⟨56, true, (354131/1000000)⟩, ⟨25, true, (424207/1000000)⟩, ⟨167, true, (9113/62500)⟩, ⟨237, true, (114353/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 80, 81, 82, 83, 87, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [80, 7, 99, 41, 35, 34, 84], ⟨679, true, (3017/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [80, 59, 102, 46, 101, 53, 88], ⟨179, true, (103219/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [79, 59, 45, 103, 82, 74], ⟨378, false, (98101/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [77, 7, 95, 43, 14, 59, 56], ⟨16, true, (5947/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [78, 8, 96, 44, 16, 34, 33], ⟨126, true, (239131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [79, 9, 97, 45, 71, 67, 100], ⟨267, true, (158189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [80, 10, 98, 46, 16, 24], ⟨146, false, (174193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [81, 11, 99, 47, 15, 16], ⟨156, false, (429313/1000000)⟩⟩]
def state88 : List Endpoint := [⟨156, false, (429313/1000000)⟩, ⟨146, false, (174193/500000)⟩, ⟨267, true, (158189/1000000)⟩, ⟨126, true, (239131/1000000)⟩, ⟨16, true, (5947/50000)⟩, ⟨378, false, (98101/200000)⟩, ⟨179, true, (103219/1000000)⟩, ⟨679, true, (3017/25000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [16, 96, 22, 47, 16], ⟨137, false, (367043/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 97, 23, 48, 33, 27], ⟨457, true, (130711/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,6, false⟩, [18, 98, 24, 49, 50, 33, 3], ⟨467, false, (263161/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [19, 99, 25, 50, 33, 28], ⟨578, true, (144949/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [84, 48, 19, 104, 116, 76, 44], ⟨26, true, (120023/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,7, false⟩, [85, 49, 20, 105, 80, 114, 19], ⟨67, false, (390593/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [86, 50, 21, 106, 73, 41, 39], ⟨269, true, (62421/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [87, 51, 22, 107, 108, 35], ⟨136, true, (12347/62500)⟩⟩]
def state89 : List Endpoint := [⟨136, true, (12347/62500)⟩, ⟨269, true, (62421/250000)⟩, ⟨67, false, (390593/1000000)⟩, ⟨26, true, (120023/500000)⟩, ⟨578, true, (144949/1000000)⟩, ⟨467, false, (263161/1000000)⟩, ⟨457, true, (130711/1000000)⟩, ⟨137, false, (367043/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [88, 52, 23, 108, 37, 35], ⟨369, true, (92897/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [89, 53, 24, 109, 89], ⟨568, false, (305923/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 106, 108, 8, 62, 81, 14], ⟨67, true, (1107/6250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [11, 84, 105, 107, 79, 31, 117], ⟨237, true, (117423/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [12, 85, 106, 108, 111, 71, 109], ⟨478, true, (21081/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [89, 105, 106, 9, 85, 53, 37], ⟨27, true, (241337/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [90, 106, 107, 10, 75, 76, 122], ⟨17, true, (106191/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [91, 107, 108, 11, 52, 49, 73], ⟨127, true, (204437/1000000)⟩⟩]
def state90 : List Endpoint := [⟨127, true, (204437/1000000)⟩, ⟨17, true, (106191/1000000)⟩, ⟨27, true, (241337/1000000)⟩, ⟨478, true, (21081/200000)⟩, ⟨237, true, (117423/1000000)⟩, ⟨67, true, (1107/6250)⟩, ⟨568, false, (305923/1000000)⟩, ⟨369, true, (92897/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨127, true, (204437/1000000)⟩, ⟨17, true, (106191/1000000)⟩, ⟨27, true, (241337/1000000)⟩, ⟨478, true, (21081/200000)⟩, ⟨237, true, (117423/1000000)⟩, ⟨67, true, (1107/6250)⟩, ⟨568, false, (305923/1000000)⟩, ⟨369, true, (92897/500000)⟩, ⟨136, true, (12347/62500)⟩, ⟨269, true, (62421/250000)⟩, ⟨67, false, (390593/1000000)⟩, ⟨26, true, (120023/500000)⟩, ⟨578, true, (144949/1000000)⟩, ⟨467, false, (263161/1000000)⟩, ⟨457, true, (130711/1000000)⟩, ⟨137, false, (367043/1000000)⟩, ⟨156, false, (429313/1000000)⟩, ⟨267, true, (158189/1000000)⟩, ⟨126, true, (239131/1000000)⟩, ⟨16, true, (5947/50000)⟩, ⟨378, false, (98101/200000)⟩, ⟨179, true, (103219/1000000)⟩, ⟨679, true, (3017/25000)⟩, ⟨169, true, (1963/15625)⟩, ⟨469, true, (63133/250000)⟩, ⟨467, true, (21653/125000)⟩, ⟨146, true, (1367/6250)⟩, ⟨456, true, (225247/1000000)⟩, ⟨367, true, (106799/1000000)⟩, ⟨368, true, (138629/1000000)⟩, ⟨135, false, (285063/500000)⟩, ⟨134, false, (343101/500000)⟩, ⟨13, true, (108909/1000000)⟩, ⟨169, false, (69943/200000)⟩, ⟨158, false, (311601/500000)⟩, ⟨29, true, (151687/1000000)⟩, ⟨359, true, (20107/50000)⟩, ⟨258, true, (487869/1000000)⟩, ⟨34, true, (246529/500000)⟩, ⟨26, false, (171173/500000)⟩, ⟨568, true, (49129/250000)⟩, ⟨689, true, (77619/500000)⟩, ⟨168, true, (28929/250000)⟩, ⟨357, true, (110083/1000000)⟩, ⟨346, true, (23461/200000)⟩, ⟨36, true, (96657/500000)⟩, ⟨178, true, (156801/1000000)⟩, ⟨78, true, (114321/500000)⟩, ⟨46, true, (182439/1000000)⟩, ⟨47, true, (45517/250000)⟩, ⟨268, true, (14857/125000)⟩, ⟨89, true, (6229/20000)⟩, ⟨256, true, (172497/1000000)⟩, ⟨15, false, (427069/1000000)⟩, ⟨139, true, (2841/25000)⟩, ⟨156, true, (10369/31250)⟩, ⟨37, false, (35767/62500)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨49, false, (19083969311/25000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 39, 40, 45, 52, 55, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 79, 85, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [57, 73, 74, 12, 55, 42, 23], ⟨167, true, (152129/1000000)⟩⟩, ⟨.polynomial 0, [12, 49, 86], ⟨24, true, (103097/200000)⟩⟩, ⟨.polynomial 56, [4, 92, 86], ⟨25, true, (427337/1000000)⟩⟩, ⟨.polynomial 1, [14, 91, 53], ⟨28, true, (225951/500000)⟩⟩, ⟨.polynomial 2, [49, 92, 33], ⟨38, true, (424943/1000000)⟩⟩, ⟨.polynomial 102, [54, 95, 19], ⟨45, true, (405779/1000000)⟩⟩, ⟨.polynomial 58, [96, 11, 81], ⟨56, true, (4539/12500)⟩⟩, ⟨.polynomial 123, [97, 54, 19], ⟨58, true, (466591/1000000)⟩⟩]
def state91 : List Endpoint := [⟨58, true, (466591/1000000)⟩, ⟨56, true, (4539/12500)⟩, ⟨45, true, (405779/1000000)⟩, ⟨38, true, (424943/1000000)⟩, ⟨28, true, (225951/500000)⟩, ⟨25, true, (427337/1000000)⟩, ⟨24, true, (103097/200000)⟩, ⟨167, true, (152129/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 60, [93, 26, 34], ⟨124, true, (550851/1000000)⟩⟩, ⟨.polynomial 61, [94, 26, 34], ⟨247, true, (424413/1000000)⟩⟩, ⟨.polynomial 62, [95, 19, 34], ⟨249, true, (37201/62500)⟩⟩, ⟨.polynomial 63, [95, 11, 88], ⟨125, true, (390437/1000000)⟩⟩, ⟨.polynomial 3, [30, 62, 54], ⟨128, true, (473703/1000000)⟩⟩, ⟨.polynomial 124, [63, 22, 54], ⟨289, true, (261889/500000)⟩⟩, ⟨.polynomial 65, [58, 95, 41], ⟨345, true, (13611/31250)⟩⟩, ⟨.polynomial 103, [59, 23, 41], ⟨134, true, (533577/1000000)⟩⟩]
def state92 : List Endpoint := [⟨134, true, (533577/1000000)⟩, ⟨345, true, (13611/31250)⟩, ⟨289, true, (261889/500000)⟩, ⟨128, true, (473703/1000000)⟩, ⟨125, true, (390437/1000000)⟩, ⟨249, true, (37201/62500)⟩, ⟨247, true, (424413/1000000)⟩, ⟨124, true, (550851/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 125, [60, 44, 41], ⟨347, true, (24833/62500)⟩⟩, ⟨.polynomial 66, [61, 24, 41], ⟨349, true, (555631/1000000)⟩⟩, ⟨.polynomial 4, [99, 47, 58], ⟨358, true, (85629/200000)⟩⟩, ⟨.polynomial 67, [27, 48, 61], ⟨138, true, (451897/1000000)⟩⟩, ⟨.polynomial 69, [49, 27, 61], ⟨389, true, (479661/1000000)⟩⟩, ⟨.polynomial 104, [35, 100, 98], ⟨145, true, (316711/1000000)⟩⟩, ⟨.polynomial 70, [99, 97, 21], ⟨156, true, (338129/1000000)⟩⟩, ⟨.polynomial 105, [100, 35, 69], ⟨158, true, (1579/4000)⟩⟩]
def state93 : List Endpoint := [⟨158, true, (1579/4000)⟩, ⟨156, true, (338129/1000000)⟩, ⟨145, true, (316711/1000000)⟩, ⟨389, true, (479661/1000000)⟩, ⟨138, true, (451897/1000000)⟩, ⟨358, true, (85629/200000)⟩, ⟨349, true, (555631/1000000)⟩, ⟨347, true, (24833/62500)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 71, [99, 98, 46], ⟨569, true, (7667/25000)⟩⟩, ⟨.polynomial 72, [37, 99, 98], ⟨589, true, (330949/1000000)⟩⟩, ⟨.polynomial 143, [119, 78, 23, 113, 65], ⟨235, true, (162947/1000000)⟩⟩, ⟨.polynomial 127, [120, 13, 62, 113, 97], ⟨239, true, (113349/1000000)⟩⟩, ⟨.polynomial 151, [66, 82, 60, 10, 59], ⟨39, true, (169839/1000000)⟩⟩, ⟨.polynomial 152, [2, 112, 115, 14, 90], ⟨234, true, (12943/125000)⟩⟩, ⟨.polynomial 76, [112, 59, 111, 10, 91], ⟨136, true, (197799/1000000)⟩⟩, ⟨.polynomial 107, [112, 10, 67, 60, 92], ⟨369, true, (46673/250000)⟩⟩]
def state94 : List Endpoint := [⟨369, true, (46673/250000)⟩, ⟨136, true, (197799/1000000)⟩, ⟨234, true, (12943/125000)⟩, ⟨39, true, (169839/1000000)⟩, ⟨239, true, (113349/1000000)⟩, ⟨235, true, (162947/1000000)⟩, ⟨589, true, (330949/1000000)⟩, ⟨569, true, (7667/25000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 131, [17, 109, 75, 10, 62], ⟨457, true, (661/5000)⟩⟩, ⟨.polynomial 108, [76, 9, 14, 110, 63], ⟨578, true, (7303/50000)⟩⟩, ⟨.polynomial 109, [66, 113, 35, 18, 49], ⟨14, true, (90983/500000)⟩⟩, ⟨.polynomial 11, [67, 111, 124, 117, 88], ⟨139, true, (62361/500000)⟩⟩, ⟨.polynomial 110, [68, 82, 37, 16, 51], ⟨18, true, (88633/500000)⟩⟩, ⟨.polynomial 144, [56, 113, 126, 14, 70], ⟨15, true, (30387/250000)⟩⟩, ⟨.polynomial 79, [22, 59, 2, 117, 53], ⟨149, true, (45413/250000)⟩⟩, ⟨.polynomial 80, [19, 60, 3, 85, 54], ⟨189, true, (90181/500000)⟩⟩]
def state95 : List Endpoint := [⟨189, true, (90181/500000)⟩, ⟨149, true, (45413/250000)⟩, ⟨15, true, (30387/250000)⟩, ⟨18, true, (88633/500000)⟩, ⟨139, true, (62361/500000)⟩, ⟨14, true, (90983/500000)⟩, ⟨578, true, (7303/50000)⟩, ⟨457, true, (661/5000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 112, [3, 69, 128, 20, 109], ⟨168, true, (4721/40000)⟩⟩, ⟨.polynomial 113, [129, 20, 92, 70, 110], ⟨689, true, (77783/500000)⟩⟩, ⟨.polynomial 14, [34, 120, 130, 122, 48], ⟨48, true, (85057/500000)⟩⟩, ⟨.polynomial 132, [123, 2, 121, 19, 49], ⟨148, true, (77941/500000)⟩⟩, ⟨.polynomial 82, [124, 2, 122, 18, 50], ⟨489, true, (147899/1000000)⟩⟩, ⟨.polynomial 138, [80, 6, 134, 34, 112], ⟨129, true, (108611/1000000)⟩⟩, ⟨.polynomial 15, [37, 136, 125, 43, 36, 8, 114], ⟨127, true, (207001/1000000)⟩⟩, ⟨.polynomial 133, [62, 115, 31, 137, 126, 138, 30], ⟨15, false, (403063/1000000)⟩⟩]
def state96 : List Endpoint := [⟨15, false, (403063/1000000)⟩, ⟨127, true, (207001/1000000)⟩, ⟨129, true, (108611/1000000)⟩, ⟨489, true, (147899/1000000)⟩, ⟨148, true, (77941/500000)⟩, ⟨48, true, (85057/500000)⟩, ⟨689, true, (77783/500000)⟩, ⟨168, true, (4721/40000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨15, false, (403063/1000000)⟩, ⟨127, true, (207001/1000000)⟩, ⟨129, true, (108611/1000000)⟩, ⟨489, true, (147899/1000000)⟩, ⟨148, true, (77941/500000)⟩, ⟨48, true, (85057/500000)⟩, ⟨189, true, (90181/500000)⟩, ⟨149, true, (45413/250000)⟩, ⟨15, true, (30387/250000)⟩, ⟨18, true, (88633/500000)⟩, ⟨139, true, (62361/500000)⟩, ⟨14, true, (90983/500000)⟩, ⟨578, true, (7303/50000)⟩, ⟨457, true, (661/5000)⟩, ⟨369, true, (46673/250000)⟩, ⟨136, true, (197799/1000000)⟩, ⟨234, true, (12943/125000)⟩, ⟨39, true, (169839/1000000)⟩, ⟨239, true, (113349/1000000)⟩, ⟨235, true, (162947/1000000)⟩, ⟨569, true, (7667/25000)⟩, ⟨156, true, (338129/1000000)⟩, ⟨145, true, (316711/1000000)⟩, ⟨138, true, (451897/1000000)⟩, ⟨358, true, (85629/200000)⟩, ⟨347, true, (24833/62500)⟩, ⟨134, true, (533577/1000000)⟩, ⟨345, true, (13611/31250)⟩, ⟨128, true, (473703/1000000)⟩, ⟨125, true, (390437/1000000)⟩, ⟨249, true, (37201/62500)⟩, ⟨247, true, (424413/1000000)⟩, ⟨124, true, (550851/1000000)⟩, ⟨58, true, (466591/1000000)⟩, ⟨56, true, (4539/12500)⟩, ⟨45, true, (405779/1000000)⟩, ⟨38, true, (424943/1000000)⟩, ⟨28, true, (225951/500000)⟩, ⟨25, true, (427337/1000000)⟩, ⟨24, true, (103097/200000)⟩, ⟨167, true, (152129/1000000)⟩, ⟨17, true, (106191/1000000)⟩, ⟨27, true, (241337/1000000)⟩, ⟨478, true, (21081/200000)⟩, ⟨237, true, (117423/1000000)⟩, ⟨67, true, (1107/6250)⟩, ⟨568, false, (305923/1000000)⟩, ⟨67, false, (390593/1000000)⟩, ⟨26, true, (120023/500000)⟩, ⟨467, false, (263161/1000000)⟩, ⟨137, false, (367043/1000000)⟩, ⟨156, false, (429313/1000000)⟩, ⟨16, true, (5947/50000)⟩, ⟨378, false, (98101/200000)⟩, ⟨179, true, (103219/1000000)⟩, ⟨679, true, (3017/25000)⟩, ⟨169, true, (1963/15625)⟩, ⟨469, true, (63133/250000)⟩, ⟨146, true, (1367/6250)⟩, ⟨456, true, (225247/1000000)⟩, ⟨368, true, (138629/1000000)⟩, ⟨135, false, (285063/500000)⟩, ⟨134, false, (343101/500000)⟩, ⟨158, false, (311601/500000)⟩, ⟨29, true, (151687/1000000)⟩, ⟨359, true, (20107/50000)⟩, ⟨258, true, (487869/1000000)⟩, ⟨357, true, (110083/1000000)⟩, ⟨346, true, (23461/200000)⟩, ⟨37, false, (35767/62500)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 58, 59, 61, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 82, 83, 84, 85, 91, 92, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 145, [56, 102, 20, 41, 88, 45, 51], ⟨79, true, (141441/1000000)⟩⟩, ⟨.polynomial 17, [20, 101, 94, 38, 100, 34, 82], ⟨256, true, (178231/1000000)⟩⟩, ⟨.polynomial 146, [28, 1, 93, 19, 27, 103, 52], ⟨49, true, (174661/500000)⟩⟩, ⟨.polynomial 134, [95, 102, 27, 100, 98, 1, 79], ⟨268, true, (121311/1000000)⟩⟩, ⟨.polynomial 148, [89, 30, 10, 29, 58, 99, 79], ⟨178, true, (32973/200000)⟩⟩, ⟨.polynomial 25, [16, 72, 96, 108, 46, 32, 66], ⟨47, true, (191691/1000000)⟩⟩, ⟨.polynomial 26, [96, 109, 106, 33, 11, 99, 80], ⟨46, true, (92393/500000)⟩⟩, ⟨.polynomial 139, [48, 31, 2, 110, 16, 74, 68], ⟨78, true, (247693/1000000)⟩⟩]
def state97 : List Endpoint := [⟨78, true, (247693/1000000)⟩, ⟨46, true, (92393/500000)⟩, ⟨47, true, (191691/1000000)⟩, ⟨178, true, (32973/200000)⟩, ⟨268, true, (121311/1000000)⟩, ⟨49, true, (174661/500000)⟩, ⟨256, true, (178231/1000000)⟩, ⟨79, true, (141441/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 153, [17, 73, 14, 111, 109, 32, 69], ⟨89, true, (85291/250000)⟩⟩, ⟨.polynomial 27, [41, 102, 67, 28, 106, 103, 85], ⟨126, true, (242477/1000000)⟩⟩, ⟨.polynomial 28, [107, 75, 67, 29, 40, 103, 86], ⟨269, true, (249747/1000000)⟩⟩, ⟨.polynomial 149, [50, 104, 46, 110, 49, 79, 89], ⟨36, true, (9841/50000)⟩⟩, ⟨.polynomial 86, [117, 102, 110, 5, 48, 109, 94], ⟨346, true, (29481/250000)⟩⟩, ⟨.polynomial 87, [118, 25, 111, 115, 49, 109, 95], ⟨357, true, (4457/40000)⟩⟩, ⟨.polynomial 115, [46, 114, 25, 10, 118, 104, 98], ⟨168, true, (60611/500000)⟩⟩, ⟨.polynomial 141, [46, 115, 9, 11, 57, 105, 99], ⟨678, true, (125979/1000000)⟩⟩]
def state98 : List Endpoint := [⟨678, true, (125979/1000000)⟩, ⟨168, true, (60611/500000)⟩, ⟨357, true, (4457/40000)⟩, ⟨346, true, (29481/250000)⟩, ⟨36, true, (9841/50000)⟩, ⟨269, true, (249747/1000000)⟩, ⟨126, true, (242477/1000000)⟩, ⟨89, true, (85291/250000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 90, [46, 116, 13, 12, 80, 106, 100], ⟨689, true, (41357/250000)⟩⟩, ⟨.polynomial 91, [44, 2, 39, 77, 111, 107, 79], ⟨568, true, (203789/1000000)⟩⟩, ⟨.polynomial 142, [26, 73, 70, 104, 52, 72, 69], ⟨79, true, (36809/250000)⟩⟩, ⟨.polynomial 34, [48, 104, 47, 105, 85, 73, 82], ⟨279, true, (209759/1000000)⟩⟩, ⟨.polynomial 93, [114, 105, 43, 106, 44, 74, 83], ⟨379, true, (103783/500000)⟩⟩, ⟨.polynomial 36, [103, 121, 17], ⟨26, false, (339891/1000000)⟩⟩, ⟨.polynomial 36, [70, 122, 18], ⟨28, true, (454357/1000000)⟩⟩, ⟨.polynomial 150, [11, 16, 10], ⟨34, true, (49953/100000)⟩⟩]
def state99 : List Endpoint := [⟨34, true, (49953/100000)⟩, ⟨28, true, (454357/1000000)⟩, ⟨26, false, (339891/1000000)⟩, ⟨379, true, (103783/500000)⟩, ⟨279, true, (209759/1000000)⟩, ⟨79, true, (36809/250000)⟩, ⟨568, true, (203789/1000000)⟩, ⟨689, true, (41357/250000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨34, true, (49953/100000)⟩, ⟨28, true, (454357/1000000)⟩, ⟨26, false, (339891/1000000)⟩, ⟨379, true, (103783/500000)⟩, ⟨279, true, (209759/1000000)⟩, ⟨79, true, (36809/250000)⟩, ⟨568, true, (203789/1000000)⟩, ⟨689, true, (41357/250000)⟩, ⟨678, true, (125979/1000000)⟩, ⟨168, true, (60611/500000)⟩, ⟨357, true, (4457/40000)⟩, ⟨346, true, (29481/250000)⟩, ⟨36, true, (9841/50000)⟩, ⟨269, true, (249747/1000000)⟩, ⟨126, true, (242477/1000000)⟩, ⟨89, true, (85291/250000)⟩, ⟨78, true, (247693/1000000)⟩, ⟨46, true, (92393/500000)⟩, ⟨47, true, (191691/1000000)⟩, ⟨178, true, (32973/200000)⟩, ⟨268, true, (121311/1000000)⟩, ⟨49, true, (174661/500000)⟩, ⟨256, true, (178231/1000000)⟩, ⟨15, false, (403063/1000000)⟩, ⟨127, true, (207001/1000000)⟩, ⟨129, true, (108611/1000000)⟩, ⟨489, true, (147899/1000000)⟩, ⟨148, true, (77941/500000)⟩, ⟨189, true, (90181/500000)⟩, ⟨149, true, (45413/250000)⟩, ⟨15, true, (30387/250000)⟩, ⟨18, true, (88633/500000)⟩, ⟨139, true, (62361/500000)⟩, ⟨14, true, (90983/500000)⟩, ⟨578, true, (7303/50000)⟩, ⟨457, true, (661/5000)⟩, ⟨369, true, (46673/250000)⟩, ⟨136, true, (197799/1000000)⟩, ⟨234, true, (12943/125000)⟩, ⟨239, true, (113349/1000000)⟩, ⟨235, true, (162947/1000000)⟩, ⟨156, true, (338129/1000000)⟩, ⟨247, true, (424413/1000000)⟩, ⟨56, true, (4539/12500)⟩, ⟨25, true, (427337/1000000)⟩, ⟨167, true, (152129/1000000)⟩, ⟨27, true, (241337/1000000)⟩, ⟨478, true, (21081/200000)⟩, ⟨237, true, (117423/1000000)⟩, ⟨568, false, (305923/1000000)⟩, ⟨67, false, (390593/1000000)⟩, ⟨26, true, (120023/500000)⟩, ⟨467, false, (263161/1000000)⟩, ⟨156, false, (429313/1000000)⟩, ⟨378, false, (98101/200000)⟩, ⟨469, true, (63133/250000)⟩, ⟨146, true, (1367/6250)⟩, ⟨456, true, (225247/1000000)⟩, ⟨368, true, (138629/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨259, false, (164299/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 55, 58, 62, 64, 66, 67, 68, 70, 71, 72, 73, 75, 77, 81, 82, 83, 84, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 37, [12, 90, 58], ⟨38, true, (428449/1000000)⟩⟩, ⟨.polynomial 38, [19, 93, 36], ⟨45, true, (416891/1000000)⟩⟩, ⟨.polynomial 95, [89, 24, 59], ⟨245, true, (248239/500000)⟩⟩, ⟨.polynomial 96, [90, 17, 59], ⟨124, true, (554197/1000000)⟩⟩, ⟨.polynomial 154, [91, 17, 59], ⟨249, true, (595279/1000000)⟩⟩, ⟨.polynomial 40, [91, 29, 84], ⟨125, true, (393001/1000000)⟩⟩, ⟨.polynomial 41, [28, 26, 12], ⟨258, true, (503331/1000000)⟩⟩, ⟨.polynomial 42, [93, 11, 83], ⟨259, true, (395759/1000000)⟩⟩]
def state100 : List Endpoint := [⟨259, true, (395759/1000000)⟩, ⟨258, true, (503331/1000000)⟩, ⟨125, true, (393001/1000000)⟩, ⟨249, true, (595279/1000000)⟩, ⟨124, true, (554197/1000000)⟩, ⟨245, true, (248239/500000)⟩, ⟨45, true, (416891/1000000)⟩, ⟨38, true, (428449/1000000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 43, [22, 28, 17], ⟨128, true, (48501/100000)⟩⟩, ⟨.polynomial 44, [29, 22, 16], ⟨289, true, (268243/500000)⟩⟩, ⟨.polynomial 45, [21, 93, 67], ⟨345, true, (436171/1000000)⟩⟩, ⟨.polynomial 45, [77, 22, 94], ⟨456, false, (325231/1000000)⟩⟩, ⟨.polynomial 97, [23, 49, 68], ⟨134, true, (534443/1000000)⟩⟩, ⟨.polynomial 46, [96, 71, 19], ⟨358, true, (217709/500000)⟩⟩, ⟨.polynomial 47, [24, 17, 90], ⟨359, true, (411991/1000000)⟩⟩, ⟨.polynomial 48, [52, 73, 24], ⟨138, true, (9153/20000)⟩⟩]
def state101 : List Endpoint := [⟨138, true, (9153/20000)⟩, ⟨359, true, (411991/1000000)⟩, ⟨358, true, (217709/500000)⟩, ⟨134, true, (534443/1000000)⟩, ⟨456, false, (325231/1000000)⟩, ⟨345, true, (436171/1000000)⟩, ⟨289, true, (268243/500000)⟩, ⟨128, true, (48501/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 49, [74, 52, 23], ⟨389, true, (490749/1000000)⟩⟩, ⟨.polynomial 98, [52, 98, 96], ⟨145, true, (1591/5000)⟩⟩, ⟨.polynomial 119, [97, 52, 37], ⟨158, true, (16157/40000)⟩⟩, ⟨.polynomial 50, [63, 86], ⟨29, true, (152807/1000000)⟩⟩, ⟨.polynomial 155, [72, 70], ⟨47, false, (425697/1000000)⟩⟩, ⟨.polynomial 135, [74, 70], ⟨158, false, (612469/1000000)⟩⟩, ⟨.polynomial 120, [6, 76], ⟨137, true, (238217/1000000)⟩⟩, ⟨.polynomial 122, [61], ⟨123, true, (12943/125000)⟩⟩]
def state102 : List Endpoint := [⟨123, true, (12943/125000)⟩, ⟨137, true, (238217/1000000)⟩, ⟨158, false, (612469/1000000)⟩, ⟨47, false, (425697/1000000)⟩, ⟨29, true, (152807/1000000)⟩, ⟨158, true, (16157/40000)⟩, ⟨145, true, (1591/5000)⟩, ⟨389, true, (490749/1000000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 137, [54], ⟨13, true, (30387/250000)⟩⟩, ⟨.polynomial 54, [7], ⟨134, false, (3409/5000)⟩⟩, ⟨.polynomial 54, [13], ⟨145, false, (465557/1000000)⟩⟩, ⟨.polynomial 55, [16], ⟨135, false, (563829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [102, 115, 45, 79, 27, 116, 113], ⟨368, true, (27829/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [102, 115, 121, 75, 30, 98], ⟨78, false, (102623/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [103, 116, 122, 76, 42, 119, 113], ⟨367, true, (107281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [103, 51, 121, 82, 29, 28, 113], ⟨456, true, (57901/250000)⟩⟩]
def state103 : List Endpoint := [⟨456, true, (57901/250000)⟩, ⟨367, true, (107281/1000000)⟩, ⟨78, false, (102623/200000)⟩, ⟨368, true, (27829/200000)⟩, ⟨135, false, (563829/1000000)⟩, ⟨145, false, (465557/1000000)⟩, ⟨134, false, (3409/5000)⟩, ⟨13, true, (30387/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [104, 52, 122, 83, 65, 28, 59], ⟨146, true, (14277/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [105, 53, 123, 84, 51, 75, 80], ⟨467, true, (5557/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [106, 54, 124, 85, 55, 29, 60], ⟨469, true, (267063/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [107, 55, 125, 86, 126, 60, 63], ⟨169, true, (133459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [107, 7, 126, 48, 41, 39, 111], ⟨679, true, (25051/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [107, 72, 129, 55, 128, 66, 115], ⟨179, true, (104971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [107, 72, 54, 130, 109, 102], ⟨378, false, (489863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [107, 7, 61, 126, 127, 124, 25], ⟨368, true, (139151/1000000)⟩⟩]
def state104 : List Endpoint := [⟨368, true, (139151/1000000)⟩, ⟨378, false, (489863/1000000)⟩, ⟨179, true, (104971/1000000)⟩, ⟨679, true, (25051/200000)⟩, ⟨169, true, (133459/1000000)⟩, ⟨469, true, (267063/1000000)⟩, ⟨467, true, (5557/31250)⟩, ⟨146, true, (14277/62500)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨368, true, (139151/1000000)⟩, ⟨378, false, (489863/1000000)⟩, ⟨179, true, (104971/1000000)⟩, ⟨679, true, (25051/200000)⟩, ⟨169, true, (133459/1000000)⟩, ⟨469, true, (267063/1000000)⟩, ⟨467, true, (5557/31250)⟩, ⟨146, true, (14277/62500)⟩, ⟨456, true, (57901/250000)⟩, ⟨367, true, (107281/1000000)⟩, ⟨78, false, (102623/200000)⟩, ⟨135, false, (563829/1000000)⟩, ⟨145, false, (465557/1000000)⟩, ⟨134, false, (3409/5000)⟩, ⟨13, true, (30387/250000)⟩, ⟨123, true, (12943/125000)⟩, ⟨137, true, (238217/1000000)⟩, ⟨158, false, (612469/1000000)⟩, ⟨47, false, (425697/1000000)⟩, ⟨29, true, (152807/1000000)⟩, ⟨158, true, (16157/40000)⟩, ⟨145, true, (1591/5000)⟩, ⟨389, true, (490749/1000000)⟩, ⟨138, true, (9153/20000)⟩, ⟨359, true, (411991/1000000)⟩, ⟨358, true, (217709/500000)⟩, ⟨456, false, (325231/1000000)⟩, ⟨345, true, (436171/1000000)⟩, ⟨289, true, (268243/500000)⟩, ⟨128, true, (48501/100000)⟩, ⟨259, true, (395759/1000000)⟩, ⟨258, true, (503331/1000000)⟩, ⟨125, true, (393001/1000000)⟩, ⟨124, true, (554197/1000000)⟩, ⟨34, true, (49953/100000)⟩, ⟨28, true, (454357/1000000)⟩, ⟨26, false, (339891/1000000)⟩, ⟨379, true, (103783/500000)⟩, ⟨568, true, (203789/1000000)⟩, ⟨689, true, (41357/250000)⟩, ⟨678, true, (125979/1000000)⟩, ⟨168, true, (60611/500000)⟩, ⟨357, true, (4457/40000)⟩, ⟨346, true, (29481/250000)⟩, ⟨36, true, (9841/50000)⟩, ⟨89, true, (85291/250000)⟩, ⟨78, true, (247693/1000000)⟩, ⟨46, true, (92393/500000)⟩, ⟨47, true, (191691/1000000)⟩, ⟨178, true, (32973/200000)⟩, ⟨268, true, (121311/1000000)⟩, ⟨256, true, (178231/1000000)⟩, ⟨15, false, (403063/1000000)⟩, ⟨129, true, (108611/1000000)⟩, ⟨148, true, (77941/500000)⟩, ⟨149, true, (45413/250000)⟩, ⟨15, true, (30387/250000)⟩, ⟨18, true, (88633/500000)⟩, ⟨139, true, (62361/500000)⟩, ⟨14, true, (90983/500000)⟩, ⟨239, true, (113349/1000000)⟩, ⟨235, true, (162947/1000000)⟩, ⟨156, true, (338129/1000000)⟩, ⟨247, true, (424413/1000000)⟩, ⟨56, true, (4539/12500)⟩, ⟨25, true, (427337/1000000)⟩, ⟨167, true, (152129/1000000)⟩, ⟨237, true, (117423/1000000)⟩, ⟨37, false, (35767/62500)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (7225362223/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 62, 63, 65, 67, 69, 70, 71, 72, 73, 79, 80, 81, 82, 83, 84, 85, 88, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [75, 8, 91, 43, 14, 59, 56], ⟨16, true, (132027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [76, 9, 92, 44, 16, 34, 33], ⟨126, true, (245377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [77, 10, 93, 45, 69, 65, 96], ⟨267, true, (40259/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [78, 11, 94, 46, 16, 24], ⟨146, false, (343593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [79, 12, 95, 47, 15, 16], ⟨156, false, (422773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [16, 92, 21, 47, 16], ⟨137, false, (89851/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 93, 22, 48, 33, 27], ⟨457, true, (67413/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,6, false⟩, [18, 94, 23, 49, 50, 33, 3], ⟨467, false, (259711/1000000)⟩⟩]
def state105 : List Endpoint := [⟨467, false, (259711/1000000)⟩, ⟨457, true, (67413/500000)⟩, ⟨137, false, (89851/250000)⟩, ⟨156, false, (422773/1000000)⟩, ⟨146, false, (343593/1000000)⟩, ⟨267, true, (40259/250000)⟩, ⟨126, true, (245377/1000000)⟩, ⟨16, true, (132027/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [19, 95, 24, 50, 33, 28], ⟨578, true, (151643/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [82, 47, 9, 100, 112, 74, 44], ⟨26, true, (242063/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,7, false⟩, [83, 48, 10, 101, 78, 110, 20], ⟨67, false, (15593/40000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [84, 49, 11, 102, 71, 41, 39], ⟨269, true, (259659/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [85, 50, 12, 103, 104, 35], ⟨136, true, (39849/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [86, 51, 13, 104, 37, 35], ⟨369, true, (191551/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [87, 52, 14, 105, 87], ⟨568, false, (305401/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [27, 102, 104, 8, 49, 116, 29], ⟨37, true, (265147/1000000)⟩⟩]
def state106 : List Endpoint := [⟨37, true, (265147/1000000)⟩, ⟨568, false, (305401/1000000)⟩, ⟨369, true, (191551/1000000)⟩, ⟨136, true, (39849/200000)⟩, ⟨269, true, (259659/1000000)⟩, ⟨67, false, (15593/40000)⟩, ⟨26, true, (242063/1000000)⟩, ⟨578, true, (151643/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 103, 105, 9, 63, 80, 15], ⟨67, true, (188729/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [12, 83, 102, 104, 82, 119, 7], ⟨27, true, (15381/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [13, 84, 103, 105, 79, 33, 115], ⟨237, true, (15061/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [14, 85, 104, 106, 109, 73, 107], ⟨478, true, (6677/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [89, 103, 104, 11, 76, 77, 119], ⟨17, true, (110741/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [90, 104, 105, 12, 53, 50, 74], ⟨127, true, (212527/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [91, 105, 106, 13, 84, 63, 26], ⟨167, true, (15847/100000)⟩⟩, ⟨.polynomial 0, [13, 70, 118], ⟨24, true, (519849/1000000)⟩⟩]
def state107 : List Endpoint := [⟨24, true, (519849/1000000)⟩, ⟨167, true, (15847/100000)⟩, ⟨127, true, (212527/1000000)⟩, ⟨17, true, (110741/1000000)⟩, ⟨478, true, (6677/62500)⟩, ⟨237, true, (15061/125000)⟩, ⟨27, true, (15381/62500)⟩, ⟨67, true, (188729/1000000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨24, true, (519849/1000000)⟩, ⟨167, true, (15847/100000)⟩, ⟨127, true, (212527/1000000)⟩, ⟨17, true, (110741/1000000)⟩, ⟨478, true, (6677/62500)⟩, ⟨237, true, (15061/125000)⟩, ⟨27, true, (15381/62500)⟩, ⟨67, true, (188729/1000000)⟩, ⟨37, true, (265147/1000000)⟩, ⟨568, false, (305401/1000000)⟩, ⟨369, true, (191551/1000000)⟩, ⟨136, true, (39849/200000)⟩, ⟨269, true, (259659/1000000)⟩, ⟨67, false, (15593/40000)⟩, ⟨26, true, (242063/1000000)⟩, ⟨578, true, (151643/1000000)⟩, ⟨467, false, (259711/1000000)⟩, ⟨457, true, (67413/500000)⟩, ⟨137, false, (89851/250000)⟩, ⟨156, false, (422773/1000000)⟩, ⟨146, false, (343593/1000000)⟩, ⟨267, true, (40259/250000)⟩, ⟨126, true, (245377/1000000)⟩, ⟨16, true, (132027/1000000)⟩, ⟨368, true, (139151/1000000)⟩, ⟨378, false, (489863/1000000)⟩, ⟨179, true, (104971/1000000)⟩, ⟨679, true, (25051/200000)⟩, ⟨169, true, (133459/1000000)⟩, ⟨469, true, (267063/1000000)⟩, ⟨467, true, (5557/31250)⟩, ⟨146, true, (14277/62500)⟩, ⟨456, true, (57901/250000)⟩, ⟨367, true, (107281/1000000)⟩, ⟨135, false, (563829/1000000)⟩, ⟨134, false, (3409/5000)⟩, ⟨13, true, (30387/250000)⟩, ⟨158, false, (612469/1000000)⟩, ⟨47, false, (425697/1000000)⟩, ⟨29, true, (152807/1000000)⟩, ⟨359, true, (411991/1000000)⟩, ⟨258, true, (503331/1000000)⟩, ⟨34, true, (49953/100000)⟩, ⟨26, false, (339891/1000000)⟩, ⟨379, true, (103783/500000)⟩, ⟨568, true, (203789/1000000)⟩, ⟨689, true, (41357/250000)⟩, ⟨678, true, (125979/1000000)⟩, ⟨168, true, (60611/500000)⟩, ⟨357, true, (4457/40000)⟩, ⟨346, true, (29481/250000)⟩, ⟨36, true, (9841/50000)⟩, ⟨89, true, (85291/250000)⟩, ⟨78, true, (247693/1000000)⟩, ⟨47, true, (191691/1000000)⟩, ⟨178, true, (32973/200000)⟩, ⟨268, true, (121311/1000000)⟩, ⟨256, true, (178231/1000000)⟩, ⟨15, false, (403063/1000000)⟩, ⟨149, true, (45413/250000)⟩, ⟨139, true, (62361/500000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 41, 42, 43, 48, 55, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 79, 82, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 56, [6, 92, 86], ⟨25, true, (13503/31250)⟩⟩, ⟨.polynomial 1, [15, 91, 57], ⟨28, true, (228187/500000)⟩⟩, ⟨.polynomial 156, [10, 94, 51], ⟨35, true, (117393/250000)⟩⟩, ⟨.polynomial 2, [54, 93, 27], ⟨38, true, (428971/1000000)⟩⟩, ⟨.polynomial 102, [58, 96, 21], ⟨45, true, (419517/1000000)⟩⟩, ⟨.polynomial 58, [97, 12, 82], ⟨56, true, (374729/1000000)⟩⟩, ⟨.polynomial 123, [98, 59, 21], ⟨58, true, (30771/62500)⟩⟩, ⟨.polynomial 60, [94, 29, 38], ⟨124, true, (566809/1000000)⟩⟩]
def state108 : List Endpoint := [⟨124, true, (566809/1000000)⟩, ⟨58, true, (30771/62500)⟩, ⟨56, true, (374729/1000000)⟩, ⟨45, true, (419517/1000000)⟩, ⟨38, true, (428971/1000000)⟩, ⟨35, true, (117393/250000)⟩, ⟨28, true, (228187/500000)⟩, ⟨25, true, (13503/31250)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 61, [95, 29, 38], ⟨247, true, (21593/50000)⟩⟩, ⟨.polynomial 62, [96, 21, 38], ⟨249, true, (309861/500000)⟩⟩, ⟨.polynomial 63, [96, 12, 89], ⟨125, true, (398527/1000000)⟩⟩, ⟨.polynomial 3, [33, 67, 59], ⟨128, true, (48791/100000)⟩⟩, ⟨.polynomial 124, [68, 24, 58], ⟨289, true, (273199/500000)⟩⟩, ⟨.polynomial 65, [63, 96, 45], ⟨345, true, (13829/31250)⟩⟩, ⟨.polynomial 103, [64, 25, 45], ⟨134, true, (545601/1000000)⟩⟩, ⟨.polynomial 125, [65, 48, 45], ⟨347, true, (403029/1000000)⟩⟩]
def state109 : List Endpoint := [⟨347, true, (403029/1000000)⟩, ⟨134, true, (545601/1000000)⟩, ⟨345, true, (13829/31250)⟩, ⟨289, true, (273199/500000)⟩, ⟨128, true, (48791/100000)⟩, ⟨125, true, (398527/1000000)⟩, ⟨249, true, (309861/500000)⟩, ⟨247, true, (21593/50000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 66, [66, 26, 45], ⟨349, true, (288269/500000)⟩⟩, ⟨.polynomial 4, [100, 41, 62], ⟨358, true, (21797/50000)⟩⟩, ⟨.polynomial 67, [29, 42, 66], ⟨138, true, (229809/500000)⟩⟩, ⟨.polynomial 68, [52, 43, 66], ⟨378, true, (372411/1000000)⟩⟩, ⟨.polynomial 69, [44, 30, 66], ⟨389, true, (49613/100000)⟩⟩, ⟨.polynomial 104, [38, 102, 100], ⟨145, true, (160413/500000)⟩⟩, ⟨.polynomial 70, [101, 99, 23], ⟨156, true, (34447/100000)⟩⟩, ⟨.polynomial 70, [42, 100, 24], ⟨157, false, (171303/1000000)⟩⟩]
def state110 : List Endpoint := [⟨157, false, (171303/1000000)⟩, ⟨156, true, (34447/100000)⟩, ⟨145, true, (160413/500000)⟩, ⟨389, true, (49613/100000)⟩, ⟨378, true, (372411/1000000)⟩, ⟨138, true, (229809/500000)⟩, ⟨358, true, (21797/50000)⟩, ⟨349, true, (288269/500000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 105, [103, 39, 79], ⟨158, true, (102377/250000)⟩⟩, ⟨.polynomial 71, [102, 101, 52], ⟨569, true, (62251/200000)⟩⟩, ⟨.polynomial 72, [41, 102, 101], ⟨589, true, (337643/1000000)⟩⟩, ⟨.polynomial 143, [121, 84, 26, 116, 70], ⟨235, true, (33399/200000)⟩⟩, ⟨.polynomial 127, [122, 15, 67, 116, 100], ⟨239, true, (29333/250000)⟩⟩, ⟨.polynomial 151, [71, 89, 65, 12, 64], ⟨39, true, (194161/1000000)⟩⟩, ⟨.polynomial 152, [2, 115, 118, 16, 95], ⟨234, true, (105451/1000000)⟩⟩, ⟨.polynomial 76, [115, 55, 114, 12, 96], ⟨136, true, (39917/200000)⟩⟩]
def state111 : List Endpoint := [⟨136, true, (39917/200000)⟩, ⟨234, true, (105451/1000000)⟩, ⟨39, true, (194161/1000000)⟩, ⟨239, true, (29333/250000)⟩, ⟨235, true, (33399/200000)⟩, ⟨589, true, (337643/1000000)⟩, ⟨569, true, (62251/200000)⟩, ⟨158, true, (102377/250000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 107, [115, 11, 72, 56, 97], ⟨369, true, (192481/1000000)⟩⟩, ⟨.polynomial 157, [51, 96, 14, 77, 13], ⟨139, false, (40973/100000)⟩⟩, ⟨.polynomial 158, [72, 69, 76, 115, 18], ⟨14, false, (7561/12500)⟩⟩, ⟨.polynomial 131, [21, 114, 84, 13, 69], ⟨457, true, (68197/500000)⟩⟩, ⟨.polynomial 108, [85, 11, 18, 115, 70], ⟨578, true, (152833/1000000)⟩⟩, ⟨.polynomial 10, [130, 96, 128, 29, 2], ⟨129, true, (4603/40000)⟩⟩, ⟨.polynomial 109, [74, 119, 41, 23, 56], ⟨14, true, (49891/250000)⟩⟩, ⟨.polynomial 11, [75, 117, 130, 123, 5], ⟨15, true, (132869/1000000)⟩⟩]
def state112 : List Endpoint := [⟨15, true, (132869/1000000)⟩, ⟨14, true, (49891/250000)⟩, ⟨129, true, (4603/40000)⟩, ⟨578, true, (152833/1000000)⟩, ⟨457, true, (68197/500000)⟩, ⟨14, false, (7561/12500)⟩, ⟨139, false, (40973/100000)⟩, ⟨369, true, (192481/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.polynomial 11, [76, 118, 131, 124, 98], ⟨139, true, (135067/1000000)⟩⟩, ⟨.polynomial 110, [77, 96, 44, 22, 59], ⟨18, true, (1579/8000)⟩⟩, ⟨.polynomial 79, [27, 68, 1, 123, 60], ⟨149, true, (194303/1000000)⟩⟩, ⟨.polynomial 80, [24, 69, 2, 98, 61], ⟨189, true, (98099/500000)⟩⟩, ⟨.polynomial 159, [2, 100, 134, 32, 116], ⟨168, true, (125079/1000000)⟩⟩, ⟨.polynomial 160, [135, 32, 97, 101, 117], ⟨689, true, (166369/1000000)⟩⟩, ⟨.polynomial 14, [39, 126, 136, 128, 55], ⟨48, true, (35649/200000)⟩⟩, ⟨.polynomial 132, [129, 2, 127, 22, 56], ⟨148, true, (162791/1000000)⟩⟩]
def state113 : List Endpoint := [⟨148, true, (162791/1000000)⟩, ⟨48, true, (35649/200000)⟩, ⟨689, true, (166369/1000000)⟩, ⟨168, true, (125079/1000000)⟩, ⟨189, true, (98099/500000)⟩, ⟨149, true, (194303/1000000)⟩, ⟨18, true, (1579/8000)⟩, ⟨139, true, (135067/1000000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨148, true, (162791/1000000)⟩, ⟨48, true, (35649/200000)⟩, ⟨689, true, (166369/1000000)⟩, ⟨189, true, (98099/500000)⟩, ⟨149, true, (194303/1000000)⟩, ⟨18, true, (1579/8000)⟩, ⟨139, true, (135067/1000000)⟩, ⟨15, true, (132869/1000000)⟩, ⟨14, true, (49891/250000)⟩, ⟨129, true, (4603/40000)⟩, ⟨578, true, (152833/1000000)⟩, ⟨457, true, (68197/500000)⟩, ⟨369, true, (192481/1000000)⟩, ⟨136, true, (39917/200000)⟩, ⟨234, true, (105451/1000000)⟩, ⟨39, true, (194161/1000000)⟩, ⟨239, true, (29333/250000)⟩, ⟨235, true, (33399/200000)⟩, ⟨589, true, (337643/1000000)⟩, ⟨569, true, (62251/200000)⟩, ⟨157, false, (171303/1000000)⟩, ⟨156, true, (34447/100000)⟩, ⟨145, true, (160413/500000)⟩, ⟨138, true, (229809/500000)⟩, ⟨358, true, (21797/50000)⟩, ⟨347, true, (403029/1000000)⟩, ⟨134, true, (545601/1000000)⟩, ⟨345, true, (13829/31250)⟩, ⟨128, true, (48791/100000)⟩, ⟨125, true, (398527/1000000)⟩, ⟨249, true, (309861/500000)⟩, ⟨247, true, (21593/50000)⟩, ⟨124, true, (566809/1000000)⟩, ⟨58, true, (30771/62500)⟩, ⟨56, true, (374729/1000000)⟩, ⟨45, true, (419517/1000000)⟩, ⟨38, true, (428971/1000000)⟩, ⟨35, true, (117393/250000)⟩, ⟨28, true, (228187/500000)⟩, ⟨25, true, (13503/31250)⟩, ⟨24, true, (519849/1000000)⟩, ⟨167, true, (15847/100000)⟩, ⟨17, true, (110741/1000000)⟩, ⟨478, true, (6677/62500)⟩, ⟨237, true, (15061/125000)⟩, ⟨27, true, (15381/62500)⟩, ⟨67, true, (188729/1000000)⟩, ⟨37, true, (265147/1000000)⟩, ⟨568, false, (305401/1000000)⟩, ⟨67, false, (15593/40000)⟩, ⟨26, true, (242063/1000000)⟩, ⟨467, false, (259711/1000000)⟩, ⟨137, false, (89851/250000)⟩, ⟨156, false, (422773/1000000)⟩, ⟨146, false, (343593/1000000)⟩, ⟨16, true, (132027/1000000)⟩, ⟨368, true, (139151/1000000)⟩, ⟨378, false, (489863/1000000)⟩, ⟨179, true, (104971/1000000)⟩, ⟨679, true, (25051/200000)⟩, ⟨169, true, (133459/1000000)⟩, ⟨469, true, (267063/1000000)⟩, ⟨146, true, (14277/62500)⟩, ⟨456, true, (57901/250000)⟩, ⟨135, false, (563829/1000000)⟩, ⟨134, false, (3409/5000)⟩, ⟨13, true, (30387/250000)⟩, ⟨158, false, (612469/1000000)⟩, ⟨359, true, (411991/1000000)⟩, ⟨258, true, (503331/1000000)⟩, ⟨357, true, (4457/40000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 61, 62, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 88, 89, 97, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.polynomial 82, [92, 2, 90, 18, 48], ⟨489, true, (3837/25000)⟩⟩, ⟨.polynomial 133, [53, 81, 27, 103, 92, 38, 26], ⟨15, false, (94971/250000)⟩⟩, ⟨.polynomial 145, [62, 104, 21, 44, 90, 48, 55], ⟨79, true, (152403/1000000)⟩⟩, ⟨.polynomial 161, [17, 103, 100, 39, 102, 4, 85], ⟨346, true, (119591/1000000)⟩⟩, ⟨.polynomial 17, [21, 104, 97, 42, 103, 37, 85], ⟨256, true, (91939/500000)⟩⟩, ⟨.polynomial 146, [31, 2, 96, 20, 30, 106, 57], ⟨49, true, (12059/31250)⟩⟩, ⟨.polynomial 134, [98, 105, 30, 103, 101, 1, 83], ⟨268, true, (123643/1000000)⟩⟩, ⟨.polynomial 148, [92, 33, 10, 32, 65, 102, 83], ⟨178, true, (87907/500000)⟩⟩]
def state114 : List Endpoint := [⟨178, true, (87907/500000)⟩, ⟨268, true, (123643/1000000)⟩, ⟨49, true, (12059/31250)⟩, ⟨256, true, (91939/500000)⟩, ⟨346, true, (119591/1000000)⟩, ⟨79, true, (152403/1000000)⟩, ⟨15, false, (94971/250000)⟩, ⟨489, true, (3837/25000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 25, [16, 78, 99, 45, 50, 35, 72], ⟨47, true, (203807/1000000)⟩⟩, ⟨.polynomial 26, [99, 46, 109, 36, 10, 102, 84], ⟨46, true, (47159/250000)⟩⟩, ⟨.polynomial 139, [52, 34, 2, 47, 15, 80, 74], ⟨78, true, (5421/20000)⟩⟩, ⟨.polynomial 27, [43, 104, 73, 28, 108, 105, 88], ⟨126, true, (124961/500000)⟩⟩, ⟨.polynomial 28, [109, 80, 73, 29, 42, 105, 89], ⟨269, true, (262139/1000000)⟩⟩, ⟨.polynomial 149, [53, 106, 48, 112, 52, 9, 91], ⟨36, true, (201501/1000000)⟩⟩, ⟨.polynomial 162, [80, 75, 20, 4, 115, 10, 68], ⟨39, true, (200997/1000000)⟩⟩, ⟨.polynomial 87, [119, 25, 113, 117, 51, 111, 97], ⟨357, true, (56619/500000)⟩⟩]
def state115 : List Endpoint := [⟨357, true, (56619/500000)⟩, ⟨39, true, (200997/1000000)⟩, ⟨36, true, (201501/1000000)⟩, ⟨269, true, (262139/1000000)⟩, ⟨126, true, (124961/500000)⟩, ⟨78, true, (5421/20000)⟩, ⟨46, true, (47159/250000)⟩, ⟨47, true, (203807/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 163, [119, 102, 25, 118, 117, 112, 36], ⟨29, true, (40863/250000)⟩⟩, ⟨.polynomial 164, [56, 9, 86, 59, 55, 106, 96], ⟨127, true, (219307/1000000)⟩⟩, ⟨.polynomial 115, [50, 118, 26, 11, 121, 108, 102], ⟨168, true, (127263/1000000)⟩⟩, ⟨.polynomial 141, [50, 119, 10, 12, 64, 109, 103], ⟨678, true, (16317/125000)⟩⟩, ⟨.polynomial 90, [50, 120, 14, 13, 3, 110, 104], ⟨689, true, (17831/100000)⟩⟩, ⟨.polynomial 91, [48, 2, 43, 77, 115, 111, 86], ⟨568, true, (52837/250000)⟩⟩, ⟨.polynomial 142, [29, 81, 77, 108, 56, 80, 75], ⟨79, true, (161449/1000000)⟩⟩, ⟨.polynomial 34, [52, 108, 51, 109, 92, 81, 90], ⟨279, true, (110433/500000)⟩⟩]
def state116 : List Endpoint := [⟨279, true, (110433/500000)⟩, ⟨79, true, (161449/1000000)⟩, ⟨568, true, (52837/250000)⟩, ⟨689, true, (17831/100000)⟩, ⟨678, true, (16317/125000)⟩, ⟨168, true, (127263/1000000)⟩, ⟨127, true, (219307/1000000)⟩, ⟨29, true, (40863/250000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨279, true, (110433/500000)⟩, ⟨79, true, (161449/1000000)⟩, ⟨568, true, (52837/250000)⟩, ⟨689, true, (17831/100000)⟩, ⟨678, true, (16317/125000)⟩, ⟨168, true, (127263/1000000)⟩, ⟨127, true, (219307/1000000)⟩, ⟨357, true, (56619/500000)⟩, ⟨39, true, (200997/1000000)⟩, ⟨36, true, (201501/1000000)⟩, ⟨269, true, (262139/1000000)⟩, ⟨126, true, (124961/500000)⟩, ⟨78, true, (5421/20000)⟩, ⟨46, true, (47159/250000)⟩, ⟨47, true, (203807/1000000)⟩, ⟨178, true, (87907/500000)⟩, ⟨268, true, (123643/1000000)⟩, ⟨49, true, (12059/31250)⟩, ⟨256, true, (91939/500000)⟩, ⟨346, true, (119591/1000000)⟩, ⟨15, false, (94971/250000)⟩, ⟨489, true, (3837/25000)⟩, ⟨148, true, (162791/1000000)⟩, ⟨189, true, (98099/500000)⟩, ⟨149, true, (194303/1000000)⟩, ⟨18, true, (1579/8000)⟩, ⟨139, true, (135067/1000000)⟩, ⟨15, true, (132869/1000000)⟩, ⟨14, true, (49891/250000)⟩, ⟨129, true, (4603/40000)⟩, ⟨578, true, (152833/1000000)⟩, ⟨457, true, (68197/500000)⟩, ⟨369, true, (192481/1000000)⟩, ⟨136, true, (39917/200000)⟩, ⟨234, true, (105451/1000000)⟩, ⟨239, true, (29333/250000)⟩, ⟨156, true, (34447/100000)⟩, ⟨138, true, (229809/500000)⟩, ⟨358, true, (21797/50000)⟩, ⟨247, true, (21593/50000)⟩, ⟨56, true, (374729/1000000)⟩, ⟨25, true, (13503/31250)⟩, ⟨167, true, (15847/100000)⟩, ⟨478, true, (6677/62500)⟩, ⟨237, true, (15061/125000)⟩, ⟨27, true, (15381/62500)⟩, ⟨37, true, (265147/1000000)⟩, ⟨568, false, (305401/1000000)⟩, ⟨67, false, (15593/40000)⟩, ⟨26, true, (242063/1000000)⟩, ⟨467, false, (259711/1000000)⟩, ⟨156, false, (422773/1000000)⟩, ⟨368, true, (139151/1000000)⟩, ⟨378, false, (489863/1000000)⟩, ⟨179, true, (104971/1000000)⟩, ⟨469, true, (267063/1000000)⟩, ⟨146, true, (14277/62500)⟩, ⟨456, true, (57901/250000)⟩, ⟨158, false, (612469/1000000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 45, 47, 48, 55, 58, 63, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 80, 81, 82, 85, 86, 87, 91, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 93, [82, 73, 37, 74, 38, 54, 58], ⟨379, true, (26867/125000)⟩⟩, ⟨.polynomial 36, [71, 89, 17], ⟨26, false, (337559/1000000)⟩⟩, ⟨.polynomial 36, [51, 90, 18], ⟨28, true, (229353/500000)⟩⟩, ⟨.polynomial 150, [12, 16, 22], ⟨34, true, (15929/31250)⟩⟩, ⟨.polynomial 165, [50, 94, 11], ⟨35, true, (94277/200000)⟩⟩, ⟨.polynomial 37, [14, 93, 57], ⟨38, true, (108413/250000)⟩⟩, ⟨.polynomial 38, [20, 96, 37], ⟨45, true, (433201/1000000)⟩⟩, ⟨.polynomial 95, [92, 25, 64], ⟨245, true, (254241/500000)⟩⟩]
def state117 : List Endpoint := [⟨245, true, (254241/500000)⟩, ⟨45, true, (433201/1000000)⟩, ⟨38, true, (108413/250000)⟩, ⟨35, true, (94277/200000)⟩, ⟨34, true, (15929/31250)⟩, ⟨28, true, (229353/500000)⟩, ⟨26, false, (337559/1000000)⟩, ⟨379, true, (26867/125000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 96, [93, 19, 64], ⟨124, true, (285677/500000)⟩⟩, ⟨.polynomial 154, [94, 19, 64], ⟨249, true, (311101/500000)⟩⟩, ⟨.polynomial 40, [94, 16, 87], ⟨125, true, (405307/1000000)⟩⟩, ⟨.polynomial 42, [95, 11, 85], ⟨259, true, (203433/500000)⟩⟩, ⟨.polynomial 43, [23, 28, 17], ⟨128, true, (125207/250000)⟩⟩, ⟨.polynomial 44, [29, 23, 16], ⟨289, true, (141023/250000)⟩⟩, ⟨.polynomial 45, [33, 95, 71], ⟨345, true, (88839/200000)⟩⟩, ⟨.polynomial 97, [34, 48, 71], ⟨134, true, (68451/125000)⟩⟩]
def state118 : List Endpoint := [⟨134, true, (68451/125000)⟩, ⟨345, true, (88839/200000)⟩, ⟨289, true, (141023/250000)⟩, ⟨128, true, (125207/250000)⟩, ⟨259, true, (203433/500000)⟩, ⟨125, true, (405307/1000000)⟩, ⟨249, true, (311101/500000)⟩, ⟨124, true, (285677/500000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 46, [97, 68, 18], ⟨358, true, (443499/1000000)⟩⟩, ⟨.polynomial 47, [24, 16, 91], ⟨359, true, (210587/500000)⟩⟩, ⟨.polynomial 48, [51, 70, 23], ⟨138, true, (465999/1000000)⟩⟩, ⟨.polynomial 49, [71, 51, 22], ⟨389, true, (254971/500000)⟩⟩, ⟨.polynomial 98, [51, 99, 97], ⟨145, true, (161197/500000)⟩⟩, ⟨.polynomial 118, [72, 68, 26], ⟨158, false, (600911/1000000)⟩⟩, ⟨.polynomial 119, [99, 52, 37], ⟨158, true, (421647/1000000)⟩⟩, ⟨.polynomial 155, [73, 71], ⟨47, false, (419607/1000000)⟩⟩]
def state119 : List Endpoint := [⟨47, false, (419607/1000000)⟩, ⟨158, true, (421647/1000000)⟩, ⟨158, false, (600911/1000000)⟩, ⟨145, true, (161197/500000)⟩, ⟨389, true, (254971/500000)⟩, ⟨138, true, (465999/1000000)⟩, ⟨359, true, (210587/500000)⟩, ⟨358, true, (443499/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 120, [5, 77], ⟨137, true, (48571/200000)⟩⟩, ⟨.polynomial 122, [59], ⟨123, true, (105451/1000000)⟩⟩, ⟨.polynomial 137, [53], ⟨13, true, (132869/1000000)⟩⟩, ⟨.polynomial 54, [6], ⟨134, false, (338803/500000)⟩⟩, ⟨.polynomial 54, [12], ⟨145, false, (56549/125000)⟩⟩, ⟨.polynomial 55, [14], ⟨135, false, (111161/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [102, 115, 43, 79, 24, 116, 113], ⟨368, true, (139861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [102, 115, 121, 76, 40, 118, 112], ⟨367, true, (4317/40000)⟩⟩]
def state120 : List Endpoint := [⟨367, true, (4317/40000)⟩, ⟨368, true, (139861/1000000)⟩, ⟨135, false, (111161/200000)⟩, ⟨145, false, (56549/125000)⟩, ⟨134, false, (338803/500000)⟩, ⟨13, true, (132869/1000000)⟩, ⟨123, true, (105451/1000000)⟩, ⟨137, true, (48571/200000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def steps121 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [102, 48, 120, 81, 25, 24, 112], ⟨456, true, (11931/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [103, 49, 121, 82, 61, 24, 55], ⟨146, true, (47911/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [104, 50, 122, 83, 48, 73, 77], ⟨467, true, (183009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [105, 51, 123, 84, 52, 25, 56], ⟨469, true, (141993/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [106, 52, 124, 85, 61, 23], ⟨168, true, (64039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [107, 53, 125, 86, 126, 66, 60], ⟨169, true, (141779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [107, 7, 126, 47, 39, 37, 111], ⟨679, true, (130061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [107, 70, 129, 53, 128, 63, 115], ⟨179, true, (2667/25000)⟩⟩]
def state121 : List Endpoint := [⟨179, true, (2667/25000)⟩, ⟨679, true, (130061/1000000)⟩, ⟨169, true, (141779/1000000)⟩, ⟨168, true, (64039/500000)⟩, ⟨469, true, (141993/500000)⟩, ⟨467, true, (183009/1000000)⟩, ⟨146, true, (47911/200000)⟩, ⟨456, true, (11931/50000)⟩] ++ state120
theorem checked121 : replayWithCorners facts clauses state120 steps121 = some state121 := by
  decide +kernel

def kept122 : List Endpoint := [⟨179, true, (2667/25000)⟩, ⟨679, true, (130061/1000000)⟩, ⟨169, true, (141779/1000000)⟩, ⟨168, true, (64039/500000)⟩, ⟨469, true, (141993/500000)⟩, ⟨467, true, (183009/1000000)⟩, ⟨146, true, (47911/200000)⟩, ⟨456, true, (11931/50000)⟩, ⟨367, true, (4317/40000)⟩, ⟨135, false, (111161/200000)⟩, ⟨145, false, (56549/125000)⟩, ⟨134, false, (338803/500000)⟩, ⟨13, true, (132869/1000000)⟩, ⟨123, true, (105451/1000000)⟩, ⟨137, true, (48571/200000)⟩, ⟨47, false, (419607/1000000)⟩, ⟨158, true, (421647/1000000)⟩, ⟨158, false, (600911/1000000)⟩, ⟨145, true, (161197/500000)⟩, ⟨389, true, (254971/500000)⟩, ⟨138, true, (465999/1000000)⟩, ⟨359, true, (210587/500000)⟩, ⟨358, true, (443499/1000000)⟩, ⟨345, true, (88839/200000)⟩, ⟨289, true, (141023/250000)⟩, ⟨259, true, (203433/500000)⟩, ⟨125, true, (405307/1000000)⟩, ⟨124, true, (285677/500000)⟩, ⟨38, true, (108413/250000)⟩, ⟨35, true, (94277/200000)⟩, ⟨34, true, (15929/31250)⟩, ⟨28, true, (229353/500000)⟩, ⟨26, false, (337559/1000000)⟩, ⟨379, true, (26867/125000)⟩, ⟨568, true, (52837/250000)⟩, ⟨678, true, (16317/125000)⟩, ⟨357, true, (56619/500000)⟩, ⟨39, true, (200997/1000000)⟩, ⟨36, true, (201501/1000000)⟩, ⟨78, true, (5421/20000)⟩, ⟨46, true, (47159/250000)⟩, ⟨178, true, (87907/500000)⟩, ⟨268, true, (123643/1000000)⟩, ⟨256, true, (91939/500000)⟩, ⟨346, true, (119591/1000000)⟩, ⟨15, false, (94971/250000)⟩, ⟨149, true, (194303/1000000)⟩, ⟨18, true, (1579/8000)⟩, ⟨139, true, (135067/1000000)⟩, ⟨15, true, (132869/1000000)⟩, ⟨14, true, (49891/250000)⟩, ⟨578, true, (152833/1000000)⟩, ⟨239, true, (29333/250000)⟩, ⟨156, true, (34447/100000)⟩, ⟨247, true, (21593/50000)⟩, ⟨56, true, (374729/1000000)⟩, ⟨25, true, (13503/31250)⟩, ⟨167, true, (15847/100000)⟩, ⟨237, true, (15061/125000)⟩, ⟨589, false, (147843867991/250000000000)⟩, ⟨459, false, (110786557139/250000000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (165173071801/250000000000)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked122 : references state121 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 34, 35, 36, 37, 38, 39, 42, 44, 47, 48, 49, 52, 53, 55, 56, 58, 59, 60, 64, 65, 66, 67, 68, 70, 75, 76, 79, 80, 81, 82, 84, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept122 := by decide +kernel

def steps122 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 51, 39, 90, 69, 63], ⟨378, false, (489077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 8, 44, 86, 87, 84, 23], ⟨368, true, (140241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [67, 9, 83, 46, 14, 52, 51], ⟨16, true, (144437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [68, 10, 84, 47, 16, 30, 29], ⟨126, true, (253149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [69, 11, 85, 48, 62, 58, 88], ⟨267, true, (164011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [70, 12, 86, 49, 14, 15], ⟨156, false, (206947/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [71, 13, 87, 50, 68, 66], ⟨569, false, (118897/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [16, 84, 21, 43, 16], ⟨137, false, (349567/1000000)⟩⟩]
def state122 : List Endpoint := [⟨137, false, (349567/1000000)⟩, ⟨569, false, (118897/250000)⟩, ⟨156, false, (206947/500000)⟩, ⟨267, true, (164011/1000000)⟩, ⟨126, true, (253149/1000000)⟩, ⟨16, true, (144437/1000000)⟩, ⟨368, true, (140241/1000000)⟩, ⟨378, false, (489077/1000000)⟩] ++ kept122
theorem checked122 : replayWithCorners facts clauses kept122 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 85, 22, 44, 31, 26], ⟨457, true, (17501/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [18, 86, 23, 45, 31, 25], ⟨578, true, (160113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 1,8, true⟩, [19, 87, 24, 46, 30, 27], ⟨178, false, (299963/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [74, 45, 9, 92, 103, 67, 42], ⟨26, true, (48947/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [75, 46, 10, 93, 64, 37, 36], ⟨269, true, (3377/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [76, 47, 11, 94, 95, 33], ⟨136, true, (20163/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [77, 48, 12, 95, 35, 33], ⟨369, true, (99051/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [78, 49, 13, 96, 78], ⟨568, false, (304311/1000000)⟩⟩]
def state123 : List Endpoint := [⟨568, false, (304311/1000000)⟩, ⟨369, true, (99051/500000)⟩, ⟨136, true, (20163/100000)⟩, ⟨269, true, (3377/12500)⟩, ⟨26, true, (48947/200000)⟩, ⟨178, false, (299963/1000000)⟩, ⟨578, true, (160113/1000000)⟩, ⟨457, true, (17501/125000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 1,7, false⟩, [79, 50, 14, 97, 8, 93, 5], ⟨167, false, (9021/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 94, 96, 8, 57, 72, 14], ⟨67, true, (40173/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [12, 75, 93, 95, 74, 109, 6], ⟨27, true, (10277/40000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 92, 93, 9, 48, 47, 56], ⟨37, true, (56021/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [79, 93, 94, 10, 69, 67, 109], ⟨17, true, (115683/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [80, 94, 95, 11, 74, 24, 23], ⟨167, true, (165817/1000000)⟩⟩, ⟨.polynomial 0, [10, 62, 107], ⟨24, true, (526371/1000000)⟩⟩, ⟨.polynomial 56, [4, 113, 107], ⟨25, true, (17717/40000)⟩⟩]
def state124 : List Endpoint := [⟨25, true, (17717/40000)⟩, ⟨24, true, (526371/1000000)⟩, ⟨167, true, (165817/1000000)⟩, ⟨17, true, (115683/1000000)⟩, ⟨37, true, (56021/200000)⟩, ⟨27, true, (10277/40000)⟩, ⟨67, true, (40173/200000)⟩, ⟨167, false, (9021/40000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def kept125 : List Endpoint := [⟨25, true, (17717/40000)⟩, ⟨24, true, (526371/1000000)⟩, ⟨167, true, (165817/1000000)⟩, ⟨17, true, (115683/1000000)⟩, ⟨37, true, (56021/200000)⟩, ⟨67, true, (40173/200000)⟩, ⟨167, false, (9021/40000)⟩, ⟨568, false, (304311/1000000)⟩, ⟨369, true, (99051/500000)⟩, ⟨136, true, (20163/100000)⟩, ⟨269, true, (3377/12500)⟩, ⟨26, true, (48947/200000)⟩, ⟨578, true, (160113/1000000)⟩, ⟨457, true, (17501/125000)⟩, ⟨137, false, (349567/1000000)⟩, ⟨569, false, (118897/250000)⟩, ⟨156, false, (206947/500000)⟩, ⟨267, true, (164011/1000000)⟩, ⟨126, true, (253149/1000000)⟩, ⟨16, true, (144437/1000000)⟩, ⟨368, true, (140241/1000000)⟩, ⟨378, false, (489077/1000000)⟩, ⟨179, true, (2667/25000)⟩, ⟨679, true, (130061/1000000)⟩, ⟨169, true, (141779/1000000)⟩, ⟨168, true, (64039/500000)⟩, ⟨469, true, (141993/500000)⟩, ⟨467, true, (183009/1000000)⟩, ⟨146, true, (47911/200000)⟩, ⟨456, true, (11931/50000)⟩, ⟨367, true, (4317/40000)⟩, ⟨135, false, (111161/200000)⟩, ⟨134, false, (338803/500000)⟩, ⟨13, true, (132869/1000000)⟩, ⟨47, false, (419607/1000000)⟩, ⟨158, false, (600911/1000000)⟩, ⟨34, true, (15929/31250)⟩, ⟨26, false, (337559/1000000)⟩, ⟨379, true, (26867/125000)⟩, ⟨568, true, (52837/250000)⟩, ⟨678, true, (16317/125000)⟩, ⟨357, true, (56619/500000)⟩, ⟨36, true, (201501/1000000)⟩, ⟨78, true, (5421/20000)⟩, ⟨178, true, (87907/500000)⟩, ⟨268, true, (123643/1000000)⟩, ⟨256, true, (91939/500000)⟩, ⟨346, true, (119591/1000000)⟩, ⟨15, false, (94971/250000)⟩, ⟨149, true, (194303/1000000)⟩, ⟨139, true, (135067/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked125 : references state124 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 41, 54, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 72, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept125 := by decide +kernel

def steps125 : List Step := [⟨.polynomial 1, [11, 77, 45], ⟨28, true, (230689/500000)⟩⟩, ⟨.polynomial 156, [5, 80, 42], ⟨35, true, (486343/1000000)⟩⟩, ⟨.polynomial 2, [44, 79, 22], ⟨38, true, (217371/500000)⟩⟩, ⟨.polynomial 123, [82, 46, 15], ⟨58, true, (524163/1000000)⟩⟩, ⟨.polynomial 59, [78, 50, 33], ⟨245, true, (257749/500000)⟩⟩, ⟨.polynomial 60, [79, 23, 33], ⟨124, true, (73213/125000)⟩⟩, ⟨.polynomial 61, [80, 23, 33], ⟨247, true, (22001/50000)⟩⟩, ⟨.polynomial 62, [81, 17, 33], ⟨249, true, (323573/500000)⟩⟩]
def state125 : List Endpoint := [⟨249, true, (323573/500000)⟩, ⟨247, true, (22001/50000)⟩, ⟨124, true, (73213/125000)⟩, ⟨245, true, (257749/500000)⟩, ⟨58, true, (524163/1000000)⟩, ⟨38, true, (217371/500000)⟩, ⟨35, true, (486343/1000000)⟩, ⟨28, true, (230689/500000)⟩] ++ kept125
theorem checked125 : replayWithCorners facts clauses kept125 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.polynomial 3, [26, 53, 33], ⟨128, true, (50487/100000)⟩⟩, ⟨.polynomial 166, [26, 54, 49], ⟨278, true, (41819/100000)⟩⟩, ⟨.polynomial 65, [57, 80, 39], ⟨345, true, (451211/1000000)⟩⟩, ⟨.polynomial 103, [58, 20, 39], ⟨134, true, (70097/125000)⟩⟩, ⟨.polynomial 125, [59, 42, 39], ⟨347, true, (16421/40000)⟩⟩, ⟨.polynomial 66, [60, 21, 39], ⟨349, true, (601679/1000000)⟩⟩, ⟨.polynomial 4, [84, 34, 53], ⟨358, true, (444589/1000000)⟩⟩, ⟨.polynomial 67, [24, 35, 40], ⟨138, true, (469949/1000000)⟩⟩]
def state126 : List Endpoint := [⟨138, true, (469949/1000000)⟩, ⟨358, true, (444589/1000000)⟩, ⟨349, true, (601679/1000000)⟩, ⟨347, true, (16421/40000)⟩, ⟨134, true, (70097/125000)⟩, ⟨345, true, (451211/1000000)⟩, ⟨278, true, (41819/100000)⟩, ⟨128, true, (50487/100000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def steps127 : List Step := [⟨.polynomial 68, [46, 36, 56], ⟨378, true, (189351/500000)⟩⟩, ⟨.polynomial 104, [30, 85, 83], ⟨145, true, (40751/125000)⟩⟩, ⟨.polynomial 70, [84, 82, 20], ⟨156, true, (351817/1000000)⟩⟩, ⟨.polynomial 70, [35, 83, 21], ⟨157, false, (155077/1000000)⟩⟩, ⟨.polynomial 105, [86, 32, 64], ⟨158, true, (428927/1000000)⟩⟩, ⟨.polynomial 71, [85, 84, 44], ⟨569, true, (316061/1000000)⟩⟩, ⟨.polynomial 143, [103, 68, 22, 98, 59], ⟨235, true, (10793/62500)⟩⟩, ⟨.polynomial 151, [59, 73, 56, 9, 55], ⟨39, true, (3431/15625)⟩⟩]
def state127 : List Endpoint := [⟨39, true, (3431/15625)⟩, ⟨235, true, (10793/62500)⟩, ⟨569, true, (316061/1000000)⟩, ⟨158, true, (428927/1000000)⟩, ⟨157, false, (155077/1000000)⟩, ⟨156, true, (351817/1000000)⟩, ⟨145, true, (40751/125000)⟩, ⟨378, true, (189351/500000)⟩] ++ state126
theorem checked127 : replayWithCorners facts clauses state126 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.polynomial 152, [1, 96, 99, 13, 76], ⟨234, true, (53969/500000)⟩⟩, ⟨.polynomial 76, [96, 45, 95, 9, 77], ⟨136, true, (202313/1000000)⟩⟩, ⟨.polynomial 157, [40, 77, 10, 64, 9], ⟨139, false, (23137/62500)⟩⟩, ⟨.polynomial 158, [61, 59, 63, 95, 14], ⟨14, false, (144281/250000)⟩⟩, ⟨.polynomial 131, [17, 94, 69, 10, 59], ⟨457, true, (70959/500000)⟩⟩, ⟨.polynomial 108, [70, 8, 14, 95, 60], ⟨578, true, (161779/1000000)⟩⟩, ⟨.polynomial 10, [110, 79, 108, 24, 2], ⟨129, true, (125693/1000000)⟩⟩, ⟨.polynomial 109, [64, 99, 34, 19, 45], ⟨14, true, (220927/1000000)⟩⟩]
def state128 : List Endpoint := [⟨14, true, (220927/1000000)⟩, ⟨129, true, (125693/1000000)⟩, ⟨578, true, (161779/1000000)⟩, ⟨457, true, (70959/500000)⟩, ⟨14, false, (144281/250000)⟩, ⟨139, false, (23137/62500)⟩, ⟨136, true, (202313/1000000)⟩, ⟨234, true, (53969/500000)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def steps129 : List Step := [⟨.polynomial 11, [65, 97, 110, 103, 5], ⟨15, true, (9369/62500)⟩⟩, ⟨.polynomial 11, [66, 98, 111, 104, 81], ⟨139, true, (913/6250)⟩⟩, ⟨.polynomial 110, [67, 78, 37, 18, 48], ⟨18, true, (222347/1000000)⟩⟩, ⟨.polynomial 79, [23, 57, 1, 103, 49], ⟨149, true, (209999/1000000)⟩⟩, ⟨.polynomial 80, [20, 58, 2, 80, 50], ⟨189, true, (27111/125000)⟩⟩, ⟨.polynomial 167, [103, 60, 101, 59, 43], ⟨579, true, (781/8000)⟩⟩, ⟨.polynomial 14, [34, 105, 115, 107, 45], ⟨48, true, (18861/100000)⟩⟩, ⟨.polynomial 168, [23, 101, 22, 2, 90], ⟨178, true, (91189/500000)⟩⟩]
def state129 : List Endpoint := [⟨178, true, (91189/500000)⟩, ⟨48, true, (18861/100000)⟩, ⟨579, true, (781/8000)⟩, ⟨189, true, (27111/125000)⟩, ⟨149, true, (209999/1000000)⟩, ⟨18, true, (222347/1000000)⟩, ⟨139, true, (913/6250)⟩, ⟨15, true, (9369/62500)⟩] ++ state128
theorem checked129 : replayWithCorners facts clauses state128 steps129 = some state129 := by
  decide +kernel

def kept130 : List Endpoint := [⟨178, true, (91189/500000)⟩, ⟨48, true, (18861/100000)⟩, ⟨579, true, (781/8000)⟩, ⟨189, true, (27111/125000)⟩, ⟨149, true, (209999/1000000)⟩, ⟨18, true, (222347/1000000)⟩, ⟨139, true, (913/6250)⟩, ⟨15, true, (9369/62500)⟩, ⟨14, true, (220927/1000000)⟩, ⟨129, true, (125693/1000000)⟩, ⟨578, true, (161779/1000000)⟩, ⟨457, true, (70959/500000)⟩, ⟨136, true, (202313/1000000)⟩, ⟨234, true, (53969/500000)⟩, ⟨39, true, (3431/15625)⟩, ⟨235, true, (10793/62500)⟩, ⟨569, true, (316061/1000000)⟩, ⟨157, false, (155077/1000000)⟩, ⟨156, true, (351817/1000000)⟩, ⟨145, true, (40751/125000)⟩, ⟨378, true, (189351/500000)⟩, ⟨138, true, (469949/1000000)⟩, ⟨358, true, (444589/1000000)⟩, ⟨347, true, (16421/40000)⟩, ⟨134, true, (70097/125000)⟩, ⟨345, true, (451211/1000000)⟩, ⟨278, true, (41819/100000)⟩, ⟨128, true, (50487/100000)⟩, ⟨249, true, (323573/500000)⟩, ⟨247, true, (22001/50000)⟩, ⟨124, true, (73213/125000)⟩, ⟨245, true, (257749/500000)⟩, ⟨38, true, (217371/500000)⟩, ⟨35, true, (486343/1000000)⟩, ⟨28, true, (230689/500000)⟩, ⟨25, true, (17717/40000)⟩, ⟨24, true, (526371/1000000)⟩, ⟨167, true, (165817/1000000)⟩, ⟨17, true, (115683/1000000)⟩, ⟨67, true, (40173/200000)⟩, ⟨568, false, (304311/1000000)⟩, ⟨26, true, (48947/200000)⟩, ⟨137, false, (349567/1000000)⟩, ⟨569, false, (118897/250000)⟩, ⟨156, false, (206947/500000)⟩, ⟨267, true, (164011/1000000)⟩, ⟨16, true, (144437/1000000)⟩, ⟨368, true, (140241/1000000)⟩, ⟨378, false, (489077/1000000)⟩, ⟨179, true, (2667/25000)⟩, ⟨169, true, (141779/1000000)⟩, ⟨146, true, (47911/200000)⟩, ⟨135, false, (111161/200000)⟩, ⟨134, false, (338803/500000)⟩, ⟨13, true, (132869/1000000)⟩, ⟨158, false, (600911/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨349, false, (198471777919/250000000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨24, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked130 : references state129 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 47, 51, 54, 55, 56, 57, 59, 60, 61, 62, 64, 68, 71, 72, 73, 75, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept130 := by decide +kernel

def steps130 : List Step := [⟨.polynomial 169, [0, 35, 26, 7, 27, 83, 61], ⟨127, true, (59949/250000)⟩⟩, ⟨.polynomial 133, [25, 84, 73, 34, 24, 8, 43], ⟨45, true, (454623/1000000)⟩⟩, ⟨.polynomial 170, [2, 35, 22, 9, 23, 85, 44], ⟨58, true, (270581/500000)⟩⟩, ⟨.polynomial 145, [53, 86, 19, 41, 72, 42, 47], ⟨79, true, (165329/1000000)⟩⟩, ⟨.polynomial 161, [17, 85, 82, 36, 84, 5, 68], ⟨346, true, (122717/1000000)⟩⟩, ⟨.polynomial 17, [20, 86, 79, 39, 85, 2, 68], ⟨256, true, (24211/125000)⟩⟩, ⟨.polynomial 18, [37, 87, 0, 7, 84, 3, 70], ⟨456, true, (121617/500000)⟩⟩, ⟨.polynomial 146, [31, 3, 79, 21, 30, 89, 49], ⟨49, true, (432857/1000000)⟩⟩]
def state130 : List Endpoint := [⟨49, true, (432857/1000000)⟩, ⟨456, true, (121617/500000)⟩, ⟨256, true, (24211/125000)⟩, ⟨346, true, (122717/1000000)⟩, ⟨79, true, (165329/1000000)⟩, ⟨58, true, (270581/500000)⟩, ⟨45, true, (454623/1000000)⟩, ⟨127, true, (59949/250000)⟩] ++ kept130
theorem checked130 : replayWithCorners facts clauses kept130 steps130 = some state130 := by
  decide +kernel

def steps131 : List Step := [⟨.polynomial 134, [81, 88, 30, 86, 84, 2, 67], ⟨268, true, (25369/200000)⟩⟩, ⟨.polynomial 148, [76, 33, 12, 32, 58, 85, 67], ⟨178, true, (190343/1000000)⟩⟩, ⟨.polynomial 27, [40, 84, 61, 25, 88, 85, 69], ⟨126, true, (259207/1000000)⟩⟩, ⟨.polynomial 149, [47, 85, 9, 91, 46, 6, 71], ⟨36, true, (42199/200000)⟩⟩, ⟨.polynomial 171, [45, 84, 19, 35, 66, 23, 64], ⟨47, true, (28253/125000)⟩⟩, ⟨.polynomial 87, [98, 23, 92, 96, 45, 90, 77], ⟨357, true, (115707/1000000)⟩⟩, ⟨.polynomial 163, [98, 16, 23, 97, 96, 91, 31], ⟨29, true, (2964/15625)⟩⟩, ⟨.polynomial 172, [69, 17, 21, 98, 97, 1, 32], ⟨39, true, (120319/500000)⟩⟩]
def state131 : List Endpoint := [⟨39, true, (120319/500000)⟩, ⟨29, true, (2964/15625)⟩, ⟨357, true, (115707/1000000)⟩, ⟨47, true, (28253/125000)⟩, ⟨36, true, (42199/200000)⟩, ⟨126, true, (259207/1000000)⟩, ⟨178, true, (190343/1000000)⟩, ⟨268, true, (25369/200000)⟩] ++ state130
theorem checked131 : replayWithCorners facts clauses state130 steps131 = some state131 := by
  decide +kernel

def steps132 : List Step := [⟨.polynomial 173, [51, 53, 93, 62, 99, 5, 60], ⟨27, true, (16759/62500)⟩⟩, ⟨.polynomial 174, [50, 54, 3, 63, 100, 29, 61], ⟨37, true, (280679/1000000)⟩⟩, ⟨.polynomial 115, [48, 99, 26, 9, 102, 89, 84], ⟨168, true, (4213/31250)⟩⟩, ⟨.polynomial 141, [48, 100, 6, 10, 2, 90, 85], ⟨678, true, (5593/40000)⟩⟩, ⟨.polynomial 90, [48, 101, 12, 11, 5, 91, 86], ⟨689, true, (196333/1000000)⟩⟩, ⟨.polynomial 91, [46, 2, 40, 68, 96, 92, 74], ⟨568, true, (44181/200000)⟩⟩, ⟨.polynomial 175, [55, 12, 29, 42, 76, 32, 74], ⟨78, true, (307367/1000000)⟩⟩, ⟨.polynomial 93, [98, 90, 44, 25, 45, 72, 78], ⟨379, true, (113531/500000)⟩⟩]
def state132 : List Endpoint := [⟨379, true, (113531/500000)⟩, ⟨78, true, (307367/1000000)⟩, ⟨568, true, (44181/200000)⟩, ⟨689, true, (196333/1000000)⟩, ⟨678, true, (5593/40000)⟩, ⟨168, true, (4213/31250)⟩, ⟨37, true, (280679/1000000)⟩, ⟨27, true, (16759/62500)⟩] ++ state131
theorem checked132 : replayWithCorners facts clauses state131 steps132 = some state132 := by
  decide +kernel

def kept133 : List Endpoint := [⟨379, true, (113531/500000)⟩, ⟨78, true, (307367/1000000)⟩, ⟨568, true, (44181/200000)⟩, ⟨689, true, (196333/1000000)⟩, ⟨678, true, (5593/40000)⟩, ⟨168, true, (4213/31250)⟩, ⟨37, true, (280679/1000000)⟩, ⟨27, true, (16759/62500)⟩, ⟨39, true, (120319/500000)⟩, ⟨357, true, (115707/1000000)⟩, ⟨47, true, (28253/125000)⟩, ⟨36, true, (42199/200000)⟩, ⟨126, true, (259207/1000000)⟩, ⟨178, true, (190343/1000000)⟩, ⟨268, true, (25369/200000)⟩, ⟨456, true, (121617/500000)⟩, ⟨256, true, (24211/125000)⟩, ⟨346, true, (122717/1000000)⟩, ⟨127, true, (59949/250000)⟩, ⟨579, true, (781/8000)⟩, ⟨189, true, (27111/125000)⟩, ⟨149, true, (209999/1000000)⟩, ⟨18, true, (222347/1000000)⟩, ⟨15, true, (9369/62500)⟩, ⟨129, true, (125693/1000000)⟩, ⟨578, true, (161779/1000000)⟩, ⟨457, true, (70959/500000)⟩, ⟨136, true, (202313/1000000)⟩, ⟨156, true, (351817/1000000)⟩, ⟨17, true, (115683/1000000)⟩, ⟨568, false, (304311/1000000)⟩, ⟨26, true, (48947/200000)⟩, ⟨569, false, (118897/250000)⟩, ⟨267, true, (164011/1000000)⟩, ⟨368, true, (140241/1000000)⟩, ⟨378, false, (489077/1000000)⟩, ⟨146, true, (47911/200000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨345, false, (16754826999/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨45, false, (3443409931/5000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨25, false, (67605254297/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked133 : references state132 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 26, 27, 28, 29, 31, 33, 34, 35, 36, 42, 62, 64, 65, 67, 69, 71, 72, 75, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept133 := by decide +kernel

def steps133 : List Step := [⟨.polynomial 35, [7, 61, 55], ⟨25, true, (7096/15625)⟩⟩, ⟨.polynomial 36, [45, 60, 15], ⟨26, false, (334357/1000000)⟩⟩, ⟨.polynomial 36, [33, 61, 16], ⟨28, true, (23229/50000)⟩⟩, ⟨.polynomial 165, [9, 64, 12], ⟨35, true, (244693/500000)⟩⟩, ⟨.polynomial 37, [15, 63, 38], ⟨38, true, (111059/250000)⟩⟩, ⟨.polynomial 38, [15, 66, 31], ⟨45, true, (230471/500000)⟩⟩, ⟨.polynomial 95, [62, 22, 21], ⟨245, true, (264961/500000)⟩⟩, ⟨.polynomial 43, [19, 21, 12], ⟨128, true, (130217/250000)⟩⟩]
def state133 : List Endpoint := [⟨128, true, (130217/250000)⟩, ⟨245, true, (264961/500000)⟩, ⟨45, true, (230471/500000)⟩, ⟨38, true, (111059/250000)⟩, ⟨35, true, (244693/500000)⟩, ⟨28, true, (23229/50000)⟩, ⟨26, false, (334357/1000000)⟩, ⟨25, true, (7096/15625)⟩] ++ kept133
theorem checked133 : replayWithCorners facts clauses kept133 steps133 = some state133 := by
  decide +kernel

def steps134 : List Step := [⟨.polynomial 176, [41, 22, 12], ⟨278, true, (430681/1000000)⟩⟩, ⟨.polynomial 45, [26, 61, 24], ⟨345, true, (458951/1000000)⟩⟩, ⟨.polynomial 45, [49, 27, 62], ⟨456, false, (160219/500000)⟩⟩, ⟨.polynomial 97, [28, 38, 47], ⟨134, true, (112917/200000)⟩⟩, ⟨.polynomial 46, [64, 46, 14], ⟨358, true, (227073/500000)⟩⟩, ⟨.polynomial 48, [40, 47, 18], ⟨138, true, (47737/100000)⟩⟩, ⟨.polynomial 119, [63, 39, 27], ⟨158, true, (222561/500000)⟩⟩, ⟨.polynomial 177, [45, 47, 18], ⟨589, false, (291783/500000)⟩⟩]
def state134 : List Endpoint := [⟨589, false, (291783/500000)⟩, ⟨158, true, (222561/500000)⟩, ⟨138, true, (47737/100000)⟩, ⟨358, true, (227073/500000)⟩, ⟨134, true, (112917/200000)⟩, ⟨456, false, (160219/500000)⟩, ⟨345, true, (458951/1000000)⟩, ⟨278, true, (430681/1000000)⟩] ++ state133
theorem checked134 : replayWithCorners facts clauses state133 steps134 = some state134 := by
  decide +kernel

def steps135 : List Step := [⟨.polynomial 120, [2, 51], ⟨137, true, (62287/250000)⟩⟩, ⟨.polynomial 137, [40], ⟨13, true, (9369/62500)⟩⟩, ⟨.polynomial 54, [6], ⟨145, false, (87083/200000)⟩⟩, ⟨.polynomial 55, [9], ⟨135, false, (541049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [65, 75, 81, 27, 31, 78, 72], ⟨367, true, (109231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 35, 80, 52, 15, 14, 72], ⟨456, true, (250533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [66, 36, 81, 53, 51, 40, 35], ⟨167, true, (4237/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [67, 37, 82, 54, 45, 15], ⟨168, true, (17287/125000)⟩⟩]
def state135 : List Endpoint := [⟨168, true, (17287/125000)⟩, ⟨167, true, (4237/25000)⟩, ⟨456, true, (250533/1000000)⟩, ⟨367, true, (109231/1000000)⟩, ⟨135, false, (541049/1000000)⟩, ⟨145, false, (87083/200000)⟩, ⟨13, true, (9369/62500)⟩, ⟨137, true, (62287/250000)⟩] ++ state134
theorem checked135 : replayWithCorners facts clauses state134 steps135 = some state135 := by
  decide +kernel

def steps136 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [68, 38, 83, 55, 84, 48, 44], ⟨169, true, (30639/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [69, 39, 84, 56, 26, 16], ⟨678, true, (71311/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [68, 52, 87, 36, 86, 47, 74], ⟨179, true, (108799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [67, 5, 43, 83, 84, 81, 14], ⟨368, true, (35419/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [67, 6, 80, 45, 8, 9], ⟨156, false, (398889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [9, 78, 12, 38, 9], ⟨137, false, (166171/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [10, 79, 13, 39, 17, 15], ⟨578, true, (86627/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [69, 33, 3, 83, 94, 30, 28], ⟨26, true, (63117/250000)⟩⟩]
def state136 : List Endpoint := [⟨26, true, (63117/250000)⟩, ⟨578, true, (86627/500000)⟩, ⟨137, false, (166171/500000)⟩, ⟨156, false, (398889/1000000)⟩, ⟨368, true, (35419/250000)⟩, ⟨179, true, (108799/1000000)⟩, ⟨678, true, (71311/500000)⟩, ⟨169, true, (30639/200000)⟩] ++ state135
theorem checked136 : replayWithCorners facts clauses state135 steps136 = some state136 := by
  decide +kernel

def kept137 : List Endpoint := [⟨26, true, (63117/250000)⟩, ⟨578, true, (86627/500000)⟩, ⟨137, false, (166171/500000)⟩, ⟨156, false, (398889/1000000)⟩, ⟨368, true, (35419/250000)⟩, ⟨179, true, (108799/1000000)⟩, ⟨678, true, (71311/500000)⟩, ⟨169, true, (30639/200000)⟩, ⟨168, true, (17287/125000)⟩, ⟨167, true, (4237/25000)⟩, ⟨456, true, (250533/1000000)⟩, ⟨367, true, (109231/1000000)⟩, ⟨13, true, (9369/62500)⟩, ⟨589, false, (291783/500000)⟩, ⟨138, true, (47737/100000)⟩, ⟨456, false, (160219/500000)⟩, ⟨38, true, (111059/250000)⟩, ⟨35, true, (244693/500000)⟩, ⟨26, false, (334357/1000000)⟩, ⟨25, true, (7096/15625)⟩, ⟨379, true, (113531/500000)⟩, ⟨78, true, (307367/1000000)⟩, ⟨568, true, (44181/200000)⟩, ⟨39, true, (120319/500000)⟩, ⟨357, true, (115707/1000000)⟩, ⟨36, true, (42199/200000)⟩, ⟨178, true, (190343/1000000)⟩, ⟨268, true, (25369/200000)⟩, ⟨256, true, (24211/125000)⟩, ⟨346, true, (122717/1000000)⟩, ⟨579, true, (781/8000)⟩, ⟨156, true, (351817/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (115958780139/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked137 : references state136 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 21, 27, 28, 30, 31, 32, 33, 34, 40, 41, 43, 45, 46, 48, 49, 51, 60, 69, 70, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept137 := by decide +kernel

def steps137 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,1, true⟩, [33, 22, 4, 43, 44, 14], ⟨136, true, (40967/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [34, 23, 5, 44, 34], ⟨568, false, (75719/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [5, 11, 40, 42, 21, 55, 2], ⟨27, true, (141811/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [16, 40, 33, 4, 20, 19, 26], ⟨37, true, (314339/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [17, 41, 34, 5, 35, 12, 11], ⟨167, true, (176747/1000000)⟩⟩, ⟨.polynomial 56, [2, 57, 51], ⟨25, true, (234811/500000)⟩⟩, ⟨.polynomial 1, [6, 56, 33], ⟨28, true, (472313/1000000)⟩⟩, ⟨.polynomial 156, [3, 59, 31], ⟨35, true, (261523/500000)⟩⟩]
def state137 : List Endpoint := [⟨35, true, (261523/500000)⟩, ⟨28, true, (472313/1000000)⟩, ⟨25, true, (234811/500000)⟩, ⟨167, true, (176747/1000000)⟩, ⟨37, true, (314339/1000000)⟩, ⟨27, true, (141811/500000)⟩, ⟨568, false, (75719/250000)⟩, ⟨136, true, (40967/200000)⟩] ++ kept137
theorem checked137 : replayWithCorners facts clauses kept137 steps137 = some state137 := by
  decide +kernel

def steps138 : List Step := [⟨.polynomial 2, [33, 58, 12], ⟨38, true, (445671/1000000)⟩⟩, ⟨.polynomial 123, [61, 30, 10], ⟨58, true, (573621/1000000)⟩⟩, ⟨.polynomial 59, [57, 38, 20], ⟨245, true, (537221/1000000)⟩⟩, ⟨.polynomial 65, [40, 54, 21], ⟨345, true, (373/800)⟩⟩, ⟨.polynomial 67, [11, 16, 20], ⟨138, true, (484807/1000000)⟩⟩, ⟨.polynomial 68, [24, 17, 19], ⟨378, true, (393529/1000000)⟩⟩, ⟨.polynomial 70, [17, 52, 9], ⟨157, false, (64571/500000)⟩⟩, ⟨.polynomial 105, [55, 16, 41], ⟨158, true, (456597/1000000)⟩⟩]
def state138 : List Endpoint := [⟨158, true, (456597/1000000)⟩, ⟨157, false, (64571/500000)⟩, ⟨378, true, (393529/1000000)⟩, ⟨138, true, (484807/1000000)⟩, ⟨345, true, (373/800)⟩, ⟨245, true, (537221/1000000)⟩, ⟨58, true, (573621/1000000)⟩, ⟨38, true, (445671/1000000)⟩] ++ state137
theorem checked138 : replayWithCorners facts clauses state137 steps138 = some state138 := by
  decide +kernel

def steps139 : List Step := [⟨.polynomial 143, [70, 44, 10, 65, 34], ⟨235, true, (11531/62500)⟩⟩, ⟨.polynomial 152, [0, 62, 65, 5, 50], ⟨234, true, (112583/1000000)⟩⟩, ⟨.polynomial 157, [20, 50, 5, 38, 4], ⟨139, false, (302989/1000000)⟩⟩, ⟨.polynomial 178, [53, 4, 71, 3, 20], ⟨15, false, (5419/15625)⟩⟩, ⟨.polynomial 11, [32, 59, 71, 64, 1], ⟨15, true, (94191/500000)⟩⟩, ⟨.polynomial 11, [33, 60, 72, 65, 1], ⟨139, true, (5143/31250)⟩⟩, ⟨.polynomial 80, [9, 27, 0, 48, 24], ⟨189, true, (252969/1000000)⟩⟩, ⟨.polynomial 179, [47, 49, 9, 63, 25], ⟨578, true, (176391/1000000)⟩⟩]
def state139 : List Endpoint := [⟨578, true, (176391/1000000)⟩, ⟨189, true, (252969/1000000)⟩, ⟨139, true, (5143/31250)⟩, ⟨15, true, (94191/500000)⟩, ⟨15, false, (5419/15625)⟩, ⟨139, false, (302989/1000000)⟩, ⟨234, true, (112583/1000000)⟩, ⟨235, true, (11531/62500)⟩] ++ state138
theorem checked139 : replayWithCorners facts clauses state138 steps139 = some state139 := by
  decide +kernel

def kept140 : List Endpoint := [⟨578, true, (176391/1000000)⟩, ⟨189, true, (252969/1000000)⟩, ⟨15, true, (94191/500000)⟩, ⟨234, true, (112583/1000000)⟩, ⟨235, true, (11531/62500)⟩, ⟨378, true, (393529/1000000)⟩, ⟨138, true, (484807/1000000)⟩, ⟨345, true, (373/800)⟩, ⟨245, true, (537221/1000000)⟩, ⟨58, true, (573621/1000000)⟩, ⟨38, true, (445671/1000000)⟩, ⟨35, true, (261523/500000)⟩, ⟨28, true, (472313/1000000)⟩, ⟨568, false, (75719/250000)⟩, ⟨137, false, (166171/500000)⟩, ⟨456, false, (160219/500000)⟩, ⟨389, false, (69/100)⟩, ⟨358, false, (33596997461/62500000000)⟩, ⟨58, false, (39704648587/50000000000)⟩, ⟨38, false, (282144607447/500000000000)⟩, ⟨28, false, (277100636659/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked140 : references state139 [0, 1, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 22, 26, 39, 56, 57, 58, 59, 60, 61, 64, 65, 66, 67, 70, 71, 72, 73, 74, 76, 78] = some kept140 := by decide +kernel

def steps140 : List Step := [⟨.polynomial 14, [9, 23, 30, 24, 13], ⟨48, true, (20469/100000)⟩⟩, ⟨.polynomial 168, [7, 22, 6, 2, 17], ⟨178, true, (209619/1000000)⟩⟩, ⟨.polynomial 170, [0, 13, 7, 4, 8, 33, 20], ⟨137, true, (72051/250000)⟩⟩, ⟨.polynomial 170, [1, 14, 8, 5, 9, 34, 17], ⟨58, true, (688631/1000000)⟩⟩, ⟨.polynomial 161, [7, 34, 31, 14, 33, 3, 24], ⟨346, true, (32007/250000)⟩⟩, ⟨.polynomial 17, [9, 35, 30, 17, 34, 1, 24], ⟨256, true, (11087/50000)⟩⟩, ⟨.polynomial 18, [14, 36, 0, 5, 33, 2, 26], ⟨456, true, (287607/1000000)⟩⟩, ⟨.polynomial 180, [14, 37, 32, 6, 2, 3, 22], ⟨38, true, (469861/1000000)⟩⟩]
def state140 : List Endpoint := [⟨38, true, (469861/1000000)⟩, ⟨456, true, (287607/1000000)⟩, ⟨256, true, (11087/50000)⟩, ⟨346, true, (32007/250000)⟩, ⟨58, true, (688631/1000000)⟩, ⟨137, true, (72051/250000)⟩, ⟨178, true, (209619/1000000)⟩, ⟨48, true, (20469/100000)⟩] ++ kept140
theorem checked140 : replayWithCorners facts clauses kept140 steps140 = some state140 := by
  decide +kernel

def steps141 : List Step := [⟨.polynomial 26, [31, 19, 38, 15, 7, 33, 25], ⟨46, true, (206567/1000000)⟩⟩, ⟨.polynomial 86, [41, 32, 37, 0, 1, 36, 29], ⟨346, true, (32279/250000)⟩⟩, ⟨.polynomial 87, [42, 10, 38, 41, 2, 36, 30], ⟨357, true, (124053/1000000)⟩⟩, ⟨.polynomial 45, [1, 36, 4], ⟨345, true, (509723/1000000)⟩⟩, ⟨.polynomial 181, [1, 9, 34], ⟨135, true, (505257/1000000)⟩⟩, ⟨.polynomial 55, [1], ⟨135, false, (490277/1000000)⟩⟩]
def state141 : List Endpoint := [⟨135, false, (490277/1000000)⟩, ⟨135, true, (505257/1000000)⟩, ⟨345, true, (509723/1000000)⟩, ⟨357, true, (124053/1000000)⟩, ⟨346, true, (32279/250000)⟩, ⟨46, true, (206567/1000000)⟩] ++ state140
theorem checked141 : replayWithCorners facts clauses state140 steps141 = some state141 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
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
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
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
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hstate121 := replayWithCorners_sound hs hx hr hstate120 checked121
  have hkept122 := retain_endpoints hstate121 retainChecked122
  have hstate122 := replayWithCorners_sound hs hx hr hkept122 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hkept125 := retain_endpoints hstate124 retainChecked125
  have hstate125 := replayWithCorners_sound hs hx hr hkept125 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hstate127 := replayWithCorners_sound hs hx hr hstate126 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  have hstate129 := replayWithCorners_sound hs hx hr hstate128 checked129
  have hkept130 := retain_endpoints hstate129 retainChecked130
  have hstate130 := replayWithCorners_sound hs hx hr hkept130 checked130
  have hstate131 := replayWithCorners_sound hs hx hr hstate130 checked131
  have hstate132 := replayWithCorners_sound hs hx hr hstate131 checked132
  have hkept133 := retain_endpoints hstate132 retainChecked133
  have hstate133 := replayWithCorners_sound hs hx hr hkept133 checked133
  have hstate134 := replayWithCorners_sound hs hx hr hstate133 checked134
  have hstate135 := replayWithCorners_sound hs hx hr hstate134 checked135
  have hstate136 := replayWithCorners_sound hs hx hr hstate135 checked136
  have hkept137 := retain_endpoints hstate136 retainChecked137
  have hstate137 := replayWithCorners_sound hs hx hr hkept137 checked137
  have hstate138 := replayWithCorners_sound hs hx hr hstate137 checked138
  have hstate139 := replayWithCorners_sound hs hx hr hstate138 checked139
  have hkept140 := retain_endpoints hstate139 retainChecked140
  have hstate140 := replayWithCorners_sound hs hx hr hkept140 checked140
  have hstate141 := replayWithCorners_sound hs hx hr hstate140 checked141
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 1) (u := 0) (low := (505257/1000000)) (high := (490277/1000000))
    hstate141 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmppmm
