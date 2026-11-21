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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmpm

/-! The scalar contradiction of the CR/FS route Rpmmpmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmppm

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6911673167/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((14849685960797/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((148020632119/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3418943/157502500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7069453337/862812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2739949566501/172562500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44020269439/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44020269439/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52201539827/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52201539827/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141773577/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141773577/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (1778931/3137500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((1778931/3137500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (43056657/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((43056657/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (321200918117/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((321200918117/605000000000))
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
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109226423/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109226423/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (83139275364293/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-83139275364293/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (195622911/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-195622911/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (279116055909/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-279116055909/605000000000))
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 1 2 7 8 9
def clause : Clause := [[(-1,[278, 159]), (-1,[789, 125]), (-1,[289, 157]), (1,[279, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (1857769/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,0,2,1,6⟩
def clause : Clause := [[(-1,[23, 136]), (-1,[13, 236]), (1,[36, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,0,2,6,7⟩
def clause : Clause := [[(-1,[23, 367]), (1,[36, 237]), (-1,[37, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(1,[46, 138]), (-1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [[(1,[25, 168]), (-1,[125, 68]), (-1,[15, 268]), (-1,[12, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 6 8 0 3 5 9
def clause : Clause := [[(1,[35, 689]), (-1,[359, 68]), (-1,[59, 368]), (-1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 8 2 3 6 7
def clause : Clause := [[(-1,[236, 78]), (-1,[367, 28]), (1,[267, 38]), (-1,[237, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 4 9 1 true (531/1000) (66/125) (38/125) (1857769/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (531/1000) (3905302593403/13805000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    signed_clause hs C94.terms (by
      have h := p.upper_area.2
      norm_num [C94.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 75, 84, 79, 22], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 1, [85, 74, 83, 76, 23], ⟨18, true, (142343/1000000)⟩⟩, ⟨.polynomial 2, [64, 59, 63, 60, 15], ⟨126, true, (53413/500000)⟩⟩, ⟨.polynomial 3, [82, 51, 80, 55, 23], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 4, [55, 41, 52, 43, 13], ⟨148, true, (70607/500000)⟩⟩, ⟨.polynomial 5, [84, 44, 80, 57, 12], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 6, [85, 38, 80, 53, 22], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 7, [86, 35, 79, 3, 12], ⟨58, true, (116897/500000)⟩⟩]
def state0 : List Endpoint := [⟨58, true, (116897/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (70607/500000)⟩, ⟨358, true, (1583/15625)⟩, ⟨126, true, (53413/500000)⟩, ⟨18, true, (142343/1000000)⟩, ⟨13, true, (54497/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 47, 83, 70, 19], ⟨14, true, (18427/100000)⟩⟩, ⟨.polynomial 9, [71, 41, 67, 45, 11], ⟨127, true, (65249/500000)⟩⟩, ⟨.polynomial 10, [61, 42, 57, 46, 12], ⟨137, true, (7943/50000)⟩⟩, ⟨.polynomial 11, [88, 48, 3, 59, 17], ⟨48, true, (25349/250000)⟩⟩, ⟨.polynomial 12, [60, 40, 52, 49, 18], ⟨489, true, (22067/200000)⟩⟩, ⟨.polynomial 13, [76, 82, 70, 1, 74, 5, 34], ⟨456, true, (26897/250000)⟩⟩, ⟨.polynomial 14, [77, 84, 53, 95, 76, 86, 25], ⟨49, true, (13449/62500)⟩⟩, ⟨.polynomial 15, [94, 51, 90, 64, 14, 53, 22], ⟨47, true, (78287/500000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (78287/500000)⟩, ⟨49, true, (13449/62500)⟩, ⟨456, true, (26897/250000)⟩, ⟨489, true, (22067/200000)⟩, ⟨48, true, (25349/250000)⟩, ⟨137, true, (7943/50000)⟩, ⟨127, true, (65249/500000)⟩, ⟨14, true, (18427/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 47, 40, 74, 69, 48, 17], ⟨279, true, (99807/1000000)⟩⟩, ⟨.polynomial 17, [58, 48, 41, 64, 57, 49, 18], ⟨379, true, (763/6250)⟩⟩, ⟨.polynomial 18, [104, 50, 80, 92, 102, 56, 35], ⟨257, true, (4117/40000)⟩⟩, ⟨.polynomial 19, [81, 88, 10, 74, 103, 53, 42], ⟨168, true, (3111/31250)⟩⟩, ⟨.polynomial 20, [72, 0, 59, 63, 67, 54, 28], ⟨568, true, (99831/1000000)⟩⟩, ⟨.polynomial 21, [68, 45, 52, 62, 66, 51, 26], ⟨178, true, (111363/1000000)⟩⟩, ⟨.polynomial 22, [101, 49, 97, 4, 21, 51, 29], ⟨79, true, (1666/15625)⟩⟩, ⟨.polynomial 23, [97, 0, 52], ⟨59, true, (18289/62500)⟩⟩]
def state2 : List Endpoint := [⟨59, true, (18289/62500)⟩, ⟨79, true, (1666/15625)⟩, ⟨178, true, (111363/1000000)⟩, ⟨568, true, (99831/1000000)⟩, ⟨168, true, (3111/31250)⟩, ⟨257, true, (4117/40000)⟩, ⟨379, true, (763/6250)⟩, ⟨279, true, (99807/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [85, 81, 10], ⟨245, true, (73397/250000)⟩⟩, ⟨.polynomial 25, [82, 80, 4], ⟨258, true, (285831/1000000)⟩⟩, ⟨.polynomial 26, [23, 81, 6], ⟨128, true, (149689/500000)⟩⟩, ⟨.polynomial 27, [32, 9, 56], ⟨357, false, (537909/1000000)⟩⟩, ⟨.polynomial 27, [21, 10, 57], ⟨359, true, (364353/1000000)⟩⟩, ⟨.polynomial 28, [75, 72, 9], ⟨138, true, (17847/62500)⟩⟩, ⟨.polynomial 29, [62, 60, 8], ⟨158, true, (297363/1000000)⟩⟩, ⟨.polynomial 30, [72, 3], ⟨358, true, (132297/1000000)⟩⟩]
def state3 : List Endpoint := [⟨358, true, (132297/1000000)⟩, ⟨158, true, (297363/1000000)⟩, ⟨138, true, (17847/62500)⟩, ⟨359, true, (364353/1000000)⟩, ⟨357, false, (537909/1000000)⟩, ⟨128, true, (149689/500000)⟩, ⟨258, true, (285831/1000000)⟩, ⟨245, true, (73397/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [107], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 32, [72], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [57, 95, 110, 117, 111, 99, 82], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [56, 90, 104, 118, 122, 53], ⟨36, false, (87299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 91, 105, 119, 30, 11, 73], ⟨456, true, (74133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [58, 92, 106, 120, 22, 96, 24], ⟨469, true, (32753/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 3, 107, 116, 22, 87, 71], ⟨467, true, (137089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 4, 108, 117, 114, 86, 8], ⟨156, true, (323473/1000000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (323473/1000000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨469, true, (32753/200000)⟩, ⟨456, true, (74133/500000)⟩, ⟨36, false, (87299/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [56, 72, 111, 114, 109, 19, 20], ⟨678, true, (18977/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [52, 73, 31, 22, 55, 50, 7], ⟨347, false, (337633/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [0, 3, 86, 92, 109, 104, 32], ⟨126, true, (74447/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 75, 32, 36, 130, 128, 127], ⟨27, true, (5381/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 76, 33, 37, 92, 81, 39], ⟨478, true, (101211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [50, 74, 27, 38, 12, 120, 115], ⟨17, true, (9133/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [51, 75, 28, 39, 52, 49], ⟨378, false, (113833/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [0, 6, 12, 91, 134, 3, 129], ⟨26, true, (15803/125000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (15803/125000)⟩, ⟨378, false, (113833/200000)⟩, ⟨17, true, (9133/62500)⟩, ⟨478, true, (101211/1000000)⟩, ⟨27, true, (5381/50000)⟩, ⟨126, true, (74447/500000)⟩, ⟨347, false, (337633/500000)⟩, ⟨678, true, (18977/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨26, true, (15803/125000)⟩, ⟨378, false, (113833/200000)⟩, ⟨17, true, (9133/62500)⟩, ⟨478, true, (101211/1000000)⟩, ⟨126, true, (74447/500000)⟩, ⟨678, true, (18977/200000)⟩, ⟨156, true, (323473/1000000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨469, true, (32753/200000)⟩, ⟨456, true, (74133/500000)⟩, ⟨36, false, (87299/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨358, true, (132297/1000000)⟩, ⟨158, true, (297363/1000000)⟩, ⟨138, true, (17847/62500)⟩, ⟨359, true, (364353/1000000)⟩, ⟨128, true, (149689/500000)⟩, ⟨258, true, (285831/1000000)⟩, ⟨59, true, (18289/62500)⟩, ⟨178, true, (111363/1000000)⟩, ⟨568, true, (99831/1000000)⟩, ⟨168, true, (3111/31250)⟩, ⟨257, true, (4117/40000)⟩, ⟨279, true, (99807/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70607/500000)⟩, ⟨18, true, (142343/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 27, 28, 29, 31, 41, 43, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114, 116, 117, 118, 122, 124, 126, 127, 128, 132, 133, 134, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [1, 5, 11, 65, 13, 2, 28], ⟨16, true, (16591/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [2, 6, 12, 66, 82, 26, 74], ⟨269, true, (124803/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,8, false⟩, [3, 7, 13, 67, 35, 23], ⟨168, false, (20551/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [34, 60, 63, 65, 97, 96, 95], ⟨27, true, (136907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [35, 61, 64, 66, 95, 94, 17], ⟨37, true, (320913/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [36, 62, 65, 67, 45, 44], ⟨247, false, (350737/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [37, 63, 66, 68, 43, 18], ⟨347, false, (112203/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 64, 67, 69, 65, 29, 30], ⟨678, true, (95203/1000000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (95203/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨247, false, (350737/500000)⟩, ⟨37, true, (320913/1000000)⟩, ⟨27, true, (136907/1000000)⟩, ⟨168, false, (20551/50000)⟩, ⟨269, true, (124803/1000000)⟩, ⟨16, true, (16591/100000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [37, 57, 62, 63, 85, 26, 83], ⟨127, true, (152177/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [38, 58, 63, 64, 77, 25, 75], ⟨137, true, (176749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, true⟩, [39, 59, 64, 65, 45, 42], ⟨378, false, (568923/1000000)⟩⟩, ⟨.polynomial 33, [24, 52], ⟨39, true, (56869/250000)⟩⟩, ⟨.polynomial 34, [12, 100, 91], ⟨24, true, (39053/125000)⟩⟩, ⟨.polynomial 35, [102, 98, 24], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 36, [101, 16, 71], ⟨15, true, (10379/31250)⟩⟩, ⟨.polynomial 37, [94, 91, 24], ⟨245, true, (167133/500000)⟩⟩]
def state7 : List Endpoint := [⟨245, true, (167133/500000)⟩, ⟨15, true, (10379/31250)⟩, ⟨38, true, (304069/1000000)⟩, ⟨24, true, (39053/125000)⟩, ⟨39, true, (56869/250000)⟩, ⟨378, false, (568923/1000000)⟩, ⟨137, true, (176749/1000000)⟩, ⟨127, true, (152177/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [95, 14, 24], ⟨249, true, (5962/15625)⟩⟩, ⟨.polynomial 39, [41, 8, 74], ⟨125, true, (174051/500000)⟩⟩, ⟨.polynomial 40, [22, 92, 41], ⟨128, true, (170723/500000)⟩⟩, ⟨.polynomial 41, [89, 84, 26], ⟨347, true, (323089/1000000)⟩⟩, ⟨.polynomial 42, [90, 84, 28], ⟨349, true, (69953/200000)⟩⟩, ⟨.polynomial 43, [88, 32, 44], ⟨138, true, (310621/1000000)⟩⟩, ⟨.polynomial 44, [87, 33, 14], ⟨378, true, (9571/31250)⟩⟩, ⟨.polynomial 45, [34, 87, 73], ⟨389, true, (304069/1000000)⟩⟩]
def state8 : List Endpoint := [⟨389, true, (304069/1000000)⟩, ⟨378, true, (9571/31250)⟩, ⟨138, true, (310621/1000000)⟩, ⟨349, true, (69953/200000)⟩, ⟨347, true, (323089/1000000)⟩, ⟨128, true, (170723/500000)⟩, ⟨125, true, (174051/500000)⟩, ⟨249, true, (5962/15625)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [119, 91, 37, 107, 34], ⟨123, true, (99073/1000000)⟩⟩, ⟨.polynomial 47, [120, 90, 20, 108, 35], ⟨237, true, (22047/200000)⟩⟩, ⟨.polynomial 48, [21, 37, 12, 91, 15], ⟨36, true, (7269/62500)⟩⟩, ⟨.polynomial 49, [98, 92, 97, 17, 20], ⟨136, true, (101437/1000000)⟩⟩, ⟨.polynomial 7, [118, 81, 48, 42, 62], ⟨58, true, (61917/250000)⟩⟩, ⟨.polynomial 50, [42, 92, 14, 100, 65], ⟨14, true, (50741/200000)⟩⟩, ⟨.polynomial 51, [43, 45, 15, 8, 66], ⟨18, true, (212357/1000000)⟩⟩, ⟨.polynomial 52, [44, 87, 117, 99, 73], ⟨139, true, (2279/20000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (2279/20000)⟩, ⟨18, true, (212357/1000000)⟩, ⟨14, true, (50741/200000)⟩, ⟨58, true, (61917/250000)⟩, ⟨136, true, (101437/1000000)⟩, ⟨36, true, (7269/62500)⟩, ⟨237, true, (22047/200000)⟩, ⟨123, true, (99073/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [18, 93, 3, 101, 67], ⟨48, true, (109097/1000000)⟩⟩, ⟨.polynomial 12, [102, 86, 9, 94, 68], ⟨489, true, (28823/250000)⟩⟩, ⟨.polynomial 53, [33, 112, 119, 114, 3, 113, 82], ⟨168, true, (22633/200000)⟩⟩, ⟨.polynomial 54, [41, 113, 0, 19, 50, 114, 74], ⟨568, true, (10903/100000)⟩⟩, ⟨.polynomial 55, [94, 49, 121, 107, 3, 8, 69], ⟨46, true, (22459/200000)⟩⟩, ⟨.polynomial 56, [24, 102, 116, 32, 0, 11, 30], ⟨26, true, (127053/1000000)⟩⟩, ⟨.polynomial 57, [96, 33, 123, 18, 5, 103, 27], ⟨46, true, (61553/500000)⟩⟩, ⟨.polynomial 58, [129, 66, 53, 9, 25, 102, 51], ⟨58, true, (66989/250000)⟩⟩]
def state10 : List Endpoint := [⟨58, true, (66989/250000)⟩, ⟨46, true, (61553/500000)⟩, ⟨26, true, (127053/1000000)⟩, ⟨46, true, (22459/200000)⟩, ⟨568, true, (10903/100000)⟩, ⟨168, true, (22633/200000)⟩, ⟨489, true, (28823/250000)⟩, ⟨48, true, (109097/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨58, true, (66989/250000)⟩, ⟨46, true, (61553/500000)⟩, ⟨26, true, (127053/1000000)⟩, ⟨568, true, (10903/100000)⟩, ⟨489, true, (28823/250000)⟩, ⟨48, true, (109097/1000000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (50741/200000)⟩, ⟨136, true, (101437/1000000)⟩, ⟨36, true, (7269/62500)⟩, ⟨123, true, (99073/1000000)⟩, ⟨389, true, (304069/1000000)⟩, ⟨378, true, (9571/31250)⟩, ⟨349, true, (69953/200000)⟩, ⟨347, true, (323089/1000000)⟩, ⟨128, true, (170723/500000)⟩, ⟨125, true, (174051/500000)⟩, ⟨249, true, (5962/15625)⟩, ⟨15, true, (10379/31250)⟩, ⟨24, true, (39053/125000)⟩, ⟨39, true, (56869/250000)⟩, ⟨127, true, (152177/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨247, false, (350737/500000)⟩, ⟨37, true, (320913/1000000)⟩, ⟨27, true, (136907/1000000)⟩, ⟨168, false, (20551/50000)⟩, ⟨17, true, (9133/62500)⟩, ⟨478, true, (101211/1000000)⟩, ⟨126, true, (74447/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨359, true, (364353/1000000)⟩, ⟨258, true, (285831/1000000)⟩, ⟨59, true, (18289/62500)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70607/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 4, 6, 7, 8, 10, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 25, 27, 28, 31, 33, 34, 35, 36, 37, 42, 43, 44, 51, 52, 53, 57, 59, 60, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 130, 131, 132, 135] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [92, 68, 18, 14, 32, 70, 45], ⟨47, true, (208231/1000000)⟩⟩, ⟨.polynomial 59, [94, 65, 14, 19, 21, 72, 46], ⟨49, true, (2937/12500)⟩⟩, ⟨.polynomial 17, [14, 66, 60, 76, 13, 67, 41], ⟨379, true, (63977/500000)⟩⟩, ⟨.polynomial 18, [22, 68, 87, 94, 97, 73, 55], ⟨257, true, (107053/1000000)⟩⟩, ⟨.polynomial 60, [20, 93, 22, 83, 98, 7, 30], ⟨25, true, (89291/500000)⟩⟩, ⟨.polynomial 61, [19, 94, 4, 35, 29, 71, 60], ⟨678, true, (12779/125000)⟩⟩, ⟨.polynomial 62, [80, 95, 24, 36, 38, 9, 60], ⟨168, true, (27129/200000)⟩⟩, ⟨.polynomial 63, [40, 96, 42, 37, 27, 10, 61], ⟨689, true, (53187/500000)⟩⟩]
def state11 : List Endpoint := [⟨689, true, (53187/500000)⟩, ⟨168, true, (27129/200000)⟩, ⟨678, true, (12779/125000)⟩, ⟨25, true, (89291/500000)⟩, ⟨257, true, (107053/1000000)⟩, ⟨379, true, (63977/500000)⟩, ⟨49, true, (2937/12500)⟩, ⟨47, true, (208231/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 20, [86, 1, 79, 38, 82, 74, 39], ⟨568, true, (34311/250000)⟩⟩, ⟨.polynomial 21, [83, 67, 73, 21, 15, 72, 52], ⟨178, true, (117319/1000000)⟩⟩, ⟨.polynomial 22, [102, 70, 28, 7, 42, 72, 55], ⟨79, true, (134289/1000000)⟩⟩, ⟨.polynomial 64, [27, 69, 26, 73, 45, 71, 50], ⟨279, true, (27369/250000)⟩⟩, ⟨.polynomial 65, [104, 71, 30, 23, 44, 73, 57], ⟨89, true, (26023/100000)⟩⟩, ⟨.polynomial 66, [15, 14, 96], ⟨24, true, (343159/1000000)⟩⟩, ⟨.polynomial 67, [23, 15, 90], ⟨34, true, (33241/100000)⟩⟩, ⟨.polynomial 68, [24, 104, 45], ⟨38, true, (327373/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (327373/1000000)⟩, ⟨34, true, (33241/100000)⟩, ⟨24, true, (343159/1000000)⟩, ⟨89, true, (26023/100000)⟩, ⟨279, true, (27369/250000)⟩, ⟨79, true, (134289/1000000)⟩, ⟨178, true, (117319/1000000)⟩, ⟨568, true, (34311/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [107, 5, 78], ⟨59, true, (320289/1000000)⟩⟩, ⟨.polynomial 69, [13, 38, 82], ⟨125, true, (35223/100000)⟩⟩, ⟨.polynomial 25, [99, 97, 9], ⟨258, true, (80811/250000)⟩⟩, ⟨.polynomial 26, [48, 98, 12], ⟨128, true, (377539/1000000)⟩⟩, ⟨.polynomial 27, [63, 17, 82], ⟨357, false, (106407/200000)⟩⟩, ⟨.polynomial 27, [57, 18, 83], ⟨359, true, (370227/1000000)⟩⟩, ⟨.polynomial 28, [30, 52, 15], ⟨138, true, (355151/1000000)⟩⟩, ⟨.polynomial 70, [96, 53, 17], ⟨378, true, (313301/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (313301/1000000)⟩, ⟨138, true, (355151/1000000)⟩, ⟨359, true, (370227/1000000)⟩, ⟨357, false, (106407/200000)⟩, ⟨128, true, (377539/1000000)⟩, ⟨258, true, (80811/250000)⟩, ⟨125, true, (35223/100000)⟩, ⟨59, true, (320289/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [54, 96, 16], ⟨389, true, (317443/1000000)⟩⟩, ⟨.polynomial 29, [90, 88, 15], ⟨158, true, (303319/1000000)⟩⟩, ⟨.polynomial 30, [2, 5], ⟨358, true, (150361/1000000)⟩⟩, ⟨.polynomial 31, [45], ⟨13, true, (10379/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 111, 29, 30, 12, 114, 103], ⟨368, true, (124589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 108, 118, 31, 36, 113, 66], ⟨146, true, (216997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [86, 109, 119, 32, 28, 47, 34], ⟨469, true, (91449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [84, 2, 120, 40, 84], ⟨36, false, (172497/500000)⟩⟩]
def state14 : List Endpoint := [⟨36, false, (172497/500000)⟩, ⟨469, true, (91449/500000)⟩, ⟨146, true, (216997/1000000)⟩, ⟨368, true, (124589/1000000)⟩, ⟨13, true, (10379/31250)⟩, ⟨358, true, (150361/1000000)⟩, ⟨158, true, (303319/1000000)⟩, ⟨389, true, (317443/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [85, 3, 121, 41, 31, 46, 60], ⟨467, true, (16159/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [86, 4, 122, 42, 51, 107, 7], ⟨156, true, (347117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [87, 5, 123, 43, 21, 9], ⟨689, true, (55053/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [86, 100, 62, 126, 40, 104, 72], ⟨478, true, (51031/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [87, 101, 63, 127, 125, 27, 29], ⟨678, true, (21761/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [59, 4, 110, 113, 132, 23, 62], ⟨26, true, (141747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [60, 5, 111, 114, 48, 122, 59], ⟨126, true, (16793/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [61, 6, 112, 115, 124, 56, 27], ⟨269, true, (143567/1000000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (143567/1000000)⟩, ⟨126, true, (16793/100000)⟩, ⟨26, true, (141747/1000000)⟩, ⟨678, true, (21761/200000)⟩, ⟨478, true, (51031/500000)⟩, ⟨689, true, (55053/500000)⟩, ⟨156, true, (347117/1000000)⟩, ⟨467, true, (16159/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨269, true, (143567/1000000)⟩, ⟨126, true, (16793/100000)⟩, ⟨26, true, (141747/1000000)⟩, ⟨678, true, (21761/200000)⟩, ⟨478, true, (51031/500000)⟩, ⟨689, true, (55053/500000)⟩, ⟨156, true, (347117/1000000)⟩, ⟨467, true, (16159/100000)⟩, ⟨36, false, (172497/500000)⟩, ⟨469, true, (91449/500000)⟩, ⟨146, true, (216997/1000000)⟩, ⟨368, true, (124589/1000000)⟩, ⟨13, true, (10379/31250)⟩, ⟨358, true, (150361/1000000)⟩, ⟨138, true, (355151/1000000)⟩, ⟨359, true, (370227/1000000)⟩, ⟨128, true, (377539/1000000)⟩, ⟨258, true, (80811/250000)⟩, ⟨125, true, (35223/100000)⟩, ⟨59, true, (320289/1000000)⟩, ⟨38, true, (327373/1000000)⟩, ⟨34, true, (33241/100000)⟩, ⟨24, true, (343159/1000000)⟩, ⟨568, true, (34311/250000)⟩, ⟨168, true, (27129/200000)⟩, ⟨25, true, (89291/500000)⟩, ⟨257, true, (107053/1000000)⟩, ⟨379, true, (63977/500000)⟩, ⟨58, true, (66989/250000)⟩, ⟨46, true, (61553/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨136, true, (101437/1000000)⟩, ⟨15, true, (10379/31250)⟩, ⟨347, false, (112203/200000)⟩, ⟨247, false, (350737/500000)⟩, ⟨37, true, (320913/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70607/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 20, 21, 22, 23, 24, 25, 26, 31, 33, 35, 36, 37, 40, 41, 46, 48, 58, 62, 63, 64, 71, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 129, 130, 131, 132, 134, 135] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [33, 7, 72, 75, 30, 66, 59], ⟨169, true, (49517/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 62, 28, 38, 13, 33, 88], ⟨17, true, (5099/31250)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [46, 63, 29, 39, 47, 44], ⟨378, false, (141863/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [0, 6, 14, 75, 38, 23], ⟨36, true, (7757/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [45, 68, 71, 73, 26, 29, 94], ⟨27, true, (148279/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [46, 69, 72, 74, 26, 94, 17], ⟨37, true, (364699/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [45, 64, 67, 68, 24, 22, 85], ⟨127, true, (1323/8000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 65, 68, 69, 80, 21, 37], ⟨137, true, (100693/500000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (100693/500000)⟩, ⟨127, true, (1323/8000)⟩, ⟨37, true, (364699/1000000)⟩, ⟨27, true, (148279/1000000)⟩, ⟨36, true, (7757/62500)⟩, ⟨378, false, (141863/250000)⟩, ⟨17, true, (5099/31250)⟩, ⟨169, true, (49517/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [47, 66, 69, 70, 14, 32, 7], ⟨167, true, (68463/500000)⟩⟩, ⟨.polynomial 33, [21, 60], ⟨39, true, (33849/125000)⟩⟩, ⟨.polynomial 34, [12, 39, 92], ⟨24, true, (357853/1000000)⟩⟩, ⟨.polynomial 72, [7, 40, 86], ⟨34, true, (170109/500000)⟩⟩, ⟨.polynomial 35, [8, 98, 23], ⟨38, true, (341701/1000000)⟩⟩, ⟨.polynomial 36, [101, 11, 77], ⟨15, true, (21823/62500)⟩⟩, ⟨.polynomial 73, [96, 15, 24], ⟨124, true, (477927/1000000)⟩⟩, ⟨.polynomial 38, [97, 15, 24], ⟨249, true, (83893/200000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (83893/200000)⟩, ⟨124, true, (477927/1000000)⟩, ⟨15, true, (21823/62500)⟩, ⟨38, true, (341701/1000000)⟩, ⟨34, true, (170109/500000)⟩, ⟨24, true, (357853/1000000)⟩, ⟨39, true, (33849/125000)⟩, ⟨167, true, (68463/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [42, 9, 80], ⟨125, true, (91357/250000)⟩⟩, ⟨.polynomial 40, [18, 95, 41], ⟨128, true, (15863/40000)⟩⟩, ⟨.polynomial 41, [93, 90, 25], ⟨347, true, (34759/100000)⟩⟩, ⟨.polynomial 42, [94, 90, 28], ⟨349, true, (184449/500000)⟩⟩, ⟨.polynomial 44, [92, 31, 23], ⟨378, true, (163197/500000)⟩⟩, ⟨.polynomial 45, [32, 92, 26], ⟨389, true, (65539/200000)⟩⟩, ⟨.polynomial 46, [113, 53, 34, 106, 30], ⟨123, true, (29219/250000)⟩⟩, ⟨.polynomial 47, [114, 95, 17, 107, 31], ⟨237, true, (123381/1000000)⟩⟩]
def state18 : List Endpoint := [⟨237, true, (123381/1000000)⟩, ⟨123, true, (29219/250000)⟩, ⟨389, true, (65539/200000)⟩, ⟨378, true, (163197/500000)⟩, ⟨349, true, (184449/500000)⟩, ⟨347, true, (34759/100000)⟩, ⟨128, true, (15863/40000)⟩, ⟨125, true, (91357/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 74, [115, 2, 14, 107, 78], ⟨239, true, (19787/200000)⟩⟩, ⟨.polynomial 48, [19, 36, 12, 97, 22], ⟨36, true, (68037/500000)⟩⟩, ⟨.polynomial 50, [38, 96, 12, 102, 72], ⟨14, true, (279077/1000000)⟩⟩, ⟨.polynomial 52, [39, 90, 114, 100, 79], ⟨139, true, (121437/1000000)⟩⟩, ⟨.polynomial 11, [15, 96, 56, 102, 73], ⟨48, true, (120549/1000000)⟩⟩, ⟨.polynomial 12, [103, 89, 7, 97, 74], ⟨489, true, (29991/250000)⟩⟩, ⟨.polynomial 75, [21, 115, 102, 15, 22, 112, 64], ⟨136, true, (21643/200000)⟩⟩, ⟨.polynomial 56, [20, 103, 113, 25, 60, 7, 64], ⟨26, true, (36713/250000)⟩⟩]
def state19 : List Endpoint := [⟨26, true, (36713/250000)⟩, ⟨136, true, (21643/200000)⟩, ⟨489, true, (29991/250000)⟩, ⟨48, true, (120549/1000000)⟩, ⟨139, true, (121437/1000000)⟩, ⟨14, true, (279077/1000000)⟩, ⟨36, true, (68037/500000)⟩, ⟨239, true, (19787/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [97, 26, 118, 13, 3, 104, 29], ⟨46, true, (68247/500000)⟩⟩, ⟨.polynomial 58, [122, 71, 46, 6, 20, 103, 69], ⟨58, true, (147083/500000)⟩⟩, ⟨.polynomial 76, [125, 99, 117, 1, 21, 116, 90], ⟨346, true, (12507/125000)⟩⟩, ⟨.polynomial 15, [124, 102, 21, 16, 47, 104, 81], ⟨47, true, (229909/1000000)⟩⟩, ⟨.polynomial 59, [24, 99, 16, 22, 26, 106, 82], ⟨49, true, (67313/250000)⟩⟩, ⟨.polynomial 17, [16, 100, 95, 110, 15, 101, 77], ⟨379, true, (26573/200000)⟩⟩, ⟨.polynomial 18, [27, 102, 23, 126, 128, 107, 91], ⟨257, true, (114711/1000000)⟩⟩, ⟨.polynomial 62, [112, 125, 25, 50, 51, 62, 94], ⟨168, true, (78919/500000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (78919/500000)⟩, ⟨257, true, (114711/1000000)⟩, ⟨379, true, (26573/200000)⟩, ⟨49, true, (67313/250000)⟩, ⟨47, true, (229909/1000000)⟩, ⟨346, true, (12507/125000)⟩, ⟨58, true, (147083/500000)⟩, ⟨46, true, (68247/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨168, true, (78919/500000)⟩, ⟨257, true, (114711/1000000)⟩, ⟨379, true, (26573/200000)⟩, ⟨49, true, (67313/250000)⟩, ⟨47, true, (229909/1000000)⟩, ⟨346, true, (12507/125000)⟩, ⟨58, true, (147083/500000)⟩, ⟨46, true, (68247/500000)⟩, ⟨26, true, (36713/250000)⟩, ⟨136, true, (21643/200000)⟩, ⟨489, true, (29991/250000)⟩, ⟨48, true, (120549/1000000)⟩, ⟨139, true, (121437/1000000)⟩, ⟨14, true, (279077/1000000)⟩, ⟨36, true, (68037/500000)⟩, ⟨239, true, (19787/200000)⟩, ⟨123, true, (29219/250000)⟩, ⟨378, true, (163197/500000)⟩, ⟨347, true, (34759/100000)⟩, ⟨128, true, (15863/40000)⟩, ⟨125, true, (91357/250000)⟩, ⟨249, true, (83893/200000)⟩, ⟨124, true, (477927/1000000)⟩, ⟨15, true, (21823/62500)⟩, ⟨39, true, (33849/125000)⟩, ⟨137, true, (100693/500000)⟩, ⟨127, true, (1323/8000)⟩, ⟨37, true, (364699/1000000)⟩, ⟨27, true, (148279/1000000)⟩, ⟨17, true, (5099/31250)⟩, ⟨126, true, (16793/100000)⟩, ⟨478, true, (51031/500000)⟩, ⟨467, true, (16159/100000)⟩, ⟨368, true, (124589/1000000)⟩, ⟨13, true, (10379/31250)⟩, ⟨359, true, (370227/1000000)⟩, ⟨258, true, (80811/250000)⟩, ⟨59, true, (320289/1000000)⟩, ⟨568, true, (34311/250000)⟩, ⟨347, false, (112203/200000)⟩, ⟨247, false, (350737/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70607/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 38, 41, 44, 47, 51, 52, 55, 57, 59, 63, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [35, 89, 37, 33, 24, 38, 60], ⟨689, true, (127211/1000000)⟩⟩, ⟨.polynomial 20, [81, 1, 75, 34, 78, 71, 42], ⟨568, true, (143569/1000000)⟩⟩, ⟨.polynomial 77, [73, 35, 27, 72, 20, 2, 43], ⟨678, true, (118139/1000000)⟩⟩, ⟨.polynomial 21, [80, 66, 71, 20, 15, 70, 52], ⟨178, true, (120729/1000000)⟩⟩, ⟨.polynomial 22, [96, 68, 27, 6, 38, 70, 55], ⟨79, true, (14437/100000)⟩⟩, ⟨.polynomial 64, [25, 68, 24, 71, 41, 69, 50], ⟨279, true, (121807/1000000)⟩⟩, ⟨.polynomial 66, [14, 13, 91], ⟨24, true, (188173/500000)⟩⟩, ⟨.polynomial 67, [21, 14, 12], ⟨34, true, (23289/62500)⟩⟩]
def state21 : List Endpoint := [⟨34, true, (23289/62500)⟩, ⟨24, true, (188173/500000)⟩, ⟨279, true, (121807/1000000)⟩, ⟨79, true, (14437/100000)⟩, ⟨178, true, (120729/1000000)⟩, ⟨678, true, (118139/1000000)⟩, ⟨568, true, (143569/1000000)⟩, ⟨689, true, (127211/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 68, [22, 97, 41], ⟨38, true, (353663/1000000)⟩⟩, ⟨.polynomial 23, [100, 4, 75], ⟨59, true, (33037/100000)⟩⟩, ⟨.polynomial 69, [11, 36, 79], ⟨125, true, (186543/500000)⟩⟩, ⟨.polynomial 25, [94, 92, 9], ⟨258, true, (329569/1000000)⟩⟩, ⟨.polynomial 26, [42, 93, 12], ⟨128, true, (26173/62500)⟩⟩, ⟨.polynomial 78, [18, 89, 45], ⟨347, true, (177323/500000)⟩⟩, ⟨.polynomial 27, [63, 16, 80], ⟨357, false, (131781/250000)⟩⟩, ⟨.polynomial 27, [57, 17, 81], ⟨359, true, (187569/500000)⟩⟩]
def state22 : List Endpoint := [⟨359, true, (187569/500000)⟩, ⟨357, false, (131781/250000)⟩, ⟨347, true, (177323/500000)⟩, ⟨128, true, (26173/62500)⟩, ⟨258, true, (329569/1000000)⟩, ⟨125, true, (186543/500000)⟩, ⟨59, true, (33037/100000)⟩, ⟨38, true, (353663/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 28, [25, 49, 16], ⟨138, true, (195321/500000)⟩⟩, ⟨.polynomial 70, [93, 50, 14], ⟨378, true, (20983/62500)⟩⟩, ⟨.polynomial 30, [0, 3], ⟨358, true, (10171/62500)⟩⟩, ⟨.polynomial 31, [42], ⟨13, true, (21823/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 105, 27, 28, 11, 106, 98], ⟨368, true, (32033/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 102, 110, 29, 34, 43, 64], ⟨146, true, (44869/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 103, 111, 30, 25, 43, 32], ⟨469, true, (99289/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [82, 2, 112, 37, 82], ⟨36, false, (341451/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, false, (341451/1000000)⟩, ⟨469, true, (99289/500000)⟩, ⟨146, true, (44869/200000)⟩, ⟨368, true, (32033/250000)⟩, ⟨13, true, (21823/62500)⟩, ⟨358, true, (10171/62500)⟩, ⟨378, true, (20983/62500)⟩, ⟨138, true, (195321/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [83, 3, 113, 38, 28, 10, 55], ⟨467, true, (86467/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [84, 4, 114, 39, 54, 50, 21], ⟨167, true, (8983/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [83, 95, 55, 117, 50, 75, 38], ⟨379, false, (48551/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 96, 56, 118, 38, 99, 70], ⟨478, true, (4147/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [67, 3, 104, 33, 122, 21, 56], ⟨26, true, (149829/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [68, 4, 105, 34, 45, 51, 55], ⟨126, true, (185377/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [69, 5, 106, 35, 45, 51, 24], ⟨269, true, (39037/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [80, 97, 33, 73, 11, 54, 121], ⟨17, true, (169839/1000000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (169839/1000000)⟩, ⟨269, true, (39037/250000)⟩, ⟨126, true, (185377/1000000)⟩, ⟨26, true, (149829/1000000)⟩, ⟨478, true, (4147/40000)⟩, ⟨379, false, (48551/100000)⟩, ⟨167, true, (8983/62500)⟩, ⟨467, true, (86467/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨17, true, (169839/1000000)⟩, ⟨269, true, (39037/250000)⟩, ⟨126, true, (185377/1000000)⟩, ⟨26, true, (149829/1000000)⟩, ⟨478, true, (4147/40000)⟩, ⟨379, false, (48551/100000)⟩, ⟨167, true, (8983/62500)⟩, ⟨467, true, (86467/500000)⟩, ⟨36, false, (341451/1000000)⟩, ⟨469, true, (99289/500000)⟩, ⟨146, true, (44869/200000)⟩, ⟨368, true, (32033/250000)⟩, ⟨13, true, (21823/62500)⟩, ⟨358, true, (10171/62500)⟩, ⟨138, true, (195321/500000)⟩, ⟨359, true, (187569/500000)⟩, ⟨128, true, (26173/62500)⟩, ⟨258, true, (329569/1000000)⟩, ⟨125, true, (186543/500000)⟩, ⟨59, true, (33037/100000)⟩, ⟨38, true, (353663/1000000)⟩, ⟨34, true, (23289/62500)⟩, ⟨678, true, (118139/1000000)⟩, ⟨568, true, (143569/1000000)⟩, ⟨689, true, (127211/1000000)⟩, ⟨168, true, (78919/500000)⟩, ⟨257, true, (114711/1000000)⟩, ⟨379, true, (26573/200000)⟩, ⟨346, true, (12507/125000)⟩, ⟨58, true, (147083/500000)⟩, ⟨46, true, (68247/500000)⟩, ⟨139, true, (121437/1000000)⟩, ⟨137, true, (100693/500000)⟩, ⟨37, true, (364699/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨247, false, (350737/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70607/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 37, 38, 39, 44, 57, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [44, 61, 27, 37, 45, 42], ⟨378, false, (566019/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [0, 23, 12, 72, 34, 21], ⟨36, true, (140667/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,1, true⟩, [1, 24, 13, 73, 34, 16], ⟨136, true, (109773/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [44, 67, 69, 71, 24, 90, 15], ⟨37, true, (382749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [43, 62, 65, 66, 22, 20, 81], ⟨127, true, (173639/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 63, 66, 67, 77, 19, 36], ⟨137, true, (52901/250000)⟩⟩, ⟨.polynomial 33, [18, 57], ⟨39, true, (56937/200000)⟩⟩, ⟨.polynomial 34, [10, 37, 87], ⟨24, true, (379323/1000000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (379323/1000000)⟩, ⟨39, true, (56937/200000)⟩, ⟨137, true, (52901/250000)⟩, ⟨127, true, (173639/1000000)⟩, ⟨37, true, (382749/1000000)⟩, ⟨136, true, (109773/1000000)⟩, ⟨36, true, (140667/1000000)⟩, ⟨378, false, (566019/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [6, 38, 36], ⟨34, true, (377217/1000000)⟩⟩, ⟨.polynomial 35, [7, 93, 20], ⟨38, true, (361799/1000000)⟩⟩, ⟨.polynomial 36, [96, 10, 74], ⟨15, true, (355839/1000000)⟩⟩, ⟨.polynomial 73, [91, 13, 21], ⟨124, true, (251361/500000)⟩⟩, ⟨.polynomial 38, [92, 13, 21], ⟨249, true, (223863/500000)⟩⟩, ⟨.polynomial 39, [39, 8, 77], ⟨125, true, (7627/20000)⟩⟩, ⟨.polynomial 40, [16, 90, 39], ⟨128, true, (87243/200000)⟩⟩, ⟨.polynomial 41, [43, 86, 22], ⟨347, true, (36599/100000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (36599/100000)⟩, ⟨128, true, (87243/200000)⟩, ⟨125, true, (7627/20000)⟩, ⟨249, true, (223863/500000)⟩, ⟨124, true, (251361/500000)⟩, ⟨15, true, (355839/1000000)⟩, ⟨38, true, (361799/1000000)⟩, ⟨34, true, (377217/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 42, [44, 86, 25], ⟨349, true, (195817/500000)⟩⟩, ⟨.polynomial 43, [14, 28, 42], ⟨138, true, (395743/1000000)⟩⟩, ⟨.polynomial 44, [89, 29, 40], ⟨378, true, (339271/1000000)⟩⟩, ⟨.polynomial 45, [30, 89, 43], ⟨389, true, (348343/1000000)⟩⟩, ⟨.polynomial 46, [109, 17, 32, 102, 28], ⟨123, true, (1/8)⟩⟩, ⟨.polynomial 47, [110, 92, 17, 103, 29], ⟨237, true, (64789/500000)⟩⟩, ⟨.polynomial 74, [111, 2, 15, 103, 76], ⟨239, true, (20929/200000)⟩⟩, ⟨.polynomial 48, [19, 34, 13, 94, 22], ⟨36, true, (146089/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (146089/1000000)⟩, ⟨239, true, (20929/200000)⟩, ⟨237, true, (64789/500000)⟩, ⟨123, true, (1/8)⟩, ⟨389, true, (348343/1000000)⟩, ⟨378, true, (339271/1000000)⟩, ⟨138, true, (395743/1000000)⟩, ⟨349, true, (195817/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [36, 93, 13, 98, 70], ⟨14, true, (287813/1000000)⟩⟩, ⟨.polynomial 52, [37, 88, 110, 97, 77], ⟨139, true, (61919/500000)⟩⟩, ⟨.polynomial 79, [63, 84, 7, 87, 31], ⟨578, true, (93581/1000000)⟩⟩, ⟨.polynomial 11, [17, 94, 56, 100, 72], ⟨48, true, (64853/500000)⟩⟩, ⟨.polynomial 12, [101, 88, 8, 95, 73], ⟨489, true, (62023/500000)⟩⟩, ⟨.polynomial 75, [35, 112, 100, 17, 23, 109, 64], ⟨136, true, (113759/1000000)⟩⟩, ⟨.polynomial 80, [68, 112, 12, 110, 103, 32, 66], ⟨268, true, (23293/250000)⟩⟩, ⟨.polynomial 56, [23, 102, 111, 27, 61, 9, 65], ⟨26, true, (31571/200000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (31571/200000)⟩, ⟨268, true, (23293/250000)⟩, ⟨136, true, (113759/1000000)⟩, ⟨489, true, (62023/500000)⟩, ⟨48, true, (64853/500000)⟩, ⟨578, true, (93581/1000000)⟩, ⟨139, true, (61919/500000)⟩, ⟨14, true, (287813/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨26, true, (31571/200000)⟩, ⟨268, true, (23293/250000)⟩, ⟨136, true, (113759/1000000)⟩, ⟨489, true, (62023/500000)⟩, ⟨48, true, (64853/500000)⟩, ⟨578, true, (93581/1000000)⟩, ⟨139, true, (61919/500000)⟩, ⟨14, true, (287813/1000000)⟩, ⟨36, true, (146089/1000000)⟩, ⟨239, true, (20929/200000)⟩, ⟨123, true, (1/8)⟩, ⟨389, true, (348343/1000000)⟩, ⟨378, true, (339271/1000000)⟩, ⟨349, true, (195817/500000)⟩, ⟨347, true, (36599/100000)⟩, ⟨128, true, (87243/200000)⟩, ⟨125, true, (7627/20000)⟩, ⟨249, true, (223863/500000)⟩, ⟨124, true, (251361/500000)⟩, ⟨15, true, (355839/1000000)⟩, ⟨38, true, (361799/1000000)⟩, ⟨34, true, (377217/1000000)⟩, ⟨24, true, (379323/1000000)⟩, ⟨39, true, (56937/200000)⟩, ⟨137, true, (52901/250000)⟩, ⟨127, true, (173639/1000000)⟩, ⟨37, true, (382749/1000000)⟩, ⟨378, false, (566019/1000000)⟩, ⟨17, true, (169839/1000000)⟩, ⟨126, true, (185377/1000000)⟩, ⟨478, true, (4147/40000)⟩, ⟨467, true, (86467/500000)⟩, ⟨146, true, (44869/200000)⟩, ⟨368, true, (32033/250000)⟩, ⟨13, true, (21823/62500)⟩, ⟨358, true, (10171/62500)⟩, ⟨359, true, (187569/500000)⟩, ⟨258, true, (329569/1000000)⟩, ⟨59, true, (33037/100000)⟩, ⟨568, true, (143569/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (70607/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 36, 39, 42, 43, 44, 45, 47, 49, 51, 55, 66, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [66, 26, 83, 14, 4, 72, 27], ⟨46, true, (144333/1000000)⟩⟩, ⟨.polynomial 58, [87, 44, 36, 8, 21, 71, 42], ⟨58, true, (61741/200000)⟩⟩, ⟨.polynomial 76, [90, 68, 82, 1, 22, 81, 61], ⟨346, true, (2099/20000)⟩⟩, ⟨.polynomial 15, [89, 70, 22, 17, 37, 72, 52], ⟨47, true, (241833/1000000)⟩⟩, ⟨.polynomial 59, [25, 68, 17, 23, 27, 74, 53], ⟨49, true, (289639/1000000)⟩⟩, ⟨.polynomial 17, [17, 69, 66, 78, 16, 70, 50], ⟨379, true, (136627/1000000)⟩⟩, ⟨.polynomial 18, [28, 71, 24, 91, 93, 75, 62], ⟨257, true, (4817/40000)⟩⟩, ⟨.polynomial 62, [80, 90, 26, 40, 41, 46, 65], ⟨168, true, (41353/250000)⟩⟩]
def state29 : List Endpoint := [⟨168, true, (41353/250000)⟩, ⟨257, true, (4817/40000)⟩, ⟨379, true, (136627/1000000)⟩, ⟨49, true, (289639/1000000)⟩, ⟨47, true, (241833/1000000)⟩, ⟨346, true, (2099/20000)⟩, ⟨58, true, (61741/200000)⟩, ⟨46, true, (144333/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [44, 91, 46, 41, 31, 47, 66], ⟨689, true, (13473/100000)⟩⟩, ⟨.polynomial 20, [84, 1, 79, 42, 82, 75, 50], ⟨568, true, (73119/500000)⟩⟩, ⟨.polynomial 77, [77, 43, 34, 76, 24, 2, 51], ⟨678, true, (127787/1000000)⟩⟩, ⟨.polynomial 21, [84, 72, 75, 23, 17, 16, 58], ⟨178, true, (122711/1000000)⟩⟩, ⟨.polynomial 22, [98, 74, 31, 6, 46, 75, 61], ⟨79, true, (37179/250000)⟩⟩, ⟨.polynomial 64, [29, 74, 28, 76, 50, 75, 58], ⟨279, true, (64377/500000)⟩⟩, ⟨.polynomial 66, [14, 13, 93], ⟨24, true, (98797/250000)⟩⟩, ⟨.polynomial 67, [23, 14, 12], ⟨34, true, (98843/250000)⟩⟩]
def state30 : List Endpoint := [⟨34, true, (98843/250000)⟩, ⟨24, true, (98797/250000)⟩, ⟨279, true, (64377/500000)⟩, ⟨79, true, (37179/250000)⟩, ⟨178, true, (122711/1000000)⟩, ⟨678, true, (127787/1000000)⟩, ⟨568, true, (73119/500000)⟩, ⟨689, true, (13473/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 68, [24, 99, 49], ⟨38, true, (367221/1000000)⟩⟩, ⟨.polynomial 23, [102, 4, 80], ⟨59, true, (83679/250000)⟩⟩, ⟨.polynomial 69, [11, 43, 83], ⟨125, true, (48383/125000)⟩⟩, ⟨.polynomial 25, [96, 20, 9], ⟨258, true, (33241/100000)⟩⟩, ⟨.polynomial 26, [49, 21, 12], ⟨128, true, (443961/1000000)⟩⟩, ⟨.polynomial 81, [18, 23, 53], ⟨134, true, (221527/500000)⟩⟩, ⟨.polynomial 78, [19, 94, 53], ⟨347, true, (92721/250000)⟩⟩, ⟨.polynomial 27, [70, 17, 86], ⟨357, false, (261681/500000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (261681/500000)⟩, ⟨347, true, (92721/250000)⟩, ⟨134, true, (221527/500000)⟩, ⟨128, true, (443961/1000000)⟩, ⟨258, true, (33241/100000)⟩, ⟨125, true, (48383/125000)⟩, ⟨59, true, (83679/250000)⟩, ⟨38, true, (367221/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 27, [66, 18, 87], ⟨359, true, (3789/10000)⟩⟩, ⟨.polynomial 28, [27, 58, 17], ⟨138, true, (407303/1000000)⟩⟩, ⟨.polynomial 70, [98, 59, 15], ⟨378, true, (348919/1000000)⟩⟩, ⟨.polynomial 82, [32, 90, 88], ⟨589, true, (279581/1000000)⟩⟩, ⟨.polynomial 30, [1, 4], ⟨358, true, (170413/1000000)⟩⟩, ⟨.polynomial 31, [48], ⟨13, true, (355839/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨145, false, (278473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [91, 110, 30, 31, 14, 111, 105], ⟨368, true, (3249/25000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (3249/25000)⟩, ⟨145, false, (278473/500000)⟩, ⟨13, true, (355839/1000000)⟩, ⟨358, true, (170413/1000000)⟩, ⟨589, true, (279581/1000000)⟩, ⟨378, true, (348919/1000000)⟩, ⟨138, true, (407303/1000000)⟩, ⟨359, true, (3789/10000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 33, 115, 32, 39, 50, 75], ⟨146, true, (115133/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [92, 34, 116, 33, 28, 50, 36], ⟨469, true, (41961/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [91, 2, 117, 42, 91], ⟨36, false, (339623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 3, 118, 43, 31, 12, 65], ⟨467, true, (89881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [93, 4, 119, 44, 64, 60, 24], ⟨167, true, (37073/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [94, 5, 120, 45, 24, 31, 98], ⟨679, true, (56541/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [93, 103, 66, 123, 61, 85, 44], ⟨379, false, (241607/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [94, 104, 67, 124, 43, 107, 82], ⟨478, true, (52483/500000)⟩⟩]
def state33 : List Endpoint := [⟨478, true, (52483/500000)⟩, ⟨379, false, (241607/500000)⟩, ⟨679, true, (56541/500000)⟩, ⟨167, true, (37073/250000)⟩, ⟨467, true, (89881/500000)⟩, ⟨36, false, (339623/1000000)⟩, ⟨469, true, (41961/200000)⟩, ⟨146, true, (115133/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨478, true, (52483/500000)⟩, ⟨379, false, (241607/500000)⟩, ⟨679, true, (56541/500000)⟩, ⟨167, true, (37073/250000)⟩, ⟨467, true, (89881/500000)⟩, ⟨36, false, (339623/1000000)⟩, ⟨469, true, (41961/200000)⟩, ⟨146, true, (115133/500000)⟩, ⟨368, true, (3249/25000)⟩, ⟨145, false, (278473/500000)⟩, ⟨13, true, (355839/1000000)⟩, ⟨358, true, (170413/1000000)⟩, ⟨589, true, (279581/1000000)⟩, ⟨138, true, (407303/1000000)⟩, ⟨359, true, (3789/10000)⟩, ⟨128, true, (443961/1000000)⟩, ⟨258, true, (33241/100000)⟩, ⟨125, true, (48383/125000)⟩, ⟨59, true, (83679/250000)⟩, ⟨38, true, (367221/1000000)⟩, ⟨34, true, (98843/250000)⟩, ⟨24, true, (98797/250000)⟩, ⟨279, true, (64377/500000)⟩, ⟨678, true, (127787/1000000)⟩, ⟨568, true, (73119/500000)⟩, ⟨689, true, (13473/100000)⟩, ⟨168, true, (41353/250000)⟩, ⟨257, true, (4817/40000)⟩, ⟨379, true, (136627/1000000)⟩, ⟨346, true, (2099/20000)⟩, ⟨58, true, (61741/200000)⟩, ⟨46, true, (144333/1000000)⟩, ⟨268, true, (23293/250000)⟩, ⟨578, true, (93581/1000000)⟩, ⟨139, true, (61919/500000)⟩, ⟨239, true, (20929/200000)⟩, ⟨123, true, (1/8)⟩, ⟨249, true, (223863/500000)⟩, ⟨124, true, (251361/500000)⟩, ⟨15, true, (355839/1000000)⟩, ⟨137, true, (52901/250000)⟩, ⟨127, true, (173639/1000000)⟩, ⟨37, true, (382749/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 37, 38, 39, 41, 45, 46, 49, 50, 57, 58, 59, 64, 65, 66, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 4, 74, 29, 36, 38, 41], ⟨126, true, (98357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [44, 5, 75, 30, 36, 38, 23], ⟨269, true, (166027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [53, 69, 42, 47, 52, 50], ⟨378, false, (112751/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 68, 31, 48, 13, 42, 89], ⟨17, true, (173153/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 27, 12, 78, 46, 23], ⟨36, true, (37203/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,1, true⟩, [2, 28, 13, 79, 45, 18], ⟨136, true, (115971/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 73, 75, 77, 26, 94, 16], ⟨37, true, (391467/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [16, 74, 76, 78, 62, 61], ⟨247, false, (139799/200000)⟩⟩]
def state34 : List Endpoint := [⟨247, false, (139799/200000)⟩, ⟨37, true, (391467/1000000)⟩, ⟨136, true, (115971/1000000)⟩, ⟨36, true, (37203/250000)⟩, ⟨17, true, (173153/1000000)⟩, ⟨378, false, (112751/200000)⟩, ⟨269, true, (166027/1000000)⟩, ⟨126, true, (98357/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 75, 77, 79, 60, 52], ⟨347, false, (558749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [55, 72, 74, 42, 26, 24, 87], ⟨127, true, (44713/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 73, 75, 43, 85, 23, 44], ⟨137, true, (215583/1000000)⟩⟩, ⟨.polynomial 33, [21, 67], ⟨39, true, (72531/250000)⟩⟩, ⟨.polynomial 72, [7, 43, 41], ⟨34, true, (79619/200000)⟩⟩, ⟨.polynomial 35, [8, 98, 21], ⟨38, true, (92943/250000)⟩⟩, ⟨.polynomial 36, [101, 10, 81], ⟨15, true, (359153/1000000)⟩⟩, ⟨.polynomial 73, [96, 14, 22], ⟨124, true, (25999/50000)⟩⟩]
def state35 : List Endpoint := [⟨124, true, (25999/50000)⟩, ⟨15, true, (359153/1000000)⟩, ⟨38, true, (92943/250000)⟩, ⟨34, true, (79619/200000)⟩, ⟨39, true, (72531/250000)⟩, ⟨137, true, (215583/1000000)⟩, ⟨127, true, (44713/250000)⟩, ⟨347, false, (558749/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [97, 14, 22], ⟨249, true, (14651/31250)⟩⟩, ⟨.polynomial 39, [44, 7, 84], ⟨125, true, (392277/1000000)⟩⟩, ⟨.polynomial 40, [17, 50, 44], ⟨128, true, (227649/500000)⟩⟩, ⟨.polynomial 83, [48, 13, 26], ⟨134, true, (451187/1000000)⟩⟩, ⟨.polynomial 41, [49, 94, 24], ⟨347, true, (23607/62500)⟩⟩, ⟨.polynomial 42, [50, 94, 27], ⟨349, true, (81551/200000)⟩⟩, ⟨.polynomial 43, [16, 30, 48], ⟨138, true, (411343/1000000)⟩⟩, ⟨.polynomial 44, [97, 31, 46], ⟨378, true, (350747/1000000)⟩⟩]
def state36 : List Endpoint := [⟨378, true, (350747/1000000)⟩, ⟨138, true, (411343/1000000)⟩, ⟨349, true, (81551/200000)⟩, ⟨347, true, (23607/62500)⟩, ⟨134, true, (451187/1000000)⟩, ⟨128, true, (227649/500000)⟩, ⟨125, true, (392277/1000000)⟩, ⟨249, true, (14651/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [32, 97, 49], ⟨389, true, (35769/100000)⟩⟩, ⟨.polynomial 46, [115, 19, 35, 108, 30], ⟨123, true, (129197/1000000)⟩⟩, ⟨.polynomial 47, [116, 100, 19, 109, 31], ⟨237, true, (132663/1000000)⟩⟩, ⟨.polynomial 74, [117, 2, 15, 109, 86], ⟨239, true, (107089/1000000)⟩⟩, ⟨.polynomial 48, [21, 36, 14, 102, 25], ⟨36, true, (37893/250000)⟩⟩, ⟨.polynomial 4, [9, 99, 105, 101, 81], ⟨148, true, (72191/500000)⟩⟩, ⟨.polynomial 50, [40, 102, 15, 10, 81], ⟨14, true, (298147/1000000)⟩⟩, ⟨.polynomial 52, [41, 97, 117, 106, 88], ⟨139, true, (62389/500000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (62389/500000)⟩, ⟨14, true, (298147/1000000)⟩, ⟨148, true, (72191/500000)⟩, ⟨36, true, (37893/250000)⟩, ⟨239, true, (107089/1000000)⟩, ⟨237, true, (132663/1000000)⟩, ⟨123, true, (129197/1000000)⟩, ⟨389, true, (35769/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 84, [16, 96, 110, 101, 85], ⟨149, true, (100543/1000000)⟩⟩, ⟨.polynomial 79, [78, 96, 9, 98, 34], ⟨578, true, (48117/500000)⟩⟩, ⟨.polynomial 11, [20, 104, 64, 110, 84], ⟨48, true, (134553/1000000)⟩⟩, ⟨.polynomial 12, [111, 47, 10, 105, 85], ⟨489, true, (12601/100000)⟩⟩, ⟨.polynomial 75, [39, 120, 110, 20, 25, 117, 28], ⟨136, true, (23519/200000)⟩⟩, ⟨.polynomial 85, [111, 20, 39, 121, 65, 118, 29], ⟨369, true, (239/2500)⟩⟩, ⟨.polynomial 80, [8, 121, 15, 119, 114, 37, 82], ⟨268, true, (19411/200000)⟩⟩, ⟨.polynomial 56, [60, 113, 120, 32, 70, 12, 30], ⟨26, true, (82601/500000)⟩⟩]
def state38 : List Endpoint := [⟨26, true, (82601/500000)⟩, ⟨268, true, (19411/200000)⟩, ⟨369, true, (239/2500)⟩, ⟨136, true, (23519/200000)⟩, ⟨489, true, (12601/100000)⟩, ⟨48, true, (134553/1000000)⟩, ⟨578, true, (48117/500000)⟩, ⟨149, true, (100543/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨26, true, (82601/500000)⟩, ⟨268, true, (19411/200000)⟩, ⟨369, true, (239/2500)⟩, ⟨136, true, (23519/200000)⟩, ⟨489, true, (12601/100000)⟩, ⟨48, true, (134553/1000000)⟩, ⟨578, true, (48117/500000)⟩, ⟨149, true, (100543/1000000)⟩, ⟨139, true, (62389/500000)⟩, ⟨14, true, (298147/1000000)⟩, ⟨148, true, (72191/500000)⟩, ⟨36, true, (37893/250000)⟩, ⟨239, true, (107089/1000000)⟩, ⟨123, true, (129197/1000000)⟩, ⟨389, true, (35769/100000)⟩, ⟨378, true, (350747/1000000)⟩, ⟨349, true, (81551/200000)⟩, ⟨347, true, (23607/62500)⟩, ⟨128, true, (227649/500000)⟩, ⟨125, true, (392277/1000000)⟩, ⟨249, true, (14651/31250)⟩, ⟨124, true, (25999/50000)⟩, ⟨15, true, (359153/1000000)⟩, ⟨38, true, (92943/250000)⟩, ⟨34, true, (79619/200000)⟩, ⟨39, true, (72531/250000)⟩, ⟨137, true, (215583/1000000)⟩, ⟨127, true, (44713/250000)⟩, ⟨347, false, (558749/1000000)⟩, ⟨37, true, (391467/1000000)⟩, ⟨17, true, (173153/1000000)⟩, ⟨378, false, (112751/200000)⟩, ⟨126, true, (98357/500000)⟩, ⟨478, true, (52483/500000)⟩, ⟨467, true, (89881/500000)⟩, ⟨146, true, (115133/500000)⟩, ⟨368, true, (3249/25000)⟩, ⟨13, true, (355839/1000000)⟩, ⟨358, true, (170413/1000000)⟩, ⟨359, true, (3789/10000)⟩, ⟨258, true, (33241/100000)⟩, ⟨59, true, (83679/250000)⟩, ⟨24, true, (98797/250000)⟩, ⟨568, true, (73119/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 39, 40, 44, 47, 48, 50, 51, 54, 56, 58, 61, 64, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [68, 29, 84, 17, 5, 73, 31], ⟨46, true, (37271/250000)⟩⟩, ⟨.polynomial 58, [88, 11, 39, 10, 24, 73, 45], ⟨58, true, (160199/500000)⟩⟩, ⟨.polynomial 76, [91, 70, 83, 1, 25, 82, 63], ⟨346, true, (107529/1000000)⟩⟩, ⟨.polynomial 15, [90, 72, 25, 20, 40, 74, 54], ⟨47, true, (31091/125000)⟩⟩, ⟨.polynomial 59, [28, 70, 20, 26, 29, 76, 55], ⟨49, true, (37709/125000)⟩⟩, ⟨.polynomial 17, [20, 71, 68, 79, 19, 72, 52], ⟨379, true, (27793/200000)⟩⟩, ⟨.polynomial 18, [48, 73, 27, 92, 94, 77, 64], ⟨257, true, (31129/250000)⟩⟩, ⟨.polynomial 62, [81, 91, 29, 43, 44, 50, 67], ⟨168, true, (84411/500000)⟩⟩]
def state39 : List Endpoint := [⟨168, true, (84411/500000)⟩, ⟨257, true, (31129/250000)⟩, ⟨379, true, (27793/200000)⟩, ⟨49, true, (37709/125000)⟩, ⟨47, true, (31091/125000)⟩, ⟨346, true, (107529/1000000)⟩, ⟨58, true, (160199/500000)⟩, ⟨46, true, (37271/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [47, 92, 49, 44, 33, 51, 68], ⟨689, true, (138237/1000000)⟩⟩, ⟨.polynomial 20, [85, 1, 81, 45, 83, 77, 53], ⟨568, true, (147529/1000000)⟩⟩, ⟨.polynomial 77, [79, 46, 36, 78, 27, 2, 54], ⟨678, true, (133011/1000000)⟩⟩, ⟨.polynomial 21, [85, 74, 77, 26, 19, 17, 60], ⟨178, true, (24937/200000)⟩⟩, ⟨.polynomial 22, [99, 76, 34, 6, 49, 77, 63], ⟨79, true, (150899/1000000)⟩⟩, ⟨.polynomial 64, [32, 76, 31, 78, 53, 77, 60], ⟨279, true, (132441/1000000)⟩⟩, ⟨.polynomial 66, [14, 13, 94], ⟨24, true, (203643/500000)⟩⟩, ⟨.polynomial 67, [26, 14, 12], ⟨34, true, (81637/200000)⟩⟩]
def state40 : List Endpoint := [⟨34, true, (81637/200000)⟩, ⟨24, true, (203643/500000)⟩, ⟨279, true, (132441/1000000)⟩, ⟨79, true, (150899/1000000)⟩, ⟨178, true, (24937/200000)⟩, ⟨678, true, (133011/1000000)⟩, ⟨568, true, (147529/1000000)⟩, ⟨689, true, (138237/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [27, 100, 52], ⟨38, true, (93633/250000)⟩⟩, ⟨.polynomial 23, [103, 4, 82], ⟨59, true, (336899/1000000)⟩⟩, ⟨.polynomial 69, [11, 45, 85], ⟨125, true, (24773/62500)⟩⟩, ⟨.polynomial 25, [97, 20, 9], ⟨258, true, (21099/62500)⟩⟩, ⟨.polynomial 26, [52, 21, 12], ⟨128, true, (462591/1000000)⟩⟩, ⟨.polynomial 81, [18, 24, 56], ⟨134, true, (45539/100000)⟩⟩, ⟨.polynomial 78, [19, 95, 56], ⟨347, true, (380291/1000000)⟩⟩, ⟨.polynomial 27, [72, 17, 88], ⟨357, false, (8141/15625)⟩⟩]
def state41 : List Endpoint := [⟨357, false, (8141/15625)⟩, ⟨347, true, (380291/1000000)⟩, ⟨134, true, (45539/100000)⟩, ⟨128, true, (462591/1000000)⟩, ⟨258, true, (21099/62500)⟩, ⟨125, true, (24773/62500)⟩, ⟨59, true, (336899/1000000)⟩, ⟨38, true, (93633/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 27, [69, 18, 89], ⟨359, true, (190619/500000)⟩⟩, ⟨.polynomial 28, [28, 61, 17], ⟨138, true, (416377/1000000)⟩⟩, ⟨.polynomial 70, [99, 62, 15], ⟨378, true, (355971/1000000)⟩⟩, ⟨.polynomial 82, [33, 92, 90], ⟨589, true, (141117/500000)⟩⟩, ⟨.polynomial 30, [1, 4], ⟨358, true, (174671/1000000)⟩⟩, ⟨.polynomial 31, [51], ⟨13, true, (359153/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨145, false, (54461/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [93, 111, 30, 31, 14, 112, 106], ⟨368, true, (26189/200000)⟩⟩]
def state42 : List Endpoint := [⟨368, true, (26189/200000)⟩, ⟨145, false, (54461/100000)⟩, ⟨13, true, (359153/1000000)⟩, ⟨358, true, (174671/1000000)⟩, ⟨589, true, (141117/500000)⟩, ⟨378, true, (355971/1000000)⟩, ⟨138, true, (416377/1000000)⟩, ⟨359, true, (190619/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [93, 33, 116, 32, 41, 53, 42], ⟨146, true, (47657/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [94, 34, 117, 33, 28, 53, 37], ⟨469, true, (109087/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [93, 2, 118, 45, 93], ⟨36, false, (169319/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [94, 3, 119, 46, 31, 12, 68], ⟨467, true, (183941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [95, 4, 120, 47, 18, 11, 8], ⟨569, true, (311323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [96, 5, 121, 48, 67, 63, 25], ⟨167, true, (9437/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [97, 6, 122, 49, 25, 32, 101], ⟨679, true, (57037/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [96, 106, 69, 125, 64, 88, 47], ⟨379, false, (96463/200000)⟩⟩]
def state43 : List Endpoint := [⟨379, false, (96463/200000)⟩, ⟨679, true, (57037/500000)⟩, ⟨167, true, (9437/62500)⟩, ⟨569, true, (311323/1000000)⟩, ⟨467, true, (183941/1000000)⟩, ⟨36, false, (169319/500000)⟩, ⟨469, true, (109087/500000)⟩, ⟨146, true, (47657/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨379, false, (96463/200000)⟩, ⟨679, true, (57037/500000)⟩, ⟨167, true, (9437/62500)⟩, ⟨569, true, (311323/1000000)⟩, ⟨467, true, (183941/1000000)⟩, ⟨36, false, (169319/500000)⟩, ⟨469, true, (109087/500000)⟩, ⟨146, true, (47657/200000)⟩, ⟨368, true, (26189/200000)⟩, ⟨145, false, (54461/100000)⟩, ⟨13, true, (359153/1000000)⟩, ⟨358, true, (174671/1000000)⟩, ⟨589, true, (141117/500000)⟩, ⟨138, true, (416377/1000000)⟩, ⟨359, true, (190619/500000)⟩, ⟨128, true, (462591/1000000)⟩, ⟨258, true, (21099/62500)⟩, ⟨125, true, (24773/62500)⟩, ⟨59, true, (336899/1000000)⟩, ⟨38, true, (93633/250000)⟩, ⟨34, true, (81637/200000)⟩, ⟨24, true, (203643/500000)⟩, ⟨279, true, (132441/1000000)⟩, ⟨178, true, (24937/200000)⟩, ⟨678, true, (133011/1000000)⟩, ⟨568, true, (147529/1000000)⟩, ⟨689, true, (138237/1000000)⟩, ⟨168, true, (84411/500000)⟩, ⟨257, true, (31129/250000)⟩, ⟨379, true, (27793/200000)⟩, ⟨346, true, (107529/1000000)⟩, ⟨58, true, (160199/500000)⟩, ⟨46, true, (37271/250000)⟩, ⟨268, true, (19411/200000)⟩, ⟨369, true, (239/2500)⟩, ⟨48, true, (134553/1000000)⟩, ⟨578, true, (48117/500000)⟩, ⟨149, true, (100543/1000000)⟩, ⟨139, true, (62389/500000)⟩, ⟨148, true, (72191/500000)⟩, ⟨239, true, (107089/1000000)⟩, ⟨123, true, (129197/1000000)⟩, ⟨249, true, (14651/31250)⟩, ⟨124, true, (25999/50000)⟩, ⟨15, true, (359153/1000000)⟩, ⟨137, true, (215583/1000000)⟩, ⟨127, true, (44713/250000)⟩, ⟨347, false, (558749/1000000)⟩, ⟨37, true, (391467/1000000)⟩, ⟨17, true, (173153/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 37, 38, 39, 41, 42, 45, 46, 47, 48, 50, 52, 53, 60, 61, 62, 66, 67, 68, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 73, 49, 92, 35, 76, 39], ⟨478, true, (21219/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 5, 80, 31, 42, 44, 47], ⟨126, true, (50949/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [49, 6, 81, 32, 42, 44, 24], ⟨269, true, (172177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [50, 7, 82, 33, 41, 40, 73], ⟨169, true, (26179/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [61, 77, 49, 55, 60, 58], ⟨378, false, (281379/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 76, 34, 56, 15, 49, 96], ⟨17, true, (17499/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 30, 14, 85, 54, 25], ⟨36, true, (76491/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,1, true⟩, [2, 31, 15, 86, 52, 20], ⟨136, true, (29743/250000)⟩⟩]
def state44 : List Endpoint := [⟨136, true, (29743/250000)⟩, ⟨36, true, (76491/500000)⟩, ⟨17, true, (17499/100000)⟩, ⟨378, false, (281379/500000)⟩, ⟨169, true, (26179/250000)⟩, ⟨269, true, (172177/1000000)⟩, ⟨126, true, (50949/250000)⟩, ⟨478, true, (21219/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 81, 83, 85, 28, 101, 18], ⟨37, true, (99161/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [18, 82, 84, 86, 70, 69], ⟨247, false, (347487/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 83, 85, 87, 68, 60], ⟨347, false, (277537/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [63, 80, 82, 47, 28, 26, 94], ⟨127, true, (18257/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 81, 83, 48, 92, 25, 50], ⟨137, true, (217481/1000000)⟩⟩, ⟨.polynomial 33, [23, 75], ⟨39, true, (146413/500000)⟩⟩, ⟨.polynomial 72, [7, 46, 44], ⟨34, true, (81919/200000)⟩⟩, ⟨.polynomial 35, [8, 105, 23], ⟨38, true, (376927/1000000)⟩⟩]
def state45 : List Endpoint := [⟨38, true, (376927/1000000)⟩, ⟨34, true, (81919/200000)⟩, ⟨39, true, (146413/500000)⟩, ⟨137, true, (217481/1000000)⟩, ⟨127, true, (18257/100000)⟩, ⟨347, false, (277537/500000)⟩, ⟨247, false, (347487/500000)⟩, ⟨37, true, (99161/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 36, [108, 10, 89], ⟨15, true, (36099/100000)⟩⟩, ⟨.polynomial 73, [103, 15, 24], ⟨124, true, (535081/1000000)⟩⟩, ⟨.polynomial 38, [104, 15, 24], ⟨249, true, (483351/1000000)⟩⟩, ⟨.polynomial 39, [47, 7, 92], ⟨125, true, (200043/500000)⟩⟩, ⟨.polynomial 40, [18, 53, 47], ⟨128, true, (469673/1000000)⟩⟩, ⟨.polynomial 83, [51, 13, 28], ⟨134, true, (232393/500000)⟩⟩, ⟨.polynomial 41, [52, 101, 26], ⟨347, true, (38447/100000)⟩⟩, ⟨.polynomial 42, [53, 57, 29], ⟨349, true, (421303/1000000)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (421303/1000000)⟩, ⟨347, true, (38447/100000)⟩, ⟨134, true, (232393/500000)⟩, ⟨128, true, (469673/1000000)⟩, ⟨125, true, (200043/500000)⟩, ⟨249, true, (483351/1000000)⟩, ⟨124, true, (535081/1000000)⟩, ⟨15, true, (36099/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 43, [16, 32, 51], ⟨138, true, (418739/1000000)⟩⟩, ⟨.polynomial 44, [104, 33, 49], ⟨378, true, (89239/250000)⟩⟩, ⟨.polynomial 45, [34, 60, 52], ⟨389, true, (182391/500000)⟩⟩, ⟨.polynomial 46, [122, 19, 37, 115, 32], ⟨123, true, (131307/1000000)⟩⟩, ⟨.polynomial 47, [123, 107, 19, 116, 33], ⟨237, true, (13447/100000)⟩⟩, ⟨.polynomial 74, [124, 2, 15, 116, 94], ⟨239, true, (27177/250000)⟩⟩, ⟨.polynomial 48, [21, 38, 14, 109, 25], ⟨36, true, (77291/500000)⟩⟩, ⟨.polynomial 4, [9, 107, 112, 109, 89], ⟨148, true, (147071/1000000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (147071/1000000)⟩, ⟨36, true, (77291/500000)⟩, ⟨239, true, (27177/250000)⟩, ⟨237, true, (13447/100000)⟩, ⟨123, true, (131307/1000000)⟩, ⟨389, true, (182391/500000)⟩, ⟨378, true, (89239/250000)⟩, ⟨138, true, (418739/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨148, true, (147071/1000000)⟩, ⟨36, true, (77291/500000)⟩, ⟨239, true, (27177/250000)⟩, ⟨237, true, (13447/100000)⟩, ⟨123, true, (131307/1000000)⟩, ⟨389, true, (182391/500000)⟩, ⟨378, true, (89239/250000)⟩, ⟨138, true, (418739/1000000)⟩, ⟨349, true, (421303/1000000)⟩, ⟨347, true, (38447/100000)⟩, ⟨134, true, (232393/500000)⟩, ⟨128, true, (469673/1000000)⟩, ⟨125, true, (200043/500000)⟩, ⟨249, true, (483351/1000000)⟩, ⟨124, true, (535081/1000000)⟩, ⟨15, true, (36099/100000)⟩, ⟨38, true, (376927/1000000)⟩, ⟨34, true, (81919/200000)⟩, ⟨39, true, (146413/500000)⟩, ⟨137, true, (217481/1000000)⟩, ⟨127, true, (18257/100000)⟩, ⟨347, false, (277537/500000)⟩, ⟨247, false, (347487/500000)⟩, ⟨37, true, (99161/250000)⟩, ⟨17, true, (17499/100000)⟩, ⟨378, false, (281379/500000)⟩, ⟨169, true, (26179/250000)⟩, ⟨126, true, (50949/250000)⟩, ⟨478, true, (21219/200000)⟩, ⟨379, false, (96463/200000)⟩, ⟨679, true, (57037/500000)⟩, ⟨167, true, (9437/62500)⟩, ⟨569, true, (311323/1000000)⟩, ⟨467, true, (183941/1000000)⟩, ⟨469, true, (109087/500000)⟩, ⟨146, true, (47657/200000)⟩, ⟨368, true, (26189/200000)⟩, ⟨13, true, (359153/1000000)⟩, ⟨358, true, (174671/1000000)⟩, ⟨589, true, (141117/500000)⟩, ⟨359, true, (190619/500000)⟩, ⟨258, true, (21099/62500)⟩, ⟨59, true, (336899/1000000)⟩, ⟨24, true, (203643/500000)⟩, ⟨178, true, (24937/200000)⟩, ⟨568, true, (147529/1000000)⟩, ⟨379, true, (27793/200000)⟩, ⟨58, true, (160199/500000)⟩, ⟨46, true, (37271/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 44, 46, 48, 50, 53, 55, 57, 61, 63, 64, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [37, 77, 15, 10, 56], ⟨14, true, (76437/250000)⟩⟩, ⟨.polynomial 52, [38, 72, 91, 80, 63], ⟨139, true, (25049/200000)⟩⟩, ⟨.polynomial 84, [16, 71, 84, 76, 60], ⟨149, true, (5151/50000)⟩⟩, ⟨.polynomial 86, [14, 72, 85, 47, 61], ⟨189, true, (97489/1000000)⟩⟩, ⟨.polynomial 79, [54, 72, 10, 74, 33], ⟨578, true, (97611/1000000)⟩⟩, ⟨.polynomial 11, [21, 80, 52, 85, 60], ⟨48, true, (34471/250000)⟩⟩, ⟨.polynomial 12, [86, 45, 11, 81, 61], ⟨489, true, (127937/1000000)⟩⟩, ⟨.polynomial 75, [38, 95, 85, 21, 26, 92, 29], ⟨136, true, (120911/1000000)⟩⟩]
def state48 : List Endpoint := [⟨136, true, (120911/1000000)⟩, ⟨489, true, (127937/1000000)⟩, ⟨48, true, (34471/250000)⟩, ⟨578, true, (97611/1000000)⟩, ⟨189, true, (97489/1000000)⟩, ⟨149, true, (5151/50000)⟩, ⟨139, true, (25049/200000)⟩, ⟨14, true, (76437/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 85, [86, 21, 38, 96, 54, 93, 30], ⟨369, true, (49271/500000)⟩⟩, ⟨.polynomial 80, [9, 96, 16, 94, 89, 36, 58], ⟨268, true, (99269/1000000)⟩⟩, ⟨.polynomial 56, [53, 88, 95, 33, 58, 13, 31], ⟨26, true, (170811/1000000)⟩⟩, ⟨.polynomial 57, [84, 34, 100, 20, 5, 89, 36], ⟨46, true, (151871/1000000)⟩⟩, ⟨.polynomial 58, [104, 12, 50, 11, 28, 89, 61], ⟨58, true, (327971/1000000)⟩⟩, ⟨.polynomial 76, [107, 86, 99, 1, 29, 98, 79], ⟨346, true, (2723/25000)⟩⟩, ⟨.polynomial 15, [106, 88, 29, 23, 51, 90, 70], ⟨47, true, (126327/500000)⟩⟩, ⟨.polynomial 59, [32, 86, 23, 30, 33, 92, 71], ⟨49, true, (155093/500000)⟩⟩]
def state49 : List Endpoint := [⟨49, true, (155093/500000)⟩, ⟨47, true, (126327/500000)⟩, ⟨346, true, (2723/25000)⟩, ⟨58, true, (327971/1000000)⟩, ⟨46, true, (151871/1000000)⟩, ⟨26, true, (170811/1000000)⟩, ⟨268, true, (99269/1000000)⟩, ⟨369, true, (49271/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 17, [22, 87, 84, 95, 21, 88, 68], ⟨379, true, (140457/1000000)⟩⟩, ⟨.polynomial 18, [60, 89, 31, 108, 110, 93, 80], ⟨257, true, (31969/250000)⟩⟩, ⟨.polynomial 87, [35, 90, 28, 109, 55, 94, 81], ⟨357, true, (152351/1000000)⟩⟩, ⟨.polynomial 62, [98, 108, 34, 55, 56, 64, 84], ⟨168, true, (85291/500000)⟩⟩, ⟨.polynomial 63, [60, 109, 62, 56, 38, 65, 85], ⟨689, true, (14007/100000)⟩⟩, ⟨.polynomial 20, [102, 1, 98, 57, 100, 94, 70], ⟨568, true, (37053/250000)⟩⟩, ⟨.polynomial 77, [96, 58, 41, 95, 31, 2, 71], ⟨678, true, (4247/31250)⟩⟩, ⟨.polynomial 88, [115, 49, 38, 14, 60, 55, 79], ⟨69, true, (231433/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (231433/1000000)⟩, ⟨678, true, (4247/31250)⟩, ⟨568, true, (37053/250000)⟩, ⟨689, true, (14007/100000)⟩, ⟨168, true, (85291/500000)⟩, ⟨357, true, (152351/1000000)⟩, ⟨257, true, (31969/250000)⟩, ⟨379, true, (140457/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 21, [103, 92, 95, 30, 22, 19, 78], ⟨178, true, (125741/1000000)⟩⟩, ⟨.polynomial 22, [117, 94, 40, 8, 62, 95, 81], ⟨79, true, (38039/250000)⟩⟩, ⟨.polynomial 64, [38, 94, 37, 96, 67, 95, 78], ⟨279, true, (135511/1000000)⟩⟩, ⟨.polynomial 65, [119, 23, 42, 32, 64, 66, 83], ⟨89, true, (324799/1000000)⟩⟩, ⟨.polynomial 66, [17, 16, 113], ⟨24, true, (207841/500000)⟩⟩, ⟨.polynomial 89, [18, 95, 118], ⟨268, false, (2671/10000)⟩⟩, ⟨.polynomial 67, [31, 18, 16], ⟨34, true, (415373/1000000)⟩⟩, ⟨.polynomial 68, [32, 120, 67], ⟨38, true, (378527/1000000)⟩⟩]
def state51 : List Endpoint := [⟨38, true, (378527/1000000)⟩, ⟨34, true, (415373/1000000)⟩, ⟨268, false, (2671/10000)⟩, ⟨24, true, (207841/500000)⟩, ⟨89, true, (324799/1000000)⟩, ⟨279, true, (135511/1000000)⟩, ⟨79, true, (38039/250000)⟩, ⟨178, true, (125741/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨38, true, (378527/1000000)⟩, ⟨34, true, (415373/1000000)⟩, ⟨268, false, (2671/10000)⟩, ⟨24, true, (207841/500000)⟩, ⟨89, true, (324799/1000000)⟩, ⟨279, true, (135511/1000000)⟩, ⟨79, true, (38039/250000)⟩, ⟨178, true, (125741/1000000)⟩, ⟨69, true, (231433/1000000)⟩, ⟨678, true, (4247/31250)⟩, ⟨568, true, (37053/250000)⟩, ⟨689, true, (14007/100000)⟩, ⟨168, true, (85291/500000)⟩, ⟨357, true, (152351/1000000)⟩, ⟨257, true, (31969/250000)⟩, ⟨379, true, (140457/1000000)⟩, ⟨49, true, (155093/500000)⟩, ⟨47, true, (126327/500000)⟩, ⟨346, true, (2723/25000)⟩, ⟨58, true, (327971/1000000)⟩, ⟨46, true, (151871/1000000)⟩, ⟨26, true, (170811/1000000)⟩, ⟨268, true, (99269/1000000)⟩, ⟨369, true, (49271/500000)⟩, ⟨136, true, (120911/1000000)⟩, ⟨489, true, (127937/1000000)⟩, ⟨48, true, (34471/250000)⟩, ⟨578, true, (97611/1000000)⟩, ⟨149, true, (5151/50000)⟩, ⟨139, true, (25049/200000)⟩, ⟨14, true, (76437/250000)⟩, ⟨148, true, (147071/1000000)⟩, ⟨36, true, (77291/500000)⟩, ⟨239, true, (27177/250000)⟩, ⟨123, true, (131307/1000000)⟩, ⟨249, true, (483351/1000000)⟩, ⟨124, true, (535081/1000000)⟩, ⟨15, true, (36099/100000)⟩, ⟨39, true, (146413/500000)⟩, ⟨137, true, (217481/1000000)⟩, ⟨127, true, (18257/100000)⟩, ⟨347, false, (277537/500000)⟩, ⟨37, true, (99161/250000)⟩, ⟨17, true, (17499/100000)⟩, ⟨126, true, (50949/250000)⟩, ⟨478, true, (21219/200000)⟩, ⟨467, true, (183941/1000000)⟩, ⟨469, true, (109087/500000)⟩, ⟨146, true, (47657/200000)⟩, ⟨368, true, (26189/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 45, 46, 47, 50, 51, 52, 53, 55, 56, 59, 60, 65, 66, 67, 68, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 23, [90, 6, 70], ⟨59, true, (84539/250000)⟩⟩, ⟨.polynomial 69, [15, 41, 73], ⟨125, true, (201723/500000)⟩⟩, ⟨.polynomial 25, [84, 24, 12], ⟨258, true, (340481/1000000)⟩⟩, ⟨.polynomial 26, [47, 25, 15], ⟨128, true, (473647/1000000)⟩⟩, ⟨.polynomial 81, [22, 28, 52], ⟨134, true, (117029/250000)⟩⟩, ⟨.polynomial 78, [23, 83, 51], ⟨347, true, (385861/1000000)⟩⟩, ⟨.polynomial 90, [24, 29, 53], ⟨349, true, (106409/250000)⟩⟩, ⟨.polynomial 27, [61, 22, 77], ⟨357, false, (129883/250000)⟩⟩]
def state52 : List Endpoint := [⟨357, false, (129883/250000)⟩, ⟨349, true, (106409/250000)⟩, ⟨347, true, (385861/1000000)⟩, ⟨134, true, (117029/250000)⟩, ⟨128, true, (473647/1000000)⟩, ⟨258, true, (340481/1000000)⟩, ⟨125, true, (201723/500000)⟩, ⟨59, true, (84539/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [21, 23, 78], ⟨359, true, (24113/62500)⟩⟩, ⟨.polynomial 28, [33, 58, 21], ⟨138, true, (211219/500000)⟩⟩, ⟨.polynomial 70, [88, 59, 19], ⟨378, true, (359849/1000000)⟩⟩, ⟨.polynomial 82, [38, 81, 79], ⟨589, true, (283611/1000000)⟩⟩, ⟨.polynomial 30, [1, 4], ⟨358, true, (177099/1000000)⟩⟩, ⟨.polynomial 31, [50], ⟨13, true, (36099/100000)⟩⟩, ⟨.polynomial 32, [9], ⟨145, false, (132971/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 99, 35, 36, 15, 100, 95], ⟨368, true, (32871/250000)⟩⟩]
def state53 : List Endpoint := [⟨368, true, (32871/250000)⟩, ⟨145, false, (132971/250000)⟩, ⟨13, true, (36099/100000)⟩, ⟨358, true, (177099/1000000)⟩, ⟨589, true, (283611/1000000)⟩, ⟨378, true, (359849/1000000)⟩, ⟨138, true, (211219/500000)⟩, ⟨359, true, (24113/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 38, 104, 37, 46, 52, 47], ⟨146, true, (61177/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [83, 39, 105, 38, 33, 52, 42], ⟨469, true, (224271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [82, 2, 106, 50, 82], ⟨36, false, (338099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [83, 3, 107, 51, 36, 13, 64], ⟨467, true, (37319/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [84, 4, 108, 52, 19, 11, 8], ⟨569, true, (313253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 5, 109, 53, 64, 60, 28], ⟨167, true, (4763/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [86, 6, 110, 54, 28, 37, 90], ⟨679, true, (11467/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [85, 95, 66, 113, 61, 77, 52], ⟨379, false, (481869/1000000)⟩⟩]
def state54 : List Endpoint := [⟨379, false, (481869/1000000)⟩, ⟨679, true, (11467/100000)⟩, ⟨167, true, (4763/31250)⟩, ⟨569, true, (313253/1000000)⟩, ⟨467, true, (37319/200000)⟩, ⟨36, false, (338099/1000000)⟩, ⟨469, true, (224271/1000000)⟩, ⟨146, true, (61177/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [86, 96, 67, 114, 50, 99, 55], ⟨478, true, (106943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [66, 5, 103, 43, 59, 61, 65], ⟨126, true, (26127/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [67, 6, 104, 44, 59, 61, 31], ⟨269, true, (176737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [68, 7, 105, 45, 22, 66], ⟨136, true, (60553/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [69, 8, 106, 46, 21, 43], ⟨369, true, (49437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [70, 9, 107, 47, 58, 57, 98], ⟨169, true, (52759/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [86, 102, 69, 43, 85, 83], ⟨378, false, (281141/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [85, 101, 46, 44, 17, 68, 120], ⟨17, true, (176087/1000000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (176087/1000000)⟩, ⟨378, false, (281141/500000)⟩, ⟨169, true, (52759/500000)⟩, ⟨369, true, (49437/500000)⟩, ⟨136, true, (60553/500000)⟩, ⟨269, true, (176737/1000000)⟩, ⟨126, true, (26127/125000)⟩, ⟨478, true, (106943/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨17, true, (176087/1000000)⟩, ⟨378, false, (281141/500000)⟩, ⟨169, true, (52759/500000)⟩, ⟨369, true, (49437/500000)⟩, ⟨136, true, (60553/500000)⟩, ⟨269, true, (176737/1000000)⟩, ⟨126, true, (26127/125000)⟩, ⟨478, true, (106943/1000000)⟩, ⟨379, false, (481869/1000000)⟩, ⟨679, true, (11467/100000)⟩, ⟨167, true, (4763/31250)⟩, ⟨569, true, (313253/1000000)⟩, ⟨467, true, (37319/200000)⟩, ⟨36, false, (338099/1000000)⟩, ⟨469, true, (224271/1000000)⟩, ⟨146, true, (61177/250000)⟩, ⟨368, true, (32871/250000)⟩, ⟨145, false, (132971/250000)⟩, ⟨13, true, (36099/100000)⟩, ⟨358, true, (177099/1000000)⟩, ⟨589, true, (283611/1000000)⟩, ⟨138, true, (211219/500000)⟩, ⟨128, true, (473647/1000000)⟩, ⟨258, true, (340481/1000000)⟩, ⟨125, true, (201723/500000)⟩, ⟨38, true, (378527/1000000)⟩, ⟨34, true, (415373/1000000)⟩, ⟨268, false, (2671/10000)⟩, ⟨24, true, (207841/500000)⟩, ⟨89, true, (324799/1000000)⟩, ⟨178, true, (125741/1000000)⟩, ⟨69, true, (231433/1000000)⟩, ⟨678, true, (4247/31250)⟩, ⟨568, true, (37053/250000)⟩, ⟨689, true, (14007/100000)⟩, ⟨168, true, (85291/500000)⟩, ⟨357, true, (152351/1000000)⟩, ⟨257, true, (31969/250000)⟩, ⟨379, true, (140457/1000000)⟩, ⟨346, true, (2723/25000)⟩, ⟨58, true, (327971/1000000)⟩, ⟨46, true, (151871/1000000)⟩, ⟨268, true, (99269/1000000)⟩, ⟨578, true, (97611/1000000)⟩, ⟨139, true, (25049/200000)⟩, ⟨37, true, (99161/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 28, 29, 30, 32, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 54, 59, 61, 74, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 32, 16, 74, 45, 25], ⟨36, true, (77679/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 69, 71, 73, 27, 88, 19], ⟨37, true, (49999/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [19, 70, 72, 74, 58, 57], ⟨247, false, (690631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 71, 73, 75, 56, 49], ⟨347, false, (8611/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [51, 68, 70, 47, 28, 26, 81], ⟨127, true, (23123/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [52, 69, 71, 48, 80, 26, 49], ⟨137, true, (21863/100000)⟩⟩, ⟨.polynomial 33, [24, 63], ⟨39, true, (73581/250000)⟩⟩, ⟨.polynomial 72, [6, 48, 46], ⟨34, true, (416149/1000000)⟩⟩]
def state56 : List Endpoint := [⟨34, true, (416149/1000000)⟩, ⟨39, true, (73581/250000)⟩, ⟨137, true, (21863/100000)⟩, ⟨127, true, (23123/125000)⟩, ⟨347, false, (8611/15625)⟩, ⟨247, false, (690631/1000000)⟩, ⟨37, true, (49999/125000)⟩, ⟨36, true, (77679/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [7, 92, 24], ⟨38, true, (189921/500000)⟩⟩, ⟨.polynomial 36, [95, 9, 77], ⟨15, true, (362087/1000000)⟩⟩, ⟨.polynomial 73, [90, 16, 25], ⟨124, true, (136681/250000)⟩⟩, ⟨.polynomial 38, [91, 16, 25], ⟨249, true, (61751/125000)⟩⟩, ⟨.polynomial 39, [49, 7, 80], ⟨125, true, (20293/50000)⟩⟩, ⟨.polynomial 40, [19, 55, 48], ⟨128, true, (478867/1000000)⟩⟩, ⟨.polynomial 83, [53, 18, 29], ⟨134, true, (237367/500000)⟩⟩, ⟨.polynomial 41, [54, 89, 27], ⟨347, true, (77703/200000)⟩⟩]
def state57 : List Endpoint := [⟨347, true, (77703/200000)⟩, ⟨134, true, (237367/500000)⟩, ⟨128, true, (478867/1000000)⟩, ⟨125, true, (20293/50000)⟩, ⟨249, true, (61751/125000)⟩, ⟨124, true, (136681/250000)⟩, ⟨15, true, (362087/1000000)⟩, ⟨38, true, (189921/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 42, [55, 19, 30], ⟨349, true, (86413/200000)⟩⟩, ⟨.polynomial 43, [21, 33, 52], ⟨138, true, (105793/250000)⟩⟩, ⟨.polynomial 44, [92, 34, 50], ⟨378, true, (90097/250000)⟩⟩, ⟨.polynomial 45, [35, 22, 53], ⟨389, true, (92607/250000)⟩⟩, ⟨.polynomial 46, [109, 24, 38, 102, 33], ⟨123, true, (2072/15625)⟩⟩, ⟨.polynomial 47, [110, 95, 19, 103, 34], ⟨237, true, (67803/500000)⟩⟩, ⟨.polynomial 74, [111, 2, 15, 103, 82], ⟨239, true, (109889/1000000)⟩⟩, ⟨.polynomial 48, [21, 39, 14, 97, 24], ⟨36, true, (156359/1000000)⟩⟩]
def state58 : List Endpoint := [⟨36, true, (156359/1000000)⟩, ⟨239, true, (109889/1000000)⟩, ⟨237, true, (67803/500000)⟩, ⟨123, true, (2072/15625)⟩, ⟨389, true, (92607/250000)⟩, ⟨378, true, (90097/250000)⟩, ⟨138, true, (105793/250000)⟩, ⟨349, true, (86413/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 4, [9, 95, 100, 97, 77], ⟨148, true, (74519/500000)⟩⟩, ⟨.polynomial 50, [43, 98, 15, 10, 77], ⟨14, true, (19439/62500)⟩⟩, ⟨.polynomial 52, [44, 93, 111, 101, 84], ⟨139, true, (1961/15625)⟩⟩, ⟨.polynomial 84, [16, 92, 104, 97, 81], ⟨149, true, (10493/100000)⟩⟩, ⟨.polynomial 86, [14, 93, 105, 58, 82], ⟨189, true, (9917/100000)⟩⟩, ⟨.polynomial 79, [65, 93, 10, 95, 37], ⟨578, true, (98957/1000000)⟩⟩, ⟨.polynomial 11, [21, 101, 70, 106, 81], ⟨48, true, (69979/500000)⟩⟩, ⟨.polynomial 12, [107, 51, 11, 102, 82], ⟨489, true, (5173/40000)⟩⟩]
def state59 : List Endpoint := [⟨489, true, (5173/40000)⟩, ⟨48, true, (69979/500000)⟩, ⟨578, true, (98957/1000000)⟩, ⟨189, true, (9917/100000)⟩, ⟨149, true, (10493/100000)⟩, ⟨139, true, (1961/15625)⟩, ⟨14, true, (19439/62500)⟩, ⟨148, true, (74519/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 91, [116, 20, 61, 112, 63, 111, 95], ⟨689, true, (70777/500000)⟩⟩, ⟨.polynomial 75, [43, 116, 107, 22, 27, 113, 30], ⟨136, true, (61793/500000)⟩⟩, ⟨.polynomial 85, [108, 22, 43, 117, 72, 114, 31], ⟨369, true, (50439/500000)⟩⟩, ⟨.polynomial 92, [106, 117, 54, 115, 111, 113, 62], ⟨345, true, (5057/40000)⟩⟩, ⟨.polynomial 80, [11, 118, 18, 116, 112, 42, 82], ⟨268, true, (3149/31250)⟩⟩, ⟨.polynomial 56, [65, 111, 117, 35, 78, 15, 33], ⟨26, true, (21877/125000)⟩⟩, ⟨.polynomial 57, [107, 36, 122, 22, 7, 112, 39], ⟨46, true, (30713/200000)⟩⟩, ⟨.polynomial 58, [126, 14, 58, 13, 30, 112, 85], ⟨58, true, (332869/1000000)⟩⟩]
def state60 : List Endpoint := [⟨58, true, (332869/1000000)⟩, ⟨46, true, (30713/200000)⟩, ⟨26, true, (21877/125000)⟩, ⟨268, true, (3149/31250)⟩, ⟨345, true, (5057/40000)⟩, ⟨369, true, (50439/500000)⟩, ⟨136, true, (61793/500000)⟩, ⟨689, true, (70777/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨58, true, (332869/1000000)⟩, ⟨46, true, (30713/200000)⟩, ⟨26, true, (21877/125000)⟩, ⟨268, true, (3149/31250)⟩, ⟨345, true, (5057/40000)⟩, ⟨369, true, (50439/500000)⟩, ⟨136, true, (61793/500000)⟩, ⟨689, true, (70777/500000)⟩, ⟨489, true, (5173/40000)⟩, ⟨48, true, (69979/500000)⟩, ⟨578, true, (98957/1000000)⟩, ⟨189, true, (9917/100000)⟩, ⟨149, true, (10493/100000)⟩, ⟨139, true, (1961/15625)⟩, ⟨14, true, (19439/62500)⟩, ⟨148, true, (74519/500000)⟩, ⟨36, true, (156359/1000000)⟩, ⟨239, true, (109889/1000000)⟩, ⟨123, true, (2072/15625)⟩, ⟨389, true, (92607/250000)⟩, ⟨378, true, (90097/250000)⟩, ⟨349, true, (86413/200000)⟩, ⟨347, true, (77703/200000)⟩, ⟨134, true, (237367/500000)⟩, ⟨128, true, (478867/1000000)⟩, ⟨125, true, (20293/50000)⟩, ⟨249, true, (61751/125000)⟩, ⟨124, true, (136681/250000)⟩, ⟨15, true, (362087/1000000)⟩, ⟨38, true, (189921/500000)⟩, ⟨34, true, (416149/1000000)⟩, ⟨39, true, (73581/250000)⟩, ⟨137, true, (21863/100000)⟩, ⟨127, true, (23123/125000)⟩, ⟨347, false, (8611/15625)⟩, ⟨37, true, (49999/125000)⟩, ⟨17, true, (176087/1000000)⟩, ⟨169, true, (52759/500000)⟩, ⟨126, true, (26127/125000)⟩, ⟨478, true, (106943/1000000)⟩, ⟨569, true, (313253/1000000)⟩, ⟨467, true, (37319/200000)⟩, ⟨469, true, (224271/1000000)⟩, ⟨146, true, (61177/250000)⟩, ⟨368, true, (32871/250000)⟩, ⟨13, true, (36099/100000)⟩, ⟨589, true, (283611/1000000)⟩, ⟨258, true, (340481/1000000)⟩, ⟨24, true, (207841/500000)⟩, ⟨568, true, (37053/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 42, 46, 47, 51, 52, 54, 55, 56, 58, 60, 63, 68, 73, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 93, [35, 15, 20, 14, 29, 72, 50], ⟨78, true, (14357/50000)⟩⟩, ⟨.polynomial 76, [91, 72, 84, 2, 30, 83, 65], ⟨346, true, (3429/31250)⟩⟩, ⟨.polynomial 15, [90, 74, 30, 24, 47, 76, 58], ⟨47, true, (255001/1000000)⟩⟩, ⟨.polynomial 59, [33, 72, 24, 31, 34, 78, 59], ⟨49, true, (79083/250000)⟩⟩, ⟨.polynomial 17, [24, 73, 70, 81, 23, 74, 56], ⟨379, true, (35369/250000)⟩⟩, ⟨.polynomial 18, [53, 75, 32, 92, 94, 79, 66], ⟨257, true, (130351/1000000)⟩⟩, ⟨.polynomial 87, [36, 76, 29, 93, 51, 80, 67], ⟨357, true, (19327/125000)⟩⟩, ⟨.polynomial 62, [84, 92, 35, 51, 52, 56, 70], ⟨168, true, (171559/1000000)⟩⟩]
def state61 : List Endpoint := [⟨168, true, (171559/1000000)⟩, ⟨357, true, (19327/125000)⟩, ⟨257, true, (130351/1000000)⟩, ⟨379, true, (35369/250000)⟩, ⟨49, true, (79083/250000)⟩, ⟨47, true, (255001/1000000)⟩, ⟨346, true, (3429/31250)⟩, ⟨78, true, (14357/50000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 20, [12, 0, 83, 52, 85, 79, 58], ⟨568, true, (74641/500000)⟩⟩, ⟨.polynomial 77, [81, 53, 41, 80, 31, 1, 59], ⟨678, true, (27521/200000)⟩⟩, ⟨.polynomial 88, [98, 47, 38, 15, 55, 50, 66], ⟨69, true, (117227/500000)⟩⟩, ⟨.polynomial 21, [88, 77, 80, 31, 24, 21, 65], ⟨178, true, (63211/500000)⟩⟩, ⟨.polynomial 22, [100, 79, 40, 7, 57, 80, 68], ⟨79, true, (38237/250000)⟩⟩, ⟨.polynomial 64, [38, 79, 37, 81, 60, 80, 65], ⟨279, true, (137517/1000000)⟩⟩, ⟨.polynomial 65, [102, 25, 42, 33, 59, 60, 70], ⟨89, true, (329763/1000000)⟩⟩, ⟨.polynomial 66, [17, 16, 97], ⟨24, true, (421581/1000000)⟩⟩]
def state62 : List Endpoint := [⟨24, true, (421581/1000000)⟩, ⟨89, true, (329763/1000000)⟩, ⟨279, true, (137517/1000000)⟩, ⟨79, true, (38237/250000)⟩, ⟨178, true, (63211/500000)⟩, ⟨69, true, (117227/500000)⟩, ⟨678, true, (27521/200000)⟩, ⟨568, true, (74641/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 89, [18, 101, 19], ⟨28, true, (23049/62500)⟩⟩, ⟨.polynomial 89, [19, 81, 102], ⟨268, false, (52579/200000)⟩⟩, ⟨.polynomial 67, [34, 19, 16], ⟨34, true, (104913/250000)⟩⟩, ⟨.polynomial 68, [35, 104, 63], ⟨38, true, (380843/1000000)⟩⟩, ⟨.polynomial 23, [107, 7, 88], ⟨59, true, (84737/250000)⟩⟩, ⟨.polynomial 69, [15, 54, 91], ⟨125, true, (81667/200000)⟩⟩, ⟨.polynomial 25, [102, 25, 13], ⟨258, true, (6861/20000)⟩⟩, ⟨.polynomial 26, [61, 26, 15], ⟨128, true, (481343/1000000)⟩⟩]
def state63 : List Endpoint := [⟨128, true, (481343/1000000)⟩, ⟨258, true, (6861/20000)⟩, ⟨125, true, (81667/200000)⟩, ⟨59, true, (84737/250000)⟩, ⟨38, true, (380843/1000000)⟩, ⟨34, true, (104913/250000)⟩, ⟨268, false, (52579/200000)⟩, ⟨28, true, (23049/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 81, [22, 30, 67], ⟨134, true, (239011/500000)⟩⟩, ⟨.polynomial 78, [23, 101, 66], ⟨347, true, (389323/1000000)⟩⟩, ⟨.polynomial 90, [24, 31, 68], ⟨349, true, (434877/1000000)⟩⟩, ⟨.polynomial 27, [81, 22, 95], ⟨357, false, (518513/1000000)⟩⟩, ⟨.polynomial 27, [21, 23, 96], ⟨359, true, (97273/250000)⟩⟩, ⟨.polynomial 28, [35, 73, 21], ⟨138, true, (426629/1000000)⟩⟩, ⟨.polynomial 70, [106, 74, 20], ⟨378, true, (362089/1000000)⟩⟩, ⟨.polynomial 82, [41, 99, 97], ⟨589, true, (284957/1000000)⟩⟩]
def state64 : List Endpoint := [⟨589, true, (284957/1000000)⟩, ⟨378, true, (362089/1000000)⟩, ⟨138, true, (426629/1000000)⟩, ⟨359, true, (97273/250000)⟩, ⟨357, false, (518513/1000000)⟩, ⟨349, true, (434877/1000000)⟩, ⟨347, true, (389323/1000000)⟩, ⟨134, true, (239011/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 30, [1, 4], ⟨358, true, (89281/500000)⟩⟩, ⟨.polynomial 31, [61], ⟨13, true, (362087/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨145, false, (260989/500000)⟩⟩, ⟨.polynomial 94, [39], ⟨135, false, (34943/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [101, 118, 37, 38, 16, 119, 114], ⟨368, true, (32949/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [101, 40, 122, 39, 51, 64, 52], ⟨146, true, (124723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [102, 41, 123, 40, 34, 64, 46], ⟨469, true, (228701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [101, 2, 124, 55, 101], ⟨36, false, (337787/1000000)⟩⟩]
def state65 : List Endpoint := [⟨36, false, (337787/1000000)⟩, ⟨469, true, (228701/1000000)⟩, ⟨146, true, (124723/500000)⟩, ⟨368, true, (32949/250000)⟩, ⟨135, false, (34943/40000)⟩, ⟨145, false, (260989/500000)⟩, ⟨13, true, (362087/1000000)⟩, ⟨358, true, (89281/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨36, false, (337787/1000000)⟩, ⟨469, true, (228701/1000000)⟩, ⟨146, true, (124723/500000)⟩, ⟨368, true, (32949/250000)⟩, ⟨135, false, (34943/40000)⟩, ⟨145, false, (260989/500000)⟩, ⟨13, true, (362087/1000000)⟩, ⟨358, true, (89281/500000)⟩, ⟨589, true, (284957/1000000)⟩, ⟨138, true, (426629/1000000)⟩, ⟨359, true, (97273/250000)⟩, ⟨349, true, (434877/1000000)⟩, ⟨347, true, (389323/1000000)⟩, ⟨134, true, (239011/500000)⟩, ⟨128, true, (481343/1000000)⟩, ⟨258, true, (6861/20000)⟩, ⟨125, true, (81667/200000)⟩, ⟨59, true, (84737/250000)⟩, ⟨38, true, (380843/1000000)⟩, ⟨34, true, (104913/250000)⟩, ⟨268, false, (52579/200000)⟩, ⟨28, true, (23049/62500)⟩, ⟨24, true, (421581/1000000)⟩, ⟨89, true, (329763/1000000)⟩, ⟨279, true, (137517/1000000)⟩, ⟨178, true, (63211/500000)⟩, ⟨69, true, (117227/500000)⟩, ⟨678, true, (27521/200000)⟩, ⟨568, true, (74641/500000)⟩, ⟨168, true, (171559/1000000)⟩, ⟨357, true, (19327/125000)⟩, ⟨257, true, (130351/1000000)⟩, ⟨379, true, (35369/250000)⟩, ⟨47, true, (255001/1000000)⟩, ⟨346, true, (3429/31250)⟩, ⟨78, true, (14357/50000)⟩, ⟨58, true, (332869/1000000)⟩, ⟨46, true, (30713/200000)⟩, ⟨268, true, (3149/31250)⟩, ⟨689, true, (70777/500000)⟩, ⟨48, true, (69979/500000)⟩, ⟨578, true, (98957/1000000)⟩, ⟨149, true, (10493/100000)⟩, ⟨139, true, (1961/15625)⟩, ⟨148, true, (74519/500000)⟩, ⟨36, true, (156359/1000000)⟩, ⟨239, true, (109889/1000000)⟩, ⟨123, true, (2072/15625)⟩, ⟨249, true, (61751/125000)⟩, ⟨124, true, (136681/250000)⟩, ⟨15, true, (362087/1000000)⟩, ⟨39, true, (73581/250000)⟩, ⟨137, true, (21863/100000)⟩, ⟨127, true, (23123/125000)⟩, ⟨347, false, (8611/15625)⟩, ⟨37, true, (49999/125000)⟩, ⟨17, true, (176087/1000000)⟩, ⟨478, true, (106943/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 47, 49, 50, 52, 53, 55, 56, 57, 58, 66, 67, 68, 71, 72, 73, 74, 75, 76, 79, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 3, 92, 45, 33, 12, 57], ⟨467, true, (47077/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [70, 4, 93, 46, 18, 11, 9], ⟨569, true, (314819/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [69, 79, 58, 96, 53, 64, 45], ⟨379, false, (481621/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 80, 59, 97, 43, 83, 47], ⟨478, true, (107513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [58, 3, 87, 38, 51, 53, 57], ⟨126, true, (212919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [59, 4, 88, 39, 51, 53, 29], ⟨269, true, (18021/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [60, 5, 89, 40, 19, 58], ⟨136, true, (124197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [61, 6, 90, 41, 18, 39], ⟨369, true, (20311/200000)⟩⟩]
def state66 : List Endpoint := [⟨369, true, (20311/200000)⟩, ⟨136, true, (124197/1000000)⟩, ⟨269, true, (18021/100000)⟩, ⟨126, true, (212919/1000000)⟩, ⟨478, true, (107513/1000000)⟩, ⟨379, false, (481621/1000000)⟩, ⟨569, true, (314819/1000000)⟩, ⟨467, true, (47077/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [62, 7, 91, 42, 51, 50, 82], ⟨169, true, (106119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [13, 86, 61, 39, 72, 70], ⟨378, false, (561567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [72, 85, 42, 40, 16, 60, 103], ⟨17, true, (22099/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 38, 14, 94, 66, 29], ⟨36, true, (78473/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 89, 91, 93, 31, 107, 18], ⟨37, true, (402201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 90, 92, 94, 77, 71], ⟨347, false, (547879/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [73, 87, 89, 55, 30, 28, 100], ⟨127, true, (186659/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 88, 90, 56, 99, 24, 58], ⟨137, true, (109689/500000)⟩⟩]
def state67 : List Endpoint := [⟨137, true, (109689/500000)⟩, ⟨127, true, (186659/1000000)⟩, ⟨347, false, (547879/1000000)⟩, ⟨37, true, (402201/1000000)⟩, ⟨36, true, (78473/500000)⟩, ⟨17, true, (22099/125000)⟩, ⟨378, false, (561567/1000000)⟩, ⟨169, true, (106119/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 33, [22, 82], ⟨39, true, (295219/1000000)⟩⟩, ⟨.polynomial 72, [5, 54, 51], ⟨34, true, (420239/1000000)⟩⟩, ⟨.polynomial 35, [6, 110, 21], ⟨38, true, (190871/500000)⟩⟩, ⟨.polynomial 36, [113, 8, 96], ⟨15, true, (45349/125000)⟩⟩, ⟨.polynomial 73, [109, 15, 22], ⟨124, true, (111073/200000)⟩⟩, ⟨.polynomial 38, [110, 15, 22], ⟨249, true, (501911/1000000)⟩⟩, ⟨.polynomial 39, [53, 7, 99], ⟨125, true, (41001/100000)⟩⟩, ⟨.polynomial 40, [18, 61, 52], ⟨128, true, (242623/500000)⟩⟩]
def state68 : List Endpoint := [⟨128, true, (242623/500000)⟩, ⟨125, true, (41001/100000)⟩, ⟨249, true, (501911/1000000)⟩, ⟨124, true, (111073/200000)⟩, ⟨15, true, (45349/125000)⟩, ⟨38, true, (190871/500000)⟩, ⟨34, true, (420239/1000000)⟩, ⟨39, true, (295219/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨128, true, (242623/500000)⟩, ⟨125, true, (41001/100000)⟩, ⟨249, true, (501911/1000000)⟩, ⟨124, true, (111073/200000)⟩, ⟨15, true, (45349/125000)⟩, ⟨38, true, (190871/500000)⟩, ⟨34, true, (420239/1000000)⟩, ⟨39, true, (295219/1000000)⟩, ⟨137, true, (109689/500000)⟩, ⟨127, true, (186659/1000000)⟩, ⟨347, false, (547879/1000000)⟩, ⟨37, true, (402201/1000000)⟩, ⟨17, true, (22099/125000)⟩, ⟨378, false, (561567/1000000)⟩, ⟨169, true, (106119/1000000)⟩, ⟨369, true, (20311/200000)⟩, ⟨136, true, (124197/1000000)⟩, ⟨126, true, (212919/1000000)⟩, ⟨478, true, (107513/1000000)⟩, ⟨379, false, (481621/1000000)⟩, ⟨569, true, (314819/1000000)⟩, ⟨467, true, (47077/250000)⟩, ⟨36, false, (337787/1000000)⟩, ⟨469, true, (228701/1000000)⟩, ⟨146, true, (124723/500000)⟩, ⟨368, true, (32949/250000)⟩, ⟨135, false, (34943/40000)⟩, ⟨13, true, (362087/1000000)⟩, ⟨358, true, (89281/500000)⟩, ⟨589, true, (284957/1000000)⟩, ⟨258, true, (6861/20000)⟩, ⟨268, false, (52579/200000)⟩, ⟨28, true, (23049/62500)⟩, ⟨24, true, (421581/1000000)⟩, ⟨89, true, (329763/1000000)⟩, ⟨178, true, (63211/500000)⟩, ⟨69, true, (117227/500000)⟩, ⟨678, true, (27521/200000)⟩, ⟨568, true, (74641/500000)⟩, ⟨168, true, (171559/1000000)⟩, ⟨357, true, (19327/125000)⟩, ⟨379, true, (35369/250000)⟩, ⟨346, true, (3429/31250)⟩, ⟨78, true, (14357/50000)⟩, ⟨58, true, (332869/1000000)⟩, ⟨46, true, (30713/200000)⟩, ⟨689, true, (70777/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 39, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 63, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 83, [42, 16, 24], ⟨134, true, (483371/1000000)⟩⟩, ⟨.polynomial 41, [43, 72, 22], ⟨347, true, (97759/250000)⟩⟩, ⟨.polynomial 42, [44, 17, 25], ⟨349, true, (27499/62500)⟩⟩, ⟨.polynomial 43, [19, 28, 42], ⟨138, true, (13361/31250)⟩⟩, ⟨.polynomial 44, [75, 29, 41], ⟨378, true, (362401/1000000)⟩⟩, ⟨.polynomial 45, [30, 20, 51], ⟨389, true, (74981/200000)⟩⟩, ⟨.polynomial 46, [91, 22, 33, 85, 28], ⟨123, true, (33471/250000)⟩⟩, ⟨.polynomial 47, [92, 78, 18, 86, 29], ⟨237, true, (136339/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (136339/1000000)⟩, ⟨123, true, (33471/250000)⟩, ⟨389, true, (74981/200000)⟩, ⟨378, true, (362401/1000000)⟩, ⟨138, true, (13361/31250)⟩, ⟨349, true, (27499/62500)⟩, ⟨347, true, (97759/250000)⟩, ⟨134, true, (483371/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 74, [93, 2, 15, 86, 65], ⟨239, true, (110777/1000000)⟩⟩, ⟨.polynomial 48, [20, 34, 14, 80, 22], ⟨36, true, (157613/1000000)⟩⟩, ⟨.polynomial 49, [9, 81, 52, 18, 20], ⟨136, true, (62993/500000)⟩⟩, ⟨.polynomial 95, [53, 52, 8, 82, 21], ⟨369, true, (103019/1000000)⟩⟩, ⟨.polynomial 4, [11, 80, 85, 82, 65], ⟨148, true, (75373/500000)⟩⟩, ⟨.polynomial 50, [40, 83, 17, 12, 39], ⟨14, true, (9887/31250)⟩⟩, ⟨.polynomial 52, [41, 78, 95, 86, 69], ⟨139, true, (62829/500000)⟩⟩, ⟨.polynomial 86, [15, 77, 89, 50, 69], ⟨189, true, (12541/125000)⟩⟩]
def state70 : List Endpoint := [⟨189, true, (12541/125000)⟩, ⟨139, true, (62829/500000)⟩, ⟨14, true, (9887/31250)⟩, ⟨148, true, (75373/500000)⟩, ⟨369, true, (103019/1000000)⟩, ⟨136, true, (62993/500000)⟩, ⟨36, true, (157613/1000000)⟩, ⟨239, true, (110777/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 79, [56, 77, 11, 79, 35], ⟨578, true, (49917/500000)⟩⟩, ⟨.polynomial 11, [22, 85, 61, 90, 69], ⟨48, true, (70651/500000)⟩⟩, ⟨.polynomial 12, [91, 47, 12, 86, 70], ⟨489, true, (130477/1000000)⟩⟩, ⟨.polynomial 96, [98, 62, 90, 51, 11, 99, 76], ⟨267, true, (16371/125000)⟩⟩, ⟨.polynomial 91, [100, 22, 54, 97, 56, 96, 80], ⟨689, true, (28739/200000)⟩⟩, ⟨.polynomial 92, [89, 100, 49, 98, 94, 96, 52], ⟨345, true, (25793/200000)⟩⟩, ⟨.polynomial 80, [9, 101, 18, 99, 95, 39, 69], ⟨268, true, (102057/1000000)⟩⟩, ⟨.polynomial 56, [56, 94, 100, 34, 68, 15, 33], ⟨26, true, (178047/1000000)⟩⟩]
def state71 : List Endpoint := [⟨26, true, (178047/1000000)⟩, ⟨268, true, (102057/1000000)⟩, ⟨345, true, (25793/200000)⟩, ⟨689, true, (28739/200000)⟩, ⟨267, true, (16371/125000)⟩, ⟨489, true, (130477/1000000)⟩, ⟨48, true, (70651/500000)⟩, ⟨578, true, (49917/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 57, [90, 35, 104, 22, 6, 95, 37], ⟨46, true, (154767/1000000)⟩⟩, ⟨.polynomial 58, [108, 12, 53, 11, 30, 95, 72], ⟨58, true, (168409/500000)⟩⟩, ⟨.polynomial 76, [111, 92, 104, 1, 31, 103, 85], ⟨346, true, (110271/1000000)⟩⟩, ⟨.polynomial 15, [110, 94, 31, 25, 54, 96, 53], ⟨47, true, (257331/1000000)⟩⟩, ⟨.polynomial 59, [34, 92, 25, 32, 35, 98, 54], ⟨49, true, (321747/1000000)⟩⟩, ⟨.polynomial 17, [24, 93, 90, 101, 23, 94, 78], ⟨379, true, (28441/200000)⟩⟩, ⟨.polynomial 18, [63, 95, 33, 112, 114, 99, 86], ⟨257, true, (66073/500000)⟩⟩, ⟨.polynomial 87, [37, 96, 30, 113, 58, 100, 87], ⟨357, true, (156323/1000000)⟩⟩]
def state72 : List Endpoint := [⟨357, true, (156323/1000000)⟩, ⟨257, true, (66073/500000)⟩, ⟨379, true, (28441/200000)⟩, ⟨49, true, (321747/1000000)⟩, ⟨47, true, (257331/1000000)⟩, ⟨346, true, (110271/1000000)⟩, ⟨58, true, (168409/500000)⟩, ⟨46, true, (154767/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 62, [104, 112, 36, 57, 59, 70, 90], ⟨168, true, (86211/500000)⟩⟩, ⟨.polynomial 20, [11, 0, 103, 58, 105, 99, 80], ⟨568, true, (75081/500000)⟩⟩, ⟨.polynomial 77, [101, 59, 42, 100, 32, 1, 81], ⟨678, true, (13881/100000)⟩⟩, ⟨.polynomial 88, [118, 49, 39, 23, 62, 55, 61], ⟨69, true, (118807/500000)⟩⟩, ⟨.polynomial 64, [37, 97, 36, 99, 66, 98, 85], ⟨279, true, (138987/1000000)⟩⟩, ⟨.polynomial 65, [120, 21, 41, 31, 64, 66, 63], ⟨89, true, (334639/1000000)⟩⟩, ⟨.polynomial 66, [14, 13, 115], ⟨24, true, (212907/500000)⟩⟩, ⟨.polynomial 89, [15, 98, 119], ⟨268, false, (32483/125000)⟩⟩]
def state73 : List Endpoint := [⟨268, false, (32483/125000)⟩, ⟨24, true, (212907/500000)⟩, ⟨89, true, (334639/1000000)⟩, ⟨279, true, (138987/1000000)⟩, ⟨69, true, (118807/500000)⟩, ⟨678, true, (13881/100000)⟩, ⟨568, true, (75081/500000)⟩, ⟨168, true, (86211/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨268, false, (32483/125000)⟩, ⟨24, true, (212907/500000)⟩, ⟨89, true, (334639/1000000)⟩, ⟨279, true, (138987/1000000)⟩, ⟨69, true, (118807/500000)⟩, ⟨678, true, (13881/100000)⟩, ⟨568, true, (75081/500000)⟩, ⟨168, true, (86211/500000)⟩, ⟨357, true, (156323/1000000)⟩, ⟨257, true, (66073/500000)⟩, ⟨379, true, (28441/200000)⟩, ⟨49, true, (321747/1000000)⟩, ⟨47, true, (257331/1000000)⟩, ⟨346, true, (110271/1000000)⟩, ⟨58, true, (168409/500000)⟩, ⟨46, true, (154767/1000000)⟩, ⟨26, true, (178047/1000000)⟩, ⟨268, true, (102057/1000000)⟩, ⟨345, true, (25793/200000)⟩, ⟨689, true, (28739/200000)⟩, ⟨267, true, (16371/125000)⟩, ⟨489, true, (130477/1000000)⟩, ⟨48, true, (70651/500000)⟩, ⟨578, true, (49917/500000)⟩, ⟨139, true, (62829/500000)⟩, ⟨14, true, (9887/31250)⟩, ⟨148, true, (75373/500000)⟩, ⟨369, true, (103019/1000000)⟩, ⟨136, true, (62993/500000)⟩, ⟨36, true, (157613/1000000)⟩, ⟨239, true, (110777/1000000)⟩, ⟨123, true, (33471/250000)⟩, ⟨249, true, (501911/1000000)⟩, ⟨124, true, (111073/200000)⟩, ⟨15, true, (45349/125000)⟩, ⟨137, true, (109689/500000)⟩, ⟨127, true, (186659/1000000)⟩, ⟨347, false, (547879/1000000)⟩, ⟨37, true, (402201/1000000)⟩, ⟨17, true, (22099/125000)⟩, ⟨126, true, (212919/1000000)⟩, ⟨478, true, (107513/1000000)⟩, ⟨467, true, (47077/250000)⟩, ⟨469, true, (228701/1000000)⟩, ⟨146, true, (124723/500000)⟩, ⟨368, true, (32949/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 42, 43, 44, 48, 49, 50, 51, 52, 57, 58, 61, 63, 64, 65, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 67, [29, 15, 13], ⟨34, true, (422651/1000000)⟩⟩, ⟨.polynomial 68, [30, 79, 46], ⟨38, true, (382409/1000000)⟩⟩, ⟨.polynomial 97, [77, 22, 44], ⟨247, true, (103069/250000)⟩⟩, ⟨.polynomial 69, [12, 39, 66], ⟨125, true, (82361/200000)⟩⟩, ⟨.polynomial 26, [44, 21, 11], ⟨128, true, (243699/500000)⟩⟩, ⟨.polynomial 81, [18, 33, 49], ⟨134, true, (485703/1000000)⟩⟩, ⟨.polynomial 90, [19, 33, 49], ⟨349, true, (441991/1000000)⟩⟩, ⟨.polynomial 27, [57, 17, 68], ⟨357, false, (64723/125000)⟩⟩]
def state74 : List Endpoint := [⟨357, false, (64723/125000)⟩, ⟨349, true, (441991/1000000)⟩, ⟨134, true, (485703/1000000)⟩, ⟨128, true, (243699/500000)⟩, ⟨125, true, (82361/200000)⟩, ⟨247, true, (103069/250000)⟩, ⟨38, true, (382409/1000000)⟩, ⟨34, true, (422651/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 28, [36, 53, 15], ⟨138, true, (107551/250000)⟩⟩, ⟨.polynomial 70, [78, 54, 14], ⟨378, true, (181803/500000)⟩⟩, ⟨.polynomial 30, [0, 2], ⟨358, true, (179569/1000000)⟩⟩, ⟨.polynomial 31, [45], ⟨13, true, (45349/125000)⟩⟩, ⟨.polynomial 32, [6], ⟨145, false, (514297/1000000)⟩⟩, ⟨.polynomial 94, [31], ⟨135, false, (174207/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 89, 29, 30, 12, 90, 85], ⟨368, true, (132007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 32, 93, 31, 40, 48, 41], ⟨146, true, (31683/125000)⟩⟩]
def state75 : List Endpoint := [⟨146, true, (31683/125000)⟩, ⟨368, true, (132007/1000000)⟩, ⟨135, false, (174207/200000)⟩, ⟨145, false, (514297/1000000)⟩, ⟨13, true, (45349/125000)⟩, ⟨358, true, (179569/1000000)⟩, ⟨378, true, (181803/500000)⟩, ⟨138, true, (107551/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 33, 94, 32, 28, 13, 57], ⟨467, true, (94849/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [74, 34, 95, 33, 28, 49, 38], ⟨469, true, (232309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [73, 3, 96, 47, 73], ⟨36, false, (42197/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 82, 58, 99, 41, 85, 45], ⟨478, true, (107943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 3, 89, 33, 51, 53, 56], ⟨126, true, (4321/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [58, 4, 90, 34, 51, 53, 24], ⟨269, true, (2857/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [59, 5, 91, 35, 16, 57], ⟨136, true, (126599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [60, 6, 92, 36, 16, 33], ⟨369, true, (103647/1000000)⟩⟩]
def state76 : List Endpoint := [⟨369, true, (103647/1000000)⟩, ⟨136, true, (126599/1000000)⟩, ⟨269, true, (2857/15625)⟩, ⟨126, true, (4321/20000)⟩, ⟨478, true, (107943/1000000)⟩, ⟨36, false, (42197/125000)⟩, ⟨469, true, (232309/1000000)⟩, ⟨467, true, (94849/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨369, true, (103647/1000000)⟩, ⟨136, true, (126599/1000000)⟩, ⟨269, true, (2857/15625)⟩, ⟨126, true, (4321/20000)⟩, ⟨478, true, (107943/1000000)⟩, ⟨36, false, (42197/125000)⟩, ⟨469, true, (232309/1000000)⟩, ⟨467, true, (94849/500000)⟩, ⟨146, true, (31683/125000)⟩, ⟨368, true, (132007/1000000)⟩, ⟨135, false, (174207/200000)⟩, ⟨145, false, (514297/1000000)⟩, ⟨13, true, (45349/125000)⟩, ⟨358, true, (179569/1000000)⟩, ⟨138, true, (107551/250000)⟩, ⟨128, true, (243699/500000)⟩, ⟨125, true, (82361/200000)⟩, ⟨38, true, (382409/1000000)⟩, ⟨34, true, (422651/1000000)⟩, ⟨268, false, (32483/125000)⟩, ⟨24, true, (212907/500000)⟩, ⟨89, true, (334639/1000000)⟩, ⟨69, true, (118807/500000)⟩, ⟨678, true, (13881/100000)⟩, ⟨568, true, (75081/500000)⟩, ⟨168, true, (86211/500000)⟩, ⟨357, true, (156323/1000000)⟩, ⟨379, true, (28441/200000)⟩, ⟨346, true, (110271/1000000)⟩, ⟨58, true, (168409/500000)⟩, ⟨46, true, (154767/1000000)⟩, ⟨689, true, (28739/200000)⟩, ⟨578, true, (49917/500000)⟩, ⟨139, true, (62829/500000)⟩, ⟨15, true, (45349/125000)⟩, ⟨137, true, (109689/500000)⟩, ⟨37, true, (402201/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 37, 38, 39, 43, 47, 48, 58, 59, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [10, 54, 35, 26, 42, 40], ⟨378, false, (561003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 53, 28, 27, 13, 35, 71], ⟨17, true, (22159/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 25, 11, 62, 38, 19], ⟨36, true, (158033/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 57, 59, 61, 21, 75, 15], ⟨37, true, (25237/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 58, 60, 62, 47, 41], ⟨347, false, (272647/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [43, 55, 57, 37, 21, 20, 68], ⟨127, true, (187927/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 56, 58, 38, 67, 20, 39], ⟨137, true, (219967/1000000)⟩⟩, ⟨.polynomial 72, [4, 37, 35], ⟨34, true, (423071/1000000)⟩⟩]
def state77 : List Endpoint := [⟨34, true, (423071/1000000)⟩, ⟨137, true, (219967/1000000)⟩, ⟨127, true, (187927/1000000)⟩, ⟨347, false, (272647/500000)⟩, ⟨37, true, (25237/62500)⟩, ⟨36, true, (158033/1000000)⟩, ⟨17, true, (22159/125000)⟩, ⟨378, false, (561003/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 35, [5, 77, 17], ⟨38, true, (1197/3125)⟩⟩, ⟨.polynomial 36, [80, 7, 63], ⟨15, true, (45409/125000)⟩⟩, ⟨.polynomial 73, [76, 13, 18], ⟨124, true, (281257/500000)⟩⟩, ⟨.polynomial 38, [77, 13, 17], ⟨249, true, (508157/1000000)⟩⟩, ⟨.polynomial 83, [40, 13, 20], ⟨134, true, (245167/500000)⟩⟩, ⟨.polynomial 41, [41, 73, 20], ⟨347, true, (392969/1000000)⟩⟩, ⟨.polynomial 42, [42, 14, 20], ⟨349, true, (446227/1000000)⟩⟩, ⟨.polynomial 43, [16, 24, 40], ⟨138, true, (107757/250000)⟩⟩]
def state78 : List Endpoint := [⟨138, true, (107757/250000)⟩, ⟨349, true, (446227/1000000)⟩, ⟨347, true, (392969/1000000)⟩, ⟨134, true, (245167/500000)⟩, ⟨249, true, (508157/1000000)⟩, ⟨124, true, (281257/500000)⟩, ⟨15, true, (45409/125000)⟩, ⟨38, true, (1197/3125)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 44, [76, 25, 39], ⟨378, true, (363817/1000000)⟩⟩, ⟨.polynomial 45, [26, 17, 48], ⟨389, true, (379349/1000000)⟩⟩, ⟨.polynomial 46, [92, 19, 30, 86, 23], ⟨123, true, (16853/125000)⟩⟩, ⟨.polynomial 47, [93, 79, 15, 87, 24], ⟨237, true, (68431/500000)⟩⟩, ⟨.polynomial 48, [16, 29, 11, 80, 19], ⟨36, true, (9907/62500)⟩⟩, ⟨.polynomial 49, [8, 81, 49, 14, 16], ⟨136, true, (32027/250000)⟩⟩, ⟨.polynomial 95, [50, 49, 7, 82, 17], ⟨369, true, (104861/1000000)⟩⟩, ⟨.polynomial 4, [10, 80, 85, 82, 66], ⟨148, true, (152123/1000000)⟩⟩]
def state79 : List Endpoint := [⟨148, true, (152123/1000000)⟩, ⟨369, true, (104861/1000000)⟩, ⟨136, true, (32027/250000)⟩, ⟨36, true, (9907/62500)⟩, ⟨237, true, (68431/500000)⟩, ⟨123, true, (16853/125000)⟩, ⟨389, true, (379349/1000000)⟩, ⟨378, true, (363817/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 50, [36, 83, 14, 11, 34], ⟨14, true, (320703/1000000)⟩⟩, ⟨.polynomial 52, [37, 78, 95, 86, 69], ⟨139, true, (62879/500000)⟩⟩, ⟨.polynomial 11, [17, 83, 55, 88, 68], ⟨48, true, (7117/50000)⟩⟩, ⟨.polynomial 91, [96, 15, 48, 93, 49, 92, 76], ⟨689, true, (7281/50000)⟩⟩, ⟨.polynomial 92, [85, 96, 41, 94, 90, 92, 47], ⟨345, true, (130829/1000000)⟩⟩, ⟨.polynomial 80, [5, 97, 13, 95, 91, 32, 66], ⟨268, true, (51543/500000)⟩⟩, ⟨.polynomial 56, [50, 90, 96, 26, 60, 10, 25], ⟨26, true, (90167/500000)⟩⟩, ⟨.polynomial 57, [86, 27, 100, 17, 4, 91, 30], ⟨46, true, (155679/1000000)⟩⟩]
def state80 : List Endpoint := [⟨46, true, (155679/1000000)⟩, ⟨26, true, (90167/500000)⟩, ⟨268, true, (51543/500000)⟩, ⟨345, true, (130829/1000000)⟩, ⟨689, true, (7281/50000)⟩, ⟨48, true, (7117/50000)⟩, ⟨139, true, (62879/500000)⟩, ⟨14, true, (320703/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 58, [104, 8, 45, 7, 23, 91, 69], ⟨58, true, (339849/1000000)⟩⟩, ⟨.polynomial 93, [29, 9, 16, 8, 24, 89, 70], ⟨78, true, (296429/1000000)⟩⟩, ⟨.polynomial 98, [102, 90, 94, 23, 14, 42, 71], ⟨267, true, (66333/500000)⟩⟩, ⟨.polynomial 76, [109, 90, 102, 3, 26, 101, 83], ⟨346, true, (55329/500000)⟩⟩, ⟨.polynomial 15, [108, 92, 26, 22, 48, 94, 46], ⟨47, true, (129589/500000)⟩⟩, ⟨.polynomial 17, [20, 90, 87, 98, 19, 91, 76], ⟨379, true, (142863/1000000)⟩⟩, ⟨.polynomial 18, [58, 92, 27, 109, 111, 96, 83], ⟨257, true, (8347/62500)⟩⟩, ⟨.polynomial 87, [31, 93, 26, 110, 51, 97, 84], ⟨357, true, (7881/50000)⟩⟩]
def state81 : List Endpoint := [⟨357, true, (7881/50000)⟩, ⟨257, true, (8347/62500)⟩, ⟨379, true, (142863/1000000)⟩, ⟨47, true, (129589/500000)⟩, ⟨346, true, (55329/500000)⟩, ⟨267, true, (66333/500000)⟩, ⟨78, true, (296429/1000000)⟩, ⟨58, true, (339849/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨357, true, (7881/50000)⟩, ⟨257, true, (8347/62500)⟩, ⟨379, true, (142863/1000000)⟩, ⟨47, true, (129589/500000)⟩, ⟨346, true, (55329/500000)⟩, ⟨267, true, (66333/500000)⟩, ⟨78, true, (296429/1000000)⟩, ⟨58, true, (339849/1000000)⟩, ⟨46, true, (155679/1000000)⟩, ⟨26, true, (90167/500000)⟩, ⟨268, true, (51543/500000)⟩, ⟨345, true, (130829/1000000)⟩, ⟨689, true, (7281/50000)⟩, ⟨48, true, (7117/50000)⟩, ⟨139, true, (62879/500000)⟩, ⟨14, true, (320703/1000000)⟩, ⟨148, true, (152123/1000000)⟩, ⟨369, true, (104861/1000000)⟩, ⟨136, true, (32027/250000)⟩, ⟨36, true, (9907/62500)⟩, ⟨123, true, (16853/125000)⟩, ⟨138, true, (107757/250000)⟩, ⟨347, true, (392969/1000000)⟩, ⟨124, true, (281257/500000)⟩, ⟨15, true, (45409/125000)⟩, ⟨137, true, (219967/1000000)⟩, ⟨127, true, (187927/1000000)⟩, ⟨347, false, (272647/500000)⟩, ⟨37, true, (25237/62500)⟩, ⟨17, true, (22159/125000)⟩, ⟨126, true, (4321/20000)⟩, ⟨478, true, (107943/1000000)⟩, ⟨469, true, (232309/1000000)⟩, ⟨467, true, (94849/500000)⟩, ⟨146, true, (31683/125000)⟩, ⟨368, true, (132007/1000000)⟩, ⟨13, true, (45349/125000)⟩, ⟨568, true, (75081/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 29, 30, 33, 34, 35, 36, 38, 43, 44, 46, 47, 48, 49, 52, 64, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 99, [16, 0, 21, 59, 63, 55, 38], ⟨578, true, (100849/1000000)⟩⟩, ⟨.polynomial 62, [63, 70, 25, 36, 37, 38, 49], ⟨168, true, (86533/500000)⟩⟩, ⟨.polynomial 20, [13, 0, 62, 37, 64, 58, 40], ⟨568, true, (75403/500000)⟩⟩, ⟨.polynomial 77, [60, 38, 28, 59, 25, 1, 41], ⟨678, true, (69863/500000)⟩⟩, ⟨.polynomial 66, [13, 12, 70], ⟨24, true, (429013/1000000)⟩⟩, ⟨.polynomial 89, [14, 74, 15], ⟨28, true, (18821/50000)⟩⟩, ⟨.polynomial 89, [15, 55, 75], ⟨268, false, (257577/1000000)⟩⟩, ⟨.polynomial 67, [26, 15, 11], ⟨34, true, (424849/1000000)⟩⟩]
def state82 : List Endpoint := [⟨34, true, (424849/1000000)⟩, ⟨268, false, (257577/1000000)⟩, ⟨28, true, (18821/50000)⟩, ⟨24, true, (429013/1000000)⟩, ⟨678, true, (69863/500000)⟩, ⟨568, true, (75403/500000)⟩, ⟨168, true, (86533/500000)⟩, ⟨578, true, (100849/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 68, [27, 77, 43], ⟨38, true, (383519/1000000)⟩⟩, ⟨.polynomial 97, [75, 14, 42], ⟨247, true, (103841/250000)⟩⟩, ⟨.polynomial 69, [11, 36, 65], ⟨125, true, (414479/1000000)⟩⟩, ⟨.polynomial 25, [76, 21, 8], ⟨258, true, (86723/250000)⟩⟩, ⟨.polynomial 26, [42, 22, 10], ⟨128, true, (246101/500000)⟩⟩, ⟨.polynomial 81, [17, 31, 47], ⟨134, true, (49223/100000)⟩⟩, ⟨.polynomial 90, [18, 31, 46], ⟨349, true, (111957/250000)⟩⟩, ⟨.polynomial 27, [57, 17, 68], ⟨357, false, (258563/500000)⟩⟩]
def state83 : List Endpoint := [⟨357, false, (258563/500000)⟩, ⟨349, true, (111957/250000)⟩, ⟨134, true, (49223/100000)⟩, ⟨128, true, (246101/500000)⟩, ⟨258, true, (86723/250000)⟩, ⟨125, true, (414479/1000000)⟩, ⟨247, true, (103841/250000)⟩, ⟨38, true, (383519/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 28, [34, 51, 14], ⟨138, true, (433181/1000000)⟩⟩, ⟨.polynomial 70, [78, 52, 13], ⟨378, true, (364733/1000000)⟩⟩, ⟨.polynomial 30, [0, 2], ⟨358, true, (4509/25000)⟩⟩, ⟨.polynomial 31, [43], ⟨13, true, (45409/125000)⟩⟩, ⟨.polynomial 32, [6], ⟨145, false, (50777/100000)⟩⟩, ⟨.polynomial 94, [32], ⟨135, false, (869171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 88, 30, 31, 13, 89, 85], ⟨368, true, (33039/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 33, 92, 32, 38, 46, 39], ⟨146, true, (32093/125000)⟩⟩]
def state84 : List Endpoint := [⟨146, true, (32093/125000)⟩, ⟨368, true, (33039/250000)⟩, ⟨135, false, (869171/1000000)⟩, ⟨145, false, (50777/100000)⟩, ⟨13, true, (45409/125000)⟩, ⟨358, true, (4509/25000)⟩, ⟨378, true, (364733/1000000)⟩, ⟨138, true, (433181/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 34, 93, 33, 27, 14, 55], ⟨467, true, (191159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [72, 2, 94, 44, 72], ⟨36, false, (337427/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [71, 81, 55, 97, 39, 84, 42], ⟨478, true, (108283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [54, 2, 88, 31, 47, 50, 53], ⟨126, true, (109271/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [55, 3, 89, 32, 14, 53], ⟨136, true, (32147/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [56, 4, 90, 33, 14, 31], ⟨369, true, (13171/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [8, 85, 55, 30, 73, 71], ⟨378, false, (280289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [73, 84, 33, 31, 11, 55, 101], ⟨17, true, (88829/500000)⟩⟩]
def state85 : List Endpoint := [⟨17, true, (88829/500000)⟩, ⟨378, false, (280289/500000)⟩, ⟨369, true, (13171/125000)⟩, ⟨136, true, (32147/250000)⟩, ⟨126, true, (109271/500000)⟩, ⟨478, true, (108283/1000000)⟩, ⟨36, false, (337427/1000000)⟩, ⟨467, true, (191159/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨17, true, (88829/500000)⟩, ⟨378, false, (280289/500000)⟩, ⟨369, true, (13171/125000)⟩, ⟨136, true, (32147/250000)⟩, ⟨126, true, (109271/500000)⟩, ⟨478, true, (108283/1000000)⟩, ⟨36, false, (337427/1000000)⟩, ⟨467, true, (191159/1000000)⟩, ⟨146, true, (32093/125000)⟩, ⟨368, true, (33039/250000)⟩, ⟨135, false, (869171/1000000)⟩, ⟨145, false, (50777/100000)⟩, ⟨13, true, (45409/125000)⟩, ⟨358, true, (4509/25000)⟩, ⟨138, true, (433181/1000000)⟩, ⟨128, true, (246101/500000)⟩, ⟨258, true, (86723/250000)⟩, ⟨125, true, (414479/1000000)⟩, ⟨38, true, (383519/1000000)⟩, ⟨34, true, (424849/1000000)⟩, ⟨268, false, (257577/1000000)⟩, ⟨28, true, (18821/50000)⟩, ⟨24, true, (429013/1000000)⟩, ⟨678, true, (69863/500000)⟩, ⟨568, true, (75403/500000)⟩, ⟨168, true, (86533/500000)⟩, ⟨578, true, (100849/1000000)⟩, ⟨257, true, (8347/62500)⟩, ⟨346, true, (55329/500000)⟩, ⟨78, true, (296429/1000000)⟩, ⟨58, true, (339849/1000000)⟩, ⟨46, true, (155679/1000000)⟩, ⟨268, true, (51543/500000)⟩, ⟨689, true, (7281/50000)⟩, ⟨139, true, (62879/500000)⟩, ⟨37, true, (25237/62500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 38, 39, 40, 42, 44, 46, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 23, 9, 59, 35, 18], ⟨36, true, (158819/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 54, 56, 58, 20, 71, 13], ⟨37, true, (202513/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [13, 55, 57, 59, 44, 38], ⟨347, false, (108607/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [40, 52, 54, 29, 20, 18, 65], ⟨127, true, (94461/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [41, 53, 55, 30, 64, 18, 38], ⟨137, true, (55109/250000)⟩⟩, ⟨.polynomial 72, [4, 36, 33], ⟨34, true, (106289/250000)⟩⟩, ⟨.polynomial 35, [5, 73, 15], ⟨38, true, (15359/40000)⟩⟩, ⟨.polynomial 36, [76, 7, 60], ⟨15, true, (181829/500000)⟩⟩]
def state86 : List Endpoint := [⟨15, true, (181829/500000)⟩, ⟨38, true, (15359/40000)⟩, ⟨34, true, (106289/250000)⟩, ⟨137, true, (55109/250000)⟩, ⟨127, true, (94461/500000)⟩, ⟨347, false, (108607/200000)⟩, ⟨37, true, (202513/500000)⟩, ⟨36, true, (158819/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 73, [72, 12, 16], ⟨124, true, (284143/500000)⟩⟩, ⟨.polynomial 39, [36, 5, 62], ⟨125, true, (207737/500000)⟩⟩, ⟨.polynomial 40, [14, 42, 35], ⟨128, true, (247347/500000)⟩⟩, ⟨.polynomial 83, [39, 14, 19], ⟨134, true, (49599/100000)⟩⟩, ⟨.polynomial 41, [40, 71, 19], ⟨347, true, (394817/1000000)⟩⟩, ⟨.polynomial 43, [16, 22, 38], ⟨138, true, (43381/100000)⟩⟩, ⟨.polynomial 44, [73, 23, 37], ⟨378, true, (182441/500000)⟩⟩, ⟨.polynomial 45, [24, 17, 48], ⟨389, true, (47893/125000)⟩⟩]
def state87 : List Endpoint := [⟨389, true, (47893/125000)⟩, ⟨378, true, (182441/500000)⟩, ⟨138, true, (43381/100000)⟩, ⟨347, true, (394817/1000000)⟩, ⟨134, true, (49599/100000)⟩, ⟨128, true, (247347/500000)⟩, ⟨125, true, (207737/500000)⟩, ⟨124, true, (284143/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 47, [88, 75, 14, 82, 22], ⟨237, true, (137263/1000000)⟩⟩, ⟨.polynomial 48, [15, 26, 10, 76, 18], ⟨36, true, (79593/500000)⟩⟩, ⟨.polynomial 4, [6, 74, 79, 76, 60], ⟨148, true, (153241/1000000)⟩⟩, ⟨.polynomial 50, [31, 77, 11, 7, 29], ⟨14, true, (324129/1000000)⟩⟩, ⟨.polynomial 52, [32, 72, 88, 80, 63], ⟨139, true, (5033/40000)⟩⟩, ⟨.polynomial 11, [14, 77, 51, 82, 62], ⟨48, true, (35781/250000)⟩⟩, ⟨.polynomial 96, [88, 51, 81, 43, 5, 89, 67], ⟨267, true, (66959/500000)⟩⟩, ⟨.polynomial 92, [79, 89, 36, 87, 84, 86, 43], ⟨345, true, (33069/250000)⟩⟩]
def state88 : List Endpoint := [⟨345, true, (33069/250000)⟩, ⟨267, true, (66959/500000)⟩, ⟨48, true, (35781/250000)⟩, ⟨139, true, (5033/40000)⟩, ⟨14, true, (324129/1000000)⟩, ⟨148, true, (153241/1000000)⟩, ⟨36, true, (79593/500000)⟩, ⟨237, true, (137263/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨345, true, (33069/250000)⟩, ⟨267, true, (66959/500000)⟩, ⟨48, true, (35781/250000)⟩, ⟨139, true, (5033/40000)⟩, ⟨14, true, (324129/1000000)⟩, ⟨148, true, (153241/1000000)⟩, ⟨36, true, (79593/500000)⟩, ⟨237, true, (137263/1000000)⟩, ⟨389, true, (47893/125000)⟩, ⟨378, true, (182441/500000)⟩, ⟨138, true, (43381/100000)⟩, ⟨347, true, (394817/1000000)⟩, ⟨134, true, (49599/100000)⟩, ⟨128, true, (247347/500000)⟩, ⟨125, true, (207737/500000)⟩, ⟨124, true, (284143/500000)⟩, ⟨15, true, (181829/500000)⟩, ⟨38, true, (15359/40000)⟩, ⟨34, true, (106289/250000)⟩, ⟨137, true, (55109/250000)⟩, ⟨347, false, (108607/200000)⟩, ⟨37, true, (202513/500000)⟩, ⟨17, true, (88829/500000)⟩, ⟨378, false, (280289/500000)⟩, ⟨478, true, (108283/1000000)⟩, ⟨467, true, (191159/1000000)⟩, ⟨146, true, (32093/125000)⟩, ⟨368, true, (33039/250000)⟩, ⟨135, false, (869171/1000000)⟩, ⟨13, true, (45409/125000)⟩, ⟨258, true, (86723/250000)⟩, ⟨24, true, (429013/1000000)⟩, ⟨568, true, (75403/500000)⟩, ⟨46, true, (155679/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 29, 31, 32, 33, 34, 36, 40, 46, 48, 55, 60, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 100, [24, 58, 9, 56, 55, 1, 20], ⟨268, true, (3249/31250)⟩⟩, ⟨.polynomial 56, [32, 54, 57, 22, 34, 8, 21], ⟨26, true, (45547/250000)⟩⟩, ⟨.polynomial 57, [51, 23, 61, 13, 4, 55, 25], ⟨46, true, (78219/500000)⟩⟩, ⟨.polynomial 98, [61, 53, 56, 18, 10, 29, 37], ⟨267, true, (4193/31250)⟩⟩, ⟨.polynomial 76, [68, 53, 61, 1, 21, 60, 46], ⟨346, true, (22191/200000)⟩⟩, ⟨.polynomial 15, [67, 55, 21, 16, 34, 56, 33], ⟨47, true, (260733/1000000)⟩⟩, ⟨.polynomial 17, [15, 53, 50, 60, 14, 54, 41], ⟨379, true, (8963/62500)⟩⟩, ⟨.polynomial 87, [25, 55, 19, 68, 36, 58, 46], ⟨357, true, (31727/200000)⟩⟩]
def state89 : List Endpoint := [⟨357, true, (31727/200000)⟩, ⟨379, true, (8963/62500)⟩, ⟨47, true, (260733/1000000)⟩, ⟨346, true, (22191/200000)⟩, ⟨267, true, (4193/31250)⟩, ⟨46, true, (78219/500000)⟩, ⟨26, true, (45547/250000)⟩, ⟨268, true, (3249/31250)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 99, [13, 0, 18, 59, 63, 56, 42], ⟨578, true, (25417/250000)⟩⟩, ⟨.polynomial 62, [63, 68, 25, 36, 38, 41, 50], ⟨168, true, (34707/200000)⟩⟩, ⟨.polynomial 77, [60, 37, 29, 59, 21, 0, 44], ⟨678, true, (140507/1000000)⟩⟩, ⟨.polynomial 21, [65, 55, 58, 20, 14, 2, 48], ⟨178, true, (127473/1000000)⟩⟩, ⟨.polynomial 22, [74, 57, 28, 5, 41, 58, 40], ⟨79, true, (19443/125000)⟩⟩, ⟨.polynomial 64, [27, 57, 26, 59, 43, 58, 48], ⟨279, true, (35273/250000)⟩⟩, ⟨.polynomial 89, [12, 73, 13], ⟨28, true, (94789/250000)⟩⟩, ⟨.polynomial 68, [21, 74, 42], ⟨38, true, (192171/500000)⟩⟩]
def state90 : List Endpoint := [⟨38, true, (192171/500000)⟩, ⟨28, true, (94789/250000)⟩, ⟨279, true, (35273/250000)⟩, ⟨79, true, (19443/125000)⟩, ⟨178, true, (127473/1000000)⟩, ⟨678, true, (140507/1000000)⟩, ⟨168, true, (34707/200000)⟩, ⟨578, true, (25417/250000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 23, [77, 3, 62], ⟨59, true, (42693/125000)⟩⟩, ⟨.polynomial 97, [73, 13, 42], ⟨247, true, (83667/200000)⟩⟩, ⟨.polynomial 78, [13, 71, 43], ⟨347, true, (197557/500000)⟩⟩, ⟨.polynomial 27, [11, 12, 65], ⟨359, true, (395043/1000000)⟩⟩, ⟨.polynomial 29, [68, 11, 8], ⟨158, true, (322141/1000000)⟩⟩, ⟨.polynomial 82, [12, 67, 65], ⟨589, true, (71917/250000)⟩⟩, ⟨.polynomial 31, [38], ⟨13, true, (181829/500000)⟩⟩, ⟨.polynomial 94, [23], ⟨135, false, (216931/250000)⟩⟩]
def state91 : List Endpoint := [⟨135, false, (216931/250000)⟩, ⟨13, true, (181829/500000)⟩, ⟨589, true, (71917/250000)⟩, ⟨158, true, (322141/1000000)⟩, ⟨359, true, (395043/1000000)⟩, ⟨347, true, (197557/500000)⟩, ⟨247, true, (83667/200000)⟩, ⟨59, true, (42693/125000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨135, false, (216931/250000)⟩, ⟨13, true, (181829/500000)⟩, ⟨589, true, (71917/250000)⟩, ⟨158, true, (322141/1000000)⟩, ⟨359, true, (395043/1000000)⟩, ⟨347, true, (197557/500000)⟩, ⟨247, true, (83667/200000)⟩, ⟨59, true, (42693/125000)⟩, ⟨38, true, (192171/500000)⟩, ⟨28, true, (94789/250000)⟩, ⟨279, true, (35273/250000)⟩, ⟨79, true, (19443/125000)⟩, ⟨178, true, (127473/1000000)⟩, ⟨678, true, (140507/1000000)⟩, ⟨357, true, (31727/200000)⟩, ⟨379, true, (8963/62500)⟩, ⟨47, true, (260733/1000000)⟩, ⟨346, true, (22191/200000)⟩, ⟨46, true, (78219/500000)⟩, ⟨26, true, (45547/250000)⟩, ⟨268, true, (3249/31250)⟩, ⟨48, true, (35781/250000)⟩, ⟨14, true, (324129/1000000)⟩, ⟨36, true, (79593/500000)⟩, ⟨15, true, (181829/500000)⟩, ⟨137, true, (55109/250000)⟩, ⟨347, false, (108607/200000)⟩, ⟨37, true, (202513/500000)⟩, ⟨17, true, (88829/500000)⟩, ⟨478, true, (108283/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 23, 26, 28, 30, 40, 43, 44, 45, 46, 48, 58, 60, 61, 62, 64, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [36, 47, 18, 19, 8, 48, 46], ⟨368, true, (132267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [36, 21, 51, 20, 17, 7, 30], ⟨467, true, (192449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [36, 1, 52, 25, 36], ⟨36, false, (84329/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [37, 2, 53, 26, 27, 48, 6], ⟨156, true, (5722/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [38, 3, 54, 27, 11, 8, 6], ⟨569, true, (79521/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [39, 4, 55, 28, 33, 30, 17], ⟨167, true, (154639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [40, 5, 56, 29, 17, 21, 43], ⟨679, true, (116037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [33, 5, 51, 24, 8, 29, 35], ⟨16, true, (13433/50000)⟩⟩]
def state92 : List Endpoint := [⟨16, true, (13433/50000)⟩, ⟨679, true, (116037/1000000)⟩, ⟨167, true, (154639/1000000)⟩, ⟨569, true, (79521/250000)⟩, ⟨156, true, (5722/15625)⟩, ⟨36, false, (84329/250000)⟩, ⟨467, true, (192449/1000000)⟩, ⟨368, true, (132267/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [34, 6, 52, 25, 38, 50], ⟨146, false, (431203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [9, 49, 34, 23, 42, 40], ⟨378, false, (560243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 48, 25, 24, 11, 34, 61], ⟨17, true, (7119/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [1, 24, 10, 55, 38, 19], ⟨36, true, (79711/500000)⟩⟩]
def state93 : List Endpoint := [⟨36, true, (79711/500000)⟩, ⟨17, true, (7119/40000)⟩, ⟨378, false, (560243/1000000)⟩, ⟨146, false, (431203/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-192171/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-181829/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-35781/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-79521/250000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-13433/50000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-5722/15625),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-7119/40000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-197557/500000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-8963/62500),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-19443/125000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation30
def factor30 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,6,7,1,0) true (125417601/100000000)
end CoordinateRelation31
def factor31 : Polynomial := [((-91686001/100000000),[2, 5]), ((91686001/100000000),[0, 2]), ((-125417601/100000000),[0, 6]), ((125417601/100000000),[5, 6])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-94789/250000),[])]
def factor34 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor37 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-22191/200000),[])]
def factor38 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-116037/1000000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-35273/250000),[])]
def factor40 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-42693/125000),[])]
def factor43 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((721/1000),[])]
def factor44 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-132267/1000000),[])]
def factor45 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((431203/1000000),[])]
def factor46 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-79711/500000),[])]
def factor48 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-3249/31250),[])]
def factor49 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (192171/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((192171/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (181829/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((181829/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (35781/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((35781/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (79521/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((79521/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (13433/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((13433/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (5722/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((5722/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (7119/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((7119/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (197557/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((197557/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (8963/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((8963/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (19443/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((19443/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation30.terms (by simpa [CoordinateRelation30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 6 7 1 0 true (3049/10000) (983/2500) (2109/5000) (125417601/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,6,7) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨367, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,7,1) true (983/2500) (154639/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨167, true, (154639/1000000)⟩) (by decide +kernel)))
      (square_floor hs (7,1,0) true (2109/5000) (7119/40000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨17, true, (7119/40000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨36, false, (84329/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,6)) ≤ (((84329/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,1)) :=
      Bracket.read_sound (b := (0,3,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (94789/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((94789/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (22191/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((22191/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (116037/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((116037/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (35273/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((35273/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨59, true, (42693/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((42693/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (132267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((132267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, false, (431203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((431203/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (79711/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((79711/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (3249/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((3249/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((46227/200000),(38587/100000)), ((150233/1000000),(20217/40000)), ((613253/1000000),(767767/1000000)), ((285679/500000),(4701/6250)), ((613253/1000000),(767767/1000000)), ((678563/1000000),(212543/250000)), ((261321/500000),(344853/500000)), ((205497/1000000),(77387/200000)), ((355029/1000000),(518639/1000000)), ((723669/1000000),(418089/500000)), ((873351/1000000),1), ((351701/1000000),(229661/500000)), ((150233/1000000),(145649/500000)), ((106393/125000),1)]

def box0 : Box := [((31/251),(230797/500000)), ((31/251),(31657/55000)), ((529671/1000000),(418207/500000)), ((505721/1000000),(220/251)), ((529671/1000000),(220/251)), ((269203/500000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((400521/500000),1), ((76997/250000),(31657/55000)), ((31/251),(227813/500000)), ((709553/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(76997/250000)⟩, ⟨1,0,false,(230797/500000)⟩, ⟨1,5,true,(269203/500000)⟩, ⟨2,3,true,(446663/1000000)⟩, ⟨3,2,false,(418207/500000)⟩, ⟨3,3,true,(505721/1000000)⟩, ⟨3,10,true,(400521/500000)⟩, ⟨4,13,true,(709553/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(230797/500000)), ((31/251),(31657/55000)), ((529671/1000000),(418207/500000)), ((505721/1000000),(220/251)), ((529671/1000000),(220/251)), ((269203/500000),(220/251)), ((356791/1000000),(418207/500000)), ((130451/1000000),(576543/1000000)), ((118179/500000),(563537/1000000)), ((34259/62500),(853933/1000000)), ((400521/500000),1), ((76997/250000),(31657/55000)), ((31/251),(227813/500000)), ((709553/1000000),1)]
def cutGroup1 : List Cut := [⟨5,7,true,(130451/1000000)⟩, ⟨6,6,false,(418207/500000)⟩, ⟨7,7,false,(577571/1000000)⟩, ⟨8,6,true,(356791/1000000)⟩, ⟨9,7,false,(576543/1000000)⟩, ⟨10,8,true,(118179/500000)⟩, ⟨11,8,false,(563537/1000000)⟩, ⟨12,9,false,(853933/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((130451/1000000),(230797/500000)), ((31/251),(31657/55000)), ((529671/1000000),(418207/500000)), ((505721/1000000),(220/251)), ((529671/1000000),(418207/500000)), ((269203/500000),(220/251)), ((93733/250000),(397027/500000)), ((130451/1000000),(239723/500000)), ((246433/1000000),(563537/1000000)), ((306493/500000),(853933/1000000)), ((400521/500000),1), ((76997/250000),(31657/55000)), ((31/251),(55217/125000)), ((709553/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(93733/250000)⟩, ⟨14,12,false,(55217/125000)⟩, ⟨15,9,true,(306493/500000)⟩, ⟨16,7,false,(239723/500000)⟩, ⟨17,6,false,(397027/500000)⟩, ⟨18,8,true,(246433/1000000)⟩, ⟨19,4,false,(418207/500000)⟩, ⟨20,0,true,(130451/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((130451/1000000),(11089/25000)), ((125829/1000000),(111049/200000)), ((529671/1000000),(418207/500000)), ((505721/1000000),(418207/500000)), ((133809/250000),(418207/500000)), ((269203/500000),(869549/1000000)), ((93733/250000),(397027/500000)), ((130451/1000000),(239723/500000)), ((246433/1000000),(563537/1000000)), ((306493/500000),(853933/1000000)), ((400521/500000),1), ((76997/250000),(31657/55000)), ((125829/1000000),(55217/125000)), ((709553/1000000),1)]
def cutGroup3 : List Cut := [⟨21,3,false,(869549/1000000)⟩, ⟨22,5,false,(869549/1000000)⟩, ⟨23,12,true,(125829/1000000)⟩, ⟨24,1,true,(125829/1000000)⟩, ⟨25,3,false,(418207/500000)⟩, ⟨26,1,false,(111049/200000)⟩, ⟨27,0,false,(11089/25000)⟩, ⟨27,4,true,(133809/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((80551/500000),(11089/25000)), ((131273/1000000),(111049/200000)), ((133809/250000),(418207/500000)), ((505721/1000000),(418207/500000)), ((133809/250000),(418207/500000)), ((269203/500000),(869549/1000000)), ((391281/1000000),(397027/500000)), ((130451/1000000),(239723/500000)), ((246433/1000000),(563537/1000000)), ((306493/500000),(853933/1000000)), ((400521/500000),1), ((8323/25000),(276909/500000)), ((125829/1000000),(407617/1000000)), ((709553/1000000),1)]
def cutGroup4 : List Cut := [⟨28,12,false,(407617/1000000)⟩, ⟨29,11,false,(276909/500000)⟩, ⟨30,2,true,(133809/250000)⟩, ⟨31,6,true,(391281/1000000)⟩, ⟨32,0,true,(65439/500000)⟩, ⟨33,0,true,(80551/500000)⟩, ⟨34,1,true,(131273/1000000)⟩, ⟨0,11,true,(8323/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((80551/500000),(434767/1000000)), ((131273/1000000),(111049/200000)), ((133809/250000),(815291/1000000)), ((533021/1000000),(829643/1000000)), ((133809/250000),(418207/500000)), ((148971/250000),(54257/62500)), ((391281/1000000),(397027/500000)), ((130451/1000000),(239723/500000)), ((246433/1000000),(563537/1000000)), ((306493/500000),(853933/1000000)), ((103927/125000),1), ((8323/25000),(276909/500000)), ((131273/1000000),(407617/1000000)), ((709553/1000000),1)]
def cutGroup5 : List Cut := [⟨1,0,false,(434767/1000000)⟩, ⟨1,5,true,(148971/250000)⟩, ⟨35,12,true,(131273/1000000)⟩, ⟨3,2,false,(815291/1000000)⟩, ⟨3,3,true,(533021/1000000)⟩, ⟨3,10,true,(103927/125000)⟩, ⟨36,3,false,(829643/1000000)⟩, ⟨4,5,false,(54257/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((80551/500000),(434767/1000000)), ((131273/1000000),(111049/200000)), ((133809/250000),(815291/1000000)), ((533021/1000000),(829643/1000000)), ((133809/250000),(418207/500000)), ((148971/250000),(54257/62500)), ((465207/1000000),(98537/125000)), ((135961/1000000),(239723/500000)), ((251729/1000000),(107709/200000)), ((306493/500000),(841843/1000000)), ((103927/125000),1), ((8323/25000),(276909/500000)), ((131273/1000000),(399403/1000000)), ((770497/1000000),1)]
def cutGroup6 : List Cut := [⟨4,13,true,(770497/1000000)⟩, ⟨5,7,true,(135961/1000000)⟩, ⟨37,6,false,(98537/125000)⟩, ⟨10,8,true,(251729/1000000)⟩, ⟨11,8,false,(107709/200000)⟩, ⟨12,9,false,(841843/1000000)⟩, ⟨13,6,true,(465207/1000000)⟩, ⟨38,12,false,(399403/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((80551/500000),(434767/1000000)), ((131273/1000000),(111049/200000)), ((133809/250000),(815291/1000000)), ((533021/1000000),(829643/1000000)), ((133809/250000),(815291/1000000)), ((148971/250000),(54257/62500)), ((465207/1000000),(744391/1000000)), ((135961/1000000),(435787/1000000)), ((54473/200000),(107709/200000)), ((655029/1000000),(841843/1000000)), ((103927/125000),1), ((8323/25000),(276909/500000)), ((131273/1000000),(7833/20000)), ((770497/1000000),1)]
def cutGroup7 : List Cut := [⟨14,8,true,(127029/500000)⟩, ⟨14,12,false,(7833/20000)⟩, ⟨15,9,true,(655029/1000000)⟩, ⟨16,7,false,(435787/1000000)⟩, ⟨17,6,false,(744391/1000000)⟩, ⟨18,8,true,(52541/200000)⟩, ⟨39,8,true,(54473/200000)⟩, ⟨19,4,false,(815291/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((80551/500000),(212671/500000)), ((33099/250000),(135577/250000)), ((133809/250000),(812773/1000000)), ((533021/1000000),(812773/1000000)), ((133809/250000),(812773/1000000)), ((148971/250000),(863537/1000000)), ((465207/1000000),(744391/1000000)), ((135961/1000000),(435787/1000000)), ((54473/200000),(107709/200000)), ((655029/1000000),(841843/1000000)), ((103927/125000),1), ((8323/25000),(276909/500000)), ((33099/250000),(7833/20000)), ((770497/1000000),1)]
def cutGroup8 : List Cut := [⟨40,2,false,(812773/1000000)⟩, ⟨41,4,false,(812773/1000000)⟩, ⟨22,5,false,(863537/1000000)⟩, ⟨23,12,true,(33099/250000)⟩, ⟨24,1,true,(33099/250000)⟩, ⟨25,3,false,(812773/1000000)⟩, ⟨26,1,false,(135577/250000)⟩, ⟨27,0,false,(212671/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((46227/200000),(212671/500000)), ((73529/500000),(135577/250000)), ((278381/500000),(812773/1000000)), ((533021/1000000),(812773/1000000)), ((278381/500000),(812773/1000000)), ((148971/250000),(863537/1000000)), ((465207/1000000),(744391/1000000)), ((135961/1000000),(435787/1000000)), ((54473/200000),(107709/200000)), ((655029/1000000),(841843/1000000)), ((103927/125000),1), ((351701/1000000),(504081/1000000)), ((33099/250000),(5547/15625)), ((770497/1000000),1)]
def cutGroup9 : List Cut := [⟨27,4,true,(278381/500000)⟩, ⟨28,12,false,(96401/250000)⟩, ⟨29,11,false,(504081/1000000)⟩, ⟨29,12,false,(5547/15625)⟩, ⟨30,2,true,(278381/500000)⟩, ⟨33,0,true,(46227/200000)⟩, ⟨34,1,true,(73529/500000)⟩, ⟨0,11,true,(351701/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((46227/200000),(416109/1000000)), ((73529/500000),(135577/250000)), ((287521/500000),(798297/1000000)), ((285273/500000),(812773/1000000)), ((288307/500000),(812773/1000000)), ((678563/1000000),(863537/1000000)), ((465207/1000000),(744391/1000000)), ((135961/1000000),(435787/1000000)), ((54473/200000),(107709/200000)), ((655029/1000000),(841843/1000000)), ((103927/125000),1), ((351701/1000000),(504081/1000000)), ((73529/500000),(5547/15625)), ((776599/1000000),1)]
def cutGroup10 : List Cut := [⟨1,0,false,(416109/1000000)⟩, ⟨1,2,true,(287521/500000)⟩, ⟨1,5,true,(678563/1000000)⟩, ⟨42,4,true,(288307/500000)⟩, ⟨42,13,true,(776599/1000000)⟩, ⟨35,12,true,(73529/500000)⟩, ⟨3,2,false,(798297/1000000)⟩, ⟨3,3,true,(285273/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((46227/200000),(416109/1000000)), ((73529/500000),(135577/250000)), ((287521/500000),(798297/1000000)), ((285273/500000),(4701/6250)), ((288307/500000),(812773/1000000)), ((678563/1000000),(860301/1000000)), ((465207/1000000),(725523/1000000)), ((35701/250000),(435787/1000000)), ((141437/500000),(107709/200000)), ((655029/1000000),(841843/1000000)), ((873351/1000000),1), ((351701/1000000),(504081/1000000)), ((73529/500000),(5547/15625)), ((106393/125000),1)]
def cutGroup11 : List Cut := [⟨3,10,true,(873351/1000000)⟩, ⟨36,3,false,(376181/500000)⟩, ⟨43,3,false,(4701/6250)⟩, ⟨4,5,false,(860301/1000000)⟩, ⟨4,13,true,(106393/125000)⟩, ⟨5,7,true,(35701/250000)⟩, ⟨44,6,false,(725523/1000000)⟩, ⟨10,8,true,(141437/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((46227/200000),(416109/1000000)), ((73529/500000),(135577/250000)), ((287521/500000),(798297/1000000)), ((285273/500000),(4701/6250)), ((288307/500000),(812773/1000000)), ((678563/1000000),(860301/1000000)), ((261321/500000),(725523/1000000)), ((168991/1000000),(435787/1000000)), ((323071/1000000),(131341/250000)), ((357407/500000),(418089/500000)), ((873351/1000000),1), ((351701/1000000),(504081/1000000)), ((73529/500000),(352971/1000000)), ((106393/125000),1)]
def cutGroup12 : List Cut := [⟨11,8,false,(131341/250000)⟩, ⟨12,9,false,(418089/500000)⟩, ⟨13,6,true,(261321/500000)⟩, ⟨38,8,true,(39851/125000)⟩, ⟨14,8,true,(323071/1000000)⟩, ⟨14,12,false,(352971/1000000)⟩, ⟨45,7,true,(168991/1000000)⟩, ⟨15,9,true,(357407/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((46227/200000),(416109/1000000)), ((73529/500000),(135577/250000)), ((287521/500000),(798297/1000000)), ((285273/500000),(4701/6250)), ((288307/500000),(812773/1000000)), ((678563/1000000),(860301/1000000)), ((261321/500000),(344853/500000)), ((205497/1000000),(77387/200000)), ((355029/1000000),(518639/1000000)), ((723669/1000000),(418089/500000)), ((873351/1000000),1), ((351701/1000000),(504081/1000000)), ((73529/500000),(352971/1000000)), ((106393/125000),1)]
def cutGroup13 : List Cut := [⟨46,8,false,(518639/1000000)⟩, ⟨16,7,false,(77387/200000)⟩, ⟨17,6,false,(344853/500000)⟩, ⟨17,7,true,(85437/500000)⟩, ⟨47,7,true,(97131/500000)⟩, ⟨48,7,true,(205497/1000000)⟩, ⟨49,8,true,(355029/1000000)⟩, ⟨49,9,true,(723669/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((46227/200000),(416109/1000000)), ((73529/500000),(135577/250000)), ((288307/500000),(767767/1000000)), ((285679/500000),(4701/6250)), ((288307/500000),(767767/1000000)), ((678563/1000000),(212543/250000)), ((261321/500000),(344853/500000)), ((205497/1000000),(77387/200000)), ((355029/1000000),(518639/1000000)), ((723669/1000000),(418089/500000)), ((873351/1000000),1), ((351701/1000000),(504081/1000000)), ((150233/1000000),(157861/500000)), ((106393/125000),1)]
def cutGroup14 : List Cut := [⟨49,12,false,(157861/500000)⟩, ⟨19,2,true,(288307/500000)⟩, ⟨19,4,false,(798297/1000000)⟩, ⟨40,2,false,(767767/1000000)⟩, ⟨40,3,true,(285679/500000)⟩, ⟨41,4,false,(767767/1000000)⟩, ⟨22,5,false,(212543/250000)⟩, ⟨23,12,true,(150233/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨24,1,true,(150233/1000000)⟩, ⟨26,1,false,(20217/40000)⟩, ⟨27,0,false,(38587/100000)⟩, ⟨27,4,true,(613253/1000000)⟩, ⟨29,11,false,(229661/500000)⟩, ⟨29,12,false,(145649/500000)⟩, ⟨30,2,true,(613253/1000000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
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
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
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
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  exact coordinate_bounds p hbox hs hstate93


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-63187431449/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-344151290377/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-14782672069/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-121430750769/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-256922022621/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-17005971581/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-337849778163/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((1666638981/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-28886535099/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-237897936213/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-58656602367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-130093579793/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4561071963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((76453/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-47307/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21751686603/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((45178614097/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-3656865357/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-245201693/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,7,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-66241870123/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  let tb21 := (Bracket.fact (6,8,2) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht20 (by rfl)
  have hf21 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb22 := (Bracket.fact (8,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  have hm := p.domain.triangle_checked (t := (3,5,9)) (sg := true)
    (ps := [6, 7]) hs (by decide +kernel)
  have hcap := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
      [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((308767/500000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ,sgArea,Bracket.eval,
    vertices,sixConfig,nConfig,sarea] at hm hcap
  nlinarith only [hm,hcap]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmppm
