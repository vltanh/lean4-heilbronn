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

/-! The scalar contradiction of the CR/FS route Rpmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmpmm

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: tb14
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (2828278498219/5500000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨239, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (690175889/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (10825938800473/62750000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,1,9) false (2828278498219/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((2828278498219/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (279116055909/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-279116055909/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,9) true (10825938800473/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-10825938800473/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 1 2 7 8 9
def clause : Clause := [[(-1,[278, 159]), (-1,[789, 125]), (-1,[289, 157]), (1,[279, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (1857769/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 2 4 5 8
def clause : Clause := [[(-1,[245, 138]), (-1,[458, 123]), (1,[258, 134]), (-1,[248, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 0 2 1 8
def clause : Clause := [[(-1,[12, 578]), (-1,[128, 57]), (1,[18, 257]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 6 8 0 3 5 9
def clause : Clause := [[(1,[35, 689]), (-1,[359, 68]), (-1,[59, 368]), (-1,[39, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    signed_clause hs C22.terms (by simpa [C22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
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
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 78, 84, 81, 25], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 1, [85, 77, 83, 79, 26], ⟨18, true, (142343/1000000)⟩⟩, ⟨.polynomial 2, [88, 58, 83, 72, 25], ⟨235, true, (6023/31250)⟩⟩, ⟨.polynomial 3, [69, 44, 67, 46, 19], ⟨148, true, (87497/500000)⟩⟩, ⟨.polynomial 4, [85, 47, 82, 60, 11], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 5, [86, 41, 82, 56, 25], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 6, [90, 49, 84, 72, 20], ⟨14, true, (18427/100000)⟩⟩, ⟨.polynomial 7, [73, 43, 69, 47, 9], ⟨127, true, (65249/500000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (65249/500000)⟩, ⟨14, true, (18427/100000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (87497/500000)⟩, ⟨235, true, (6023/31250)⟩, ⟨18, true, (142343/1000000)⟩, ⟨13, true, (54497/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 44, 59, 48, 10], ⟨137, true, (7943/50000)⟩⟩, ⟨.polynomial 9, [73, 41, 66, 50, 22], ⟨489, true, (125601/1000000)⟩⟩, ⟨.polynomial 10, [76, 81, 6, 93, 74, 84, 21], ⟨46, true, (50711/500000)⟩⟩, ⟨.polynomial 11, [67, 83, 54, 90, 66, 86, 18], ⟨49, true, (10327/50000)⟩⟩, ⟨.polynomial 12, [93, 52, 90, 65, 11, 54, 19], ⟨47, true, (78287/500000)⟩⟩, ⟨.polynomial 13, [71, 48, 40, 75, 70, 49, 14], ⟨279, true, (99807/1000000)⟩⟩, ⟨.polynomial 14, [59, 49, 41, 65, 58, 50, 15], ⟨379, true, (763/6250)⟩⟩, ⟨.polynomial 15, [81, 86, 8, 74, 99, 53, 41], ⟨168, true, (3111/31250)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (3111/31250)⟩, ⟨379, true, (763/6250)⟩, ⟨279, true, (99807/1000000)⟩, ⟨47, true, (78287/500000)⟩, ⟨49, true, (10327/50000)⟩, ⟨46, true, (50711/500000)⟩, ⟨489, true, (125601/1000000)⟩, ⟨137, true, (7943/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 0, 59, 63, 67, 54, 24], ⟨568, true, (99831/1000000)⟩⟩, ⟨.polynomial 17, [98, 47, 95, 2, 16, 50, 24], ⟨79, true, (1666/15625)⟩⟩, ⟨.polynomial 18, [98, 7, 72], ⟨34, true, (143711/500000)⟩⟩, ⟨.polynomial 19, [96, 1, 52], ⟨59, true, (18289/62500)⟩⟩, ⟨.polynomial 20, [14, 5, 53], ⟨359, true, (364353/1000000)⟩⟩, ⟨.polynomial 21, [71, 68, 5], ⟨138, true, (17847/62500)⟩⟩, ⟨.polynomial 22, [92], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 23, [101], ⟨13, true, (279/1000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (17847/62500)⟩, ⟨359, true, (364353/1000000)⟩, ⟨59, true, (18289/62500)⟩, ⟨34, true, (143711/500000)⟩, ⟨79, true, (1666/15625)⟩, ⟨568, true, (99831/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [67], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [49, 84, 96, 108, 20, 92, 66], ⟨456, true, (124983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [50, 85, 97, 109, 14, 89, 16], ⟨469, true, (172169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 74, 98, 107, 14, 80, 64], ⟨467, true, (8391/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [48, 64, 101, 105, 99, 11, 12], ⟨678, true, (18977/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [43, 65, 21, 90, 46, 38, 4], ⟨347, false, (337633/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [44, 66, 22, 91, 94, 71, 26], ⟨478, true, (61347/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 3, 79, 85, 8, 97, 23], ⟨126, true, (205589/1000000)⟩⟩]
def state3 : List Endpoint := [⟨126, true, (205589/1000000)⟩, ⟨478, true, (61347/500000)⟩, ⟨347, false, (337633/500000)⟩, ⟨678, true, (18977/200000)⟩, ⟨467, true, (8391/62500)⟩, ⟨469, true, (172169/1000000)⟩, ⟨456, true, (124983/1000000)⟩, ⟨134, false, (721/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 68, 23, 26, 118, 117, 116], ⟨27, true, (5381/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 66, 18, 27, 9, 111, 105], ⟨17, true, (9133/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [39, 67, 19, 28, 11, 96, 94], ⟨127, true, (38649/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [40, 68, 20, 29, 41, 38], ⟨378, false, (113833/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [0, 7, 83, 84, 122, 3, 118], ⟨26, true, (6289/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [1, 8, 84, 85, 13, 3, 35], ⟨16, true, (165743/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [2, 9, 85, 86, 106, 24, 95], ⟨269, true, (15563/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [41, 75, 79, 81, 20, 120, 15], ⟨37, true, (321659/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (321659/1000000)⟩, ⟨269, true, (15563/125000)⟩, ⟨16, true, (165743/1000000)⟩, ⟨26, true, (6289/50000)⟩, ⟨378, false, (113833/200000)⟩, ⟨127, true, (38649/250000)⟩, ⟨17, true, (9133/62500)⟩, ⟨27, true, (5381/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (321659/1000000)⟩, ⟨269, true, (15563/125000)⟩, ⟨16, true, (165743/1000000)⟩, ⟨26, true, (6289/50000)⟩, ⟨127, true, (38649/250000)⟩, ⟨17, true, (9133/62500)⟩, ⟨126, true, (205589/1000000)⟩, ⟨478, true, (61347/500000)⟩, ⟨467, true, (8391/62500)⟩, ⟨469, true, (172169/1000000)⟩, ⟨456, true, (124983/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (17847/62500)⟩, ⟨359, true, (364353/1000000)⟩, ⟨59, true, (18289/62500)⟩, ⟨34, true, (143711/500000)⟩, ⟨568, true, (99831/1000000)⟩, ⟨168, true, (3111/31250)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨235, true, (6023/31250)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (2828278498219/5500000000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 94, 95, 96, 99, 100, 101, 103, 104, 105, 106, 109, 110, 111, 112, 117, 121, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [25, 53, 56, 58, 78, 22, 13], ⟨237, true, (110571/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [26, 54, 57, 59, 32, 12], ⟨347, false, (112203/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [27, 55, 58, 60, 56, 20, 21], ⟨678, true, (95203/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [26, 47, 53, 54, 68, 17, 67], ⟨137, true, (176749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, true⟩, [27, 48, 54, 55, 33, 30], ⟨378, false, (568923/1000000)⟩⟩, ⟨.polynomial 25, [17, 43], ⟨39, true, (56869/250000)⟩⟩, ⟨.polynomial 26, [19, 38], ⟨239, true, (201431/1000000)⟩⟩, ⟨.polynomial 27, [10, 86, 77], ⟨28, true, (15589/50000)⟩⟩]
def state5 : List Endpoint := [⟨28, true, (15589/50000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨39, true, (56869/250000)⟩, ⟨378, false, (568923/1000000)⟩, ⟨137, true, (176749/1000000)⟩, ⟨678, true, (95203/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨237, true, (110571/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [89, 13, 61], ⟨15, true, (10379/31250)⟩⟩, ⟨.polynomial 29, [81, 13, 62], ⟨125, true, (85149/250000)⟩⟩, ⟨.polynomial 30, [16, 80, 29], ⟨128, true, (398141/1000000)⟩⟩, ⟨.polynomial 31, [81, 12, 56], ⟨289, true, (38813/125000)⟩⟩, ⟨.polynomial 32, [79, 75, 20], ⟨347, true, (5004/15625)⟩⟩, ⟨.polynomial 33, [80, 74, 22], ⟨349, true, (358169/1000000)⟩⟩, ⟨.polynomial 34, [77, 76, 11], ⟨378, true, (281203/1000000)⟩⟩, ⟨.polynomial 35, [32, 78, 15, 82, 13], ⟨36, true, (100967/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (100967/1000000)⟩, ⟨378, true, (281203/1000000)⟩, ⟨349, true, (358169/1000000)⟩, ⟨347, true, (5004/15625)⟩, ⟨289, true, (38813/125000)⟩, ⟨128, true, (398141/1000000)⟩, ⟨125, true, (85149/250000)⟩, ⟨15, true, (10379/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [94, 81, 29, 85, 27], ⟨235, true, (50551/200000)⟩⟩, ⟨.polynomial 37, [85, 80, 84, 13, 15], ⟨136, true, (101437/1000000)⟩⟩, ⟨.polynomial 38, [96, 77, 94, 87, 29], ⟨245, true, (18699/100000)⟩⟩, ⟨.polynomial 4, [101, 78, 10, 88, 49], ⟨45, true, (215401/1000000)⟩⟩, ⟨.polynomial 39, [32, 79, 11, 88, 50], ⟨14, true, (50741/200000)⟩⟩, ⟨.polynomial 40, [33, 73, 101, 86, 61], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 9, [96, 71, 10, 79, 57], ⟨489, true, (64573/500000)⟩⟩, ⟨.polynomial 10, [99, 102, 44, 26, 97, 25, 56], ⟨46, true, (132437/1000000)⟩⟩]
def state7 : List Endpoint := [⟨46, true, (132437/1000000)⟩, ⟨489, true, (64573/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (50741/200000)⟩, ⟨45, true, (215401/1000000)⟩, ⟨245, true, (18699/100000)⟩, ⟨136, true, (101437/1000000)⟩, ⟨235, true, (50551/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [5, 6, 34, 37, 99, 89, 35], ⟨256, true, (8937/62500)⟩⟩, ⟨.polynomial 42, [6, 39, 82, 38, 99, 90, 36], ⟨258, true, (315007/1000000)⟩⟩, ⟨.polynomial 43, [96, 26, 105, 25, 18, 89, 21], ⟨26, true, (27939/200000)⟩⟩, ⟨.polynomial 12, [109, 83, 18, 14, 39, 85, 57], ⟨47, true, (207157/1000000)⟩⟩, ⟨.polynomial 44, [45, 80, 14, 19, 22, 87, 58], ⟨49, true, (1909/8000)⟩⟩, ⟨.polynomial 14, [14, 81, 73, 94, 89, 82, 53], ⟨379, true, (122327/1000000)⟩⟩, ⟨.polynomial 45, [113, 81, 19, 111, 22, 83, 69], ⟨257, true, (99167/1000000)⟩⟩, ⟨.polynomial 46, [96, 110, 22, 93, 43, 49, 73], ⟨168, true, (61609/500000)⟩⟩]
def state8 : List Endpoint := [⟨168, true, (61609/500000)⟩, ⟨257, true, (99167/1000000)⟩, ⟨379, true, (122327/1000000)⟩, ⟨49, true, (1909/8000)⟩, ⟨47, true, (207157/1000000)⟩, ⟨26, true, (27939/200000)⟩, ⟨258, true, (315007/1000000)⟩, ⟨256, true, (8937/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [47, 111, 48, 94, 26, 50, 74], ⟨689, true, (95617/1000000)⟩⟩, ⟨.polynomial 16, [102, 1, 92, 95, 98, 87, 44], ⟨568, true, (25083/200000)⟩⟩, ⟨.polynomial 48, [112, 82, 110, 95, 47, 43, 45], ⟨269, true, (81059/500000)⟩⟩, ⟨.polynomial 49, [100, 79, 87, 20, 13, 86, 63], ⟨178, true, (114223/1000000)⟩⟩, ⟨.polynomial 17, [118, 83, 27, 6, 48, 86, 66], ⟨79, true, (33039/250000)⟩⟩, ⟨.polynomial 50, [27, 81, 26, 87, 11, 84, 61], ⟨279, true, (1848/15625)⟩⟩, ⟨.polynomial 51, [120, 84, 29, 98, 50, 87, 68], ⟨89, true, (25073/100000)⟩⟩, ⟨.polynomial 52, [12, 118, 109], ⟨28, true, (65139/200000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (65139/200000)⟩, ⟨89, true, (25073/100000)⟩, ⟨279, true, (1848/15625)⟩, ⟨79, true, (33039/250000)⟩, ⟨178, true, (114223/1000000)⟩, ⟨269, true, (81059/500000)⟩, ⟨568, true, (25083/200000)⟩, ⟨689, true, (95617/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨28, true, (65139/200000)⟩, ⟨89, true, (25073/100000)⟩, ⟨279, true, (1848/15625)⟩, ⟨79, true, (33039/250000)⟩, ⟨178, true, (114223/1000000)⟩, ⟨269, true, (81059/500000)⟩, ⟨568, true, (25083/200000)⟩, ⟨689, true, (95617/1000000)⟩, ⟨168, true, (61609/500000)⟩, ⟨257, true, (99167/1000000)⟩, ⟨379, true, (122327/1000000)⟩, ⟨49, true, (1909/8000)⟩, ⟨47, true, (207157/1000000)⟩, ⟨26, true, (27939/200000)⟩, ⟨256, true, (8937/62500)⟩, ⟨46, true, (132437/1000000)⟩, ⟨489, true, (64573/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (50741/200000)⟩, ⟨45, true, (215401/1000000)⟩, ⟨245, true, (18699/100000)⟩, ⟨136, true, (101437/1000000)⟩, ⟨235, true, (50551/200000)⟩, ⟨36, true, (100967/1000000)⟩, ⟨349, true, (358169/1000000)⟩, ⟨347, true, (5004/15625)⟩, ⟨15, true, (10379/31250)⟩, ⟨239, true, (201431/1000000)⟩, ⟨378, false, (568923/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨37, true, (321659/1000000)⟩, ⟨127, true, (38649/250000)⟩, ⟨17, true, (9133/62500)⟩, ⟨126, true, (205589/1000000)⟩, ⟨478, true, (61347/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 31, 33, 35, 38, 40, 44, 45, 46, 47, 51, 53, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 18, [23, 15, 76], ⟨34, true, (81601/250000)⟩⟩, ⟨.polynomial 19, [90, 4, 62], ⟨59, true, (79539/250000)⟩⟩, ⟨.polynomial 53, [11, 33, 66], ⟨125, true, (346763/1000000)⟩⟩, ⟨.polynomial 54, [17, 82, 9], ⟨258, true, (361407/1000000)⟩⟩, ⟨.polynomial 55, [37, 83, 12], ⟨128, true, (421807/1000000)⟩⟩, ⟨.polynomial 56, [84, 10, 12], ⟨289, true, (70147/200000)⟩⟩, ⟨.polynomial 20, [43, 16, 67], ⟨359, true, (1823/5000)⟩⟩, ⟨.polynomial 21, [28, 79, 15], ⟨138, true, (63531/200000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (63531/200000)⟩, ⟨359, true, (1823/5000)⟩, ⟨289, true, (70147/200000)⟩, ⟨128, true, (421807/1000000)⟩, ⟨258, true, (361407/1000000)⟩, ⟨125, true, (346763/1000000)⟩, ⟨59, true, (79539/250000)⟩, ⟨34, true, (81601/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [34], ⟨13, true, (10379/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 88, 96, 22, 28, 29, 77], ⟨456, true, (26181/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [67, 89, 97, 23, 28, 94, 48], ⟨146, true, (119471/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [68, 90, 98, 24, 12, 5], ⟨689, true, (105359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 84, 99, 35, 24, 37, 46], ⟨467, true, (33863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [68, 85, 100, 36, 24, 37, 29], ⟨469, true, (185103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [68, 78, 46, 103, 101, 20, 22], ⟨678, true, (20887/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [65, 79, 46, 24, 97, 83, 53], ⟨478, true, (3853/31250)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (3853/31250)⟩, ⟨678, true, (20887/200000)⟩, ⟨469, true, (185103/1000000)⟩, ⟨467, true, (33863/200000)⟩, ⟨689, true, (105359/1000000)⟩, ⟨146, true, (119471/500000)⟩, ⟨456, true, (26181/200000)⟩, ⟨13, true, (10379/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [45, 3, 89, 92, 15, 46], ⟨36, true, (10743/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 4, 90, 93, 8, 35, 49], ⟨16, true, (3439/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [47, 5, 91, 94, 54, 102, 49], ⟨126, true, (242991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [48, 6, 92, 95, 46, 100, 21], ⟨269, true, (43809/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [49, 7, 93, 96, 55, 87], ⟨146, false, (233271/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [64, 82, 31, 58, 12, 47, 109], ⟨17, true, (161381/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [63, 86, 89, 91, 21, 112, 13], ⟨37, true, (180407/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [64, 87, 90, 92, 109, 45, 59], ⟨237, true, (261397/1000000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (261397/1000000)⟩, ⟨37, true, (180407/500000)⟩, ⟨17, true, (161381/1000000)⟩, ⟨146, false, (233271/500000)⟩, ⟨269, true, (43809/250000)⟩, ⟨126, true, (242991/1000000)⟩, ⟨16, true, (3439/15625)⟩, ⟨36, true, (10743/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [63, 82, 85, 86, 21, 19, 104], ⟨127, true, (8527/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [64, 83, 86, 87, 99, 17, 42], ⟨137, true, (39279/200000)⟩⟩, ⟨.polynomial 25, [17, 78], ⟨39, true, (33849/125000)⟩⟩, ⟨.polynomial 57, [10, 42, 103], ⟨34, true, (332867/1000000)⟩⟩, ⟨.polynomial 28, [117, 6, 92], ⟨15, true, (347381/1000000)⟩⟩, ⟨.polynomial 29, [38, 4, 93], ⟨125, true, (362707/1000000)⟩⟩, ⟨.polynomial 30, [11, 109, 38], ⟨128, true, (459209/1000000)⟩⟩, ⟨.polynomial 31, [110, 11, 19], ⟨289, true, (74719/200000)⟩⟩]
def state13 : List Endpoint := [⟨289, true, (74719/200000)⟩, ⟨128, true, (459209/1000000)⟩, ⟨125, true, (362707/1000000)⟩, ⟨15, true, (347381/1000000)⟩, ⟨34, true, (332867/1000000)⟩, ⟨39, true, (33849/125000)⟩, ⟨137, true, (39279/200000)⟩, ⟨127, true, (8527/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨289, true, (74719/200000)⟩, ⟨128, true, (459209/1000000)⟩, ⟨125, true, (362707/1000000)⟩, ⟨15, true, (347381/1000000)⟩, ⟨34, true, (332867/1000000)⟩, ⟨39, true, (33849/125000)⟩, ⟨137, true, (39279/200000)⟩, ⟨127, true, (8527/50000)⟩, ⟨237, true, (261397/1000000)⟩, ⟨37, true, (180407/500000)⟩, ⟨17, true, (161381/1000000)⟩, ⟨146, false, (233271/500000)⟩, ⟨269, true, (43809/250000)⟩, ⟨126, true, (242991/1000000)⟩, ⟨16, true, (3439/15625)⟩, ⟨478, true, (3853/31250)⟩, ⟨678, true, (20887/200000)⟩, ⟨469, true, (185103/1000000)⟩, ⟨467, true, (33863/200000)⟩, ⟨689, true, (105359/1000000)⟩, ⟨146, true, (119471/500000)⟩, ⟨456, true, (26181/200000)⟩, ⟨13, true, (10379/31250)⟩, ⟨359, true, (1823/5000)⟩, ⟨258, true, (361407/1000000)⟩, ⟨59, true, (79539/250000)⟩, ⟨28, true, (65139/200000)⟩, ⟨178, true, (114223/1000000)⟩, ⟨568, true, (25083/200000)⟩, ⟨26, true, (27939/200000)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨378, false, (568923/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 28, 30, 32, 36, 38, 45, 52, 59, 60, 61, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [74, 71, 18], ⟨347, true, (71063/200000)⟩⟩, ⟨.polynomial 33, [75, 70, 18], ⟨349, true, (371103/1000000)⟩⟩, ⟨.polynomial 34, [73, 72, 18], ⟨378, true, (58087/200000)⟩⟩, ⟨.polynomial 58, [73, 72, 22], ⟨389, true, (291359/1000000)⟩⟩, ⟨.polynomial 35, [8, 75, 13, 78, 37], ⟨36, true, (7187/62500)⟩⟩, ⟨.polynomial 37, [80, 76, 79, 11, 38], ⟨136, true, (52347/500000)⟩⟩, ⟨.polynomial 4, [93, 74, 9, 82, 49], ⟨45, true, (4351/20000)⟩⟩, ⟨.polynomial 39, [29, 75, 10, 82, 50], ⟨14, true, (278189/1000000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (278189/1000000)⟩, ⟨45, true, (4351/20000)⟩, ⟨136, true, (52347/500000)⟩, ⟨36, true, (7187/62500)⟩, ⟨389, true, (291359/1000000)⟩, ⟨378, true, (58087/200000)⟩, ⟨349, true, (371103/1000000)⟩, ⟨347, true, (71063/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [30, 69, 93, 80, 60], ⟨139, true, (121437/1000000)⟩⟩, ⟨.polynomial 59, [10, 66, 87, 36, 55], ⟨189, true, (11757/125000)⟩⟩, ⟨.polynomial 9, [89, 68, 10, 76, 57], ⟨489, true, (136247/1000000)⟩⟩, ⟨.polynomial 10, [92, 95, 48, 40, 90, 25, 56], ⟨46, true, (30681/200000)⟩⟩, ⟨.polynomial 41, [42, 6, 33, 47, 92, 84, 46], ⟨256, true, (9133/62500)⟩⟩, ⟨.polynomial 43, [90, 22, 97, 21, 39, 84, 45], ⟨26, true, (154951/1000000)⟩⟩, ⟨.polynomial 60, [86, 94, 16, 88, 49, 35, 25], ⟨235, true, (256169/1000000)⟩⟩, ⟨.polynomial 12, [102, 80, 18, 14, 37, 82, 58], ⟨47, true, (116131/500000)⟩⟩]
def state15 : List Endpoint := [⟨47, true, (116131/500000)⟩, ⟨235, true, (256169/1000000)⟩, ⟨26, true, (154951/1000000)⟩, ⟨256, true, (9133/62500)⟩, ⟨46, true, (30681/200000)⟩, ⟨489, true, (136247/1000000)⟩, ⟨189, true, (11757/125000)⟩, ⟨139, true, (121437/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [20, 77, 14, 19, 21, 84, 59], ⟨49, true, (134297/500000)⟩⟩, ⟨.polynomial 14, [14, 78, 73, 89, 13, 79, 56], ⟨379, true, (499/4000)⟩⟩, ⟨.polynomial 45, [106, 78, 19, 104, 44, 80, 69], ⟨257, true, (27107/250000)⟩⟩, ⟨.polynomial 61, [56, 0, 20, 86, 98, 81, 68], ⟨578, true, (3999/40000)⟩⟩, ⟨.polynomial 46, [92, 104, 23, 90, 42, 48, 74], ⟨168, true, (70291/500000)⟩⟩, ⟨.polynomial 47, [44, 105, 46, 91, 26, 49, 75], ⟨689, true, (11119/100000)⟩⟩, ⟨.polynomial 16, [98, 1, 90, 92, 94, 85, 56], ⟨568, true, (128389/1000000)⟩⟩, ⟨.polynomial 49, [95, 79, 84, 20, 14, 3, 64], ⟨178, true, (29353/250000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (29353/250000)⟩, ⟨568, true, (128389/1000000)⟩, ⟨689, true, (11119/100000)⟩, ⟨168, true, (70291/500000)⟩, ⟨578, true, (3999/40000)⟩, ⟨257, true, (27107/250000)⟩, ⟨379, true, (499/4000)⟩, ⟨49, true, (134297/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [26, 80, 25, 83, 48, 81, 63], ⟨279, true, (26563/200000)⟩⟩, ⟨.polynomial 51, [112, 15, 28, 21, 47, 83, 68], ⟨89, true, (278033/1000000)⟩⟩, ⟨.polynomial 52, [12, 110, 103], ⟨28, true, (340951/1000000)⟩⟩, ⟨.polynomial 18, [22, 15, 101], ⟨34, true, (361397/1000000)⟩⟩, ⟨.polynomial 53, [9, 35, 90], ⟨125, true, (5812/15625)⟩⟩, ⟨.polynomial 54, [16, 106, 6], ⟨258, true, (367517/1000000)⟩⟩, ⟨.polynomial 55, [43, 107, 9], ⟨128, true, (476573/1000000)⟩⟩, ⟨.polynomial 56, [108, 43, 9], ⟨289, true, (189713/500000)⟩⟩]
def state17 : List Endpoint := [⟨289, true, (189713/500000)⟩, ⟨128, true, (476573/1000000)⟩, ⟨258, true, (367517/1000000)⟩, ⟨125, true, (5812/15625)⟩, ⟨34, true, (361397/1000000)⟩, ⟨28, true, (340951/1000000)⟩, ⟨89, true, (278033/1000000)⟩, ⟨279, true, (26563/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 62, [106, 26, 52], ⟨134, true, (109159/250000)⟩⟩, ⟨.polynomial 21, [27, 103, 12], ⟨138, true, (84569/250000)⟩⟩, ⟨.polynomial 63, [14, 93, 90], ⟨589, true, (11439/40000)⟩⟩, ⟨.polynomial 23, [38], ⟨13, true, (347381/1000000)⟩⟩, ⟨.polynomial 24, [3], ⟨145, false, (140841/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [92, 114, 121, 23, 30, 67, 103], ⟨456, true, (131281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [93, 115, 122, 24, 30, 119, 75], ⟨146, true, (243231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [94, 116, 123, 25, 13, 7], ⟨689, true, (115167/1000000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (115167/1000000)⟩, ⟨146, true, (243231/1000000)⟩, ⟨456, true, (131281/1000000)⟩, ⟨145, false, (140841/250000)⟩, ⟨13, true, (347381/1000000)⟩, ⟨589, true, (11439/40000)⟩, ⟨138, true, (84569/250000)⟩, ⟨134, true, (109159/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨689, true, (115167/1000000)⟩, ⟨146, true, (243231/1000000)⟩, ⟨456, true, (131281/1000000)⟩, ⟨145, false, (140841/250000)⟩, ⟨13, true, (347381/1000000)⟩, ⟨589, true, (11439/40000)⟩, ⟨138, true, (84569/250000)⟩, ⟨134, true, (109159/250000)⟩, ⟨289, true, (189713/500000)⟩, ⟨128, true, (476573/1000000)⟩, ⟨258, true, (367517/1000000)⟩, ⟨125, true, (5812/15625)⟩, ⟨34, true, (361397/1000000)⟩, ⟨28, true, (340951/1000000)⟩, ⟨89, true, (278033/1000000)⟩, ⟨279, true, (26563/200000)⟩, ⟨178, true, (29353/250000)⟩, ⟨568, true, (128389/1000000)⟩, ⟨168, true, (70291/500000)⟩, ⟨578, true, (3999/40000)⟩, ⟨257, true, (27107/250000)⟩, ⟨379, true, (499/4000)⟩, ⟨49, true, (134297/500000)⟩, ⟨47, true, (116131/500000)⟩, ⟨235, true, (256169/1000000)⟩, ⟨26, true, (154951/1000000)⟩, ⟨46, true, (30681/200000)⟩, ⟨489, true, (136247/1000000)⟩, ⟨139, true, (121437/1000000)⟩, ⟨14, true, (278189/1000000)⟩, ⟨36, true, (7187/62500)⟩, ⟨349, true, (371103/1000000)⟩, ⟨347, true, (71063/200000)⟩, ⟨15, true, (347381/1000000)⟩, ⟨137, true, (39279/200000)⟩, ⟨127, true, (8527/50000)⟩, ⟨37, true, (180407/500000)⟩, ⟨17, true, (161381/1000000)⟩, ⟨146, false, (233271/500000)⟩, ⟨478, true, (3853/31250)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 35, 38, 39, 43, 46, 47, 49, 50, 51, 55, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 77, 90, 30, 23, 32, 39], ⟨467, true, (179663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 78, 91, 31, 23, 32, 28], ⟨469, true, (49237/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [63, 71, 39, 94, 92, 19, 20], ⟨678, true, (54179/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [60, 72, 38, 23, 88, 76, 49], ⟨478, true, (124201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [46, 3, 82, 85, 16, 40], ⟨36, true, (119721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [47, 4, 83, 86, 9, 34, 42], ⟨16, true, (24031/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 5, 84, 87, 50, 93, 41], ⟨126, true, (253481/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 6, 85, 88, 14, 41], ⟨136, true, (52469/500000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (52469/500000)⟩, ⟨126, true, (253481/1000000)⟩, ⟨16, true, (24031/100000)⟩, ⟨36, true, (119721/1000000)⟩, ⟨478, true, (124201/1000000)⟩, ⟨678, true, (54179/500000)⟩, ⟨469, true, (49237/250000)⟩, ⟨467, true, (179663/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [60, 77, 42, 53, 59, 57], ⟨378, false, (567567/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 76, 30, 54, 13, 42, 100], ⟨17, true, (83281/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [1, 7, 87, 88, 51, 25, 18], ⟨269, true, (186323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 80, 83, 85, 23, 104, 15], ⟨37, true, (379787/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 81, 84, 86, 101, 36, 56], ⟨237, true, (131853/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 82, 85, 87, 66, 56], ⟨347, false, (560597/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [61, 79, 81, 33, 25, 23, 98], ⟨127, true, (2831/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 80, 82, 34, 94, 21, 43], ⟨137, true, (102317/500000)⟩⟩]
def state20 : List Endpoint := [⟨137, true, (102317/500000)⟩, ⟨127, true, (2831/15625)⟩, ⟨347, false, (560597/1000000)⟩, ⟨237, true, (131853/500000)⟩, ⟨37, true, (379787/1000000)⟩, ⟨269, true, (186323/1000000)⟩, ⟨17, true, (83281/500000)⟩, ⟨378, false, (567567/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [20, 75], ⟨39, true, (70807/250000)⟩⟩, ⟨.polynomial 57, [12, 43, 98], ⟨34, true, (183063/500000)⟩⟩, ⟨.polynomial 28, [110, 8, 87], ⟨15, true, (176281/500000)⟩⟩, ⟨.polynomial 29, [39, 4, 88], ⟨125, true, (95653/250000)⟩⟩, ⟨.polynomial 30, [13, 103, 38], ⟨128, true, (487063/1000000)⟩⟩, ⟨.polynomial 31, [104, 10, 21], ⟨289, true, (39449/100000)⟩⟩, ⟨.polynomial 64, [103, 14, 23], ⟨134, true, (441169/1000000)⟩⟩, ⟨.polynomial 32, [104, 101, 22], ⟨347, true, (365663/1000000)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (365663/1000000)⟩, ⟨134, true, (441169/1000000)⟩, ⟨289, true, (39449/100000)⟩, ⟨128, true, (487063/1000000)⟩, ⟨125, true, (95653/250000)⟩, ⟨15, true, (176281/500000)⟩, ⟨34, true, (183063/500000)⟩, ⟨39, true, (70807/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [105, 100, 22], ⟨349, true, (95737/250000)⟩⟩, ⟨.polynomial 34, [103, 102, 22], ⟨378, true, (147179/500000)⟩⟩, ⟨.polynomial 58, [103, 102, 26], ⟨389, true, (301167/1000000)⟩⟩, ⟨.polynomial 35, [9, 105, 15, 108, 13], ⟨36, true, (61871/500000)⟩⟩, ⟨.polynomial 37, [5, 106, 109, 12, 14], ⟨136, true, (21427/200000)⟩⟩, ⟨.polynomial 4, [122, 104, 10, 111, 81], ⟨45, true, (5457/25000)⟩⟩, ⟨.polynomial 39, [34, 105, 11, 7, 82], ⟨14, true, (9001/31250)⟩⟩, ⟨.polynomial 40, [35, 99, 122, 110, 92], ⟨139, true, (61793/500000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (61793/500000)⟩, ⟨14, true, (9001/31250)⟩, ⟨45, true, (5457/25000)⟩, ⟨136, true, (21427/200000)⟩, ⟨36, true, (61871/500000)⟩, ⟨389, true, (301167/1000000)⟩, ⟨378, true, (147179/500000)⟩, ⟨349, true, (95737/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨139, true, (61793/500000)⟩, ⟨14, true, (9001/31250)⟩, ⟨45, true, (5457/25000)⟩, ⟨136, true, (21427/200000)⟩, ⟨36, true, (61871/500000)⟩, ⟨389, true, (301167/1000000)⟩, ⟨378, true, (147179/500000)⟩, ⟨349, true, (95737/250000)⟩, ⟨347, true, (365663/1000000)⟩, ⟨289, true, (39449/100000)⟩, ⟨128, true, (487063/1000000)⟩, ⟨125, true, (95653/250000)⟩, ⟨15, true, (176281/500000)⟩, ⟨34, true, (183063/500000)⟩, ⟨39, true, (70807/250000)⟩, ⟨137, true, (102317/500000)⟩, ⟨127, true, (2831/15625)⟩, ⟨347, false, (560597/1000000)⟩, ⟨237, true, (131853/500000)⟩, ⟨37, true, (379787/1000000)⟩, ⟨269, true, (186323/1000000)⟩, ⟨17, true, (83281/500000)⟩, ⟨378, false, (567567/1000000)⟩, ⟨126, true, (253481/1000000)⟩, ⟨16, true, (24031/100000)⟩, ⟨478, true, (124201/1000000)⟩, ⟨146, true, (243231/1000000)⟩, ⟨456, true, (131281/1000000)⟩, ⟨13, true, (347381/1000000)⟩, ⟨589, true, (11439/40000)⟩, ⟨258, true, (367517/1000000)⟩, ⟨28, true, (340951/1000000)⟩, ⟨89, true, (278033/1000000)⟩, ⟨178, true, (29353/250000)⟩, ⟨568, true, (128389/1000000)⟩, ⟨578, true, (3999/40000)⟩, ⟨26, true, (154951/1000000)⟩, ⟨146, false, (233271/500000)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 33, 34, 36, 37, 42, 45, 46, 48, 49, 51, 57, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [10, 63, 81, 33, 52], ⟨189, true, (24787/250000)⟩⟩, ⟨.polynomial 65, [88, 10, 33, 81, 62], ⟨689, true, (58903/500000)⟩⟩, ⟨.polynomial 9, [84, 31, 11, 72, 55], ⟨489, true, (70477/500000)⟩⟩, ⟨.polynomial 10, [87, 90, 46, 39, 85, 27, 54], ⟨46, true, (32661/200000)⟩⟩, ⟨.polynomial 66, [83, 27, 76, 89, 80, 87, 44], ⟨256, true, (147729/1000000)⟩⟩, ⟨.polynomial 43, [85, 24, 92, 23, 36, 80, 27], ⟨26, true, (40327/250000)⟩⟩, ⟨.polynomial 60, [82, 89, 17, 84, 47, 33, 43], ⟨235, true, (260361/1000000)⟩⟩, ⟨.polynomial 12, [97, 76, 19, 15, 35, 78, 56], ⟨47, true, (240143/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (240143/1000000)⟩, ⟨235, true, (260361/1000000)⟩, ⟨26, true, (40327/250000)⟩, ⟨256, true, (147729/1000000)⟩, ⟨46, true, (32661/200000)⟩, ⟨489, true, (70477/500000)⟩, ⟨689, true, (58903/500000)⟩, ⟨189, true, (24787/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [21, 73, 15, 20, 22, 80, 57], ⟨49, true, (1769/6250)⟩⟩, ⟨.polynomial 14, [15, 74, 71, 85, 14, 75, 54], ⟨379, true, (126291/1000000)⟩⟩, ⟨.polynomial 45, [101, 45, 20, 99, 41, 76, 67], ⟨257, true, (57307/500000)⟩⟩, ⟨.polynomial 61, [54, 0, 21, 82, 93, 77, 66], ⟨578, true, (20833/200000)⟩⟩, ⟨.polynomial 46, [88, 99, 24, 86, 40, 46, 72], ⟨168, true, (144493/1000000)⟩⟩, ⟨.polynomial 16, [92, 0, 85, 87, 89, 80, 53], ⟨568, true, (129059/1000000)⟩⟩, ⟨.polynomial 67, [83, 88, 29, 81, 22, 1, 54], ⟨678, true, (13959/125000)⟩⟩, ⟨.polynomial 49, [91, 77, 80, 21, 15, 3, 62], ⟨178, true, (11887/100000)⟩⟩]
def state24 : List Endpoint := [⟨178, true, (11887/100000)⟩, ⟨678, true, (13959/125000)⟩, ⟨568, true, (129059/1000000)⟩, ⟨168, true, (144493/1000000)⟩, ⟨578, true, (20833/200000)⟩, ⟨257, true, (57307/500000)⟩, ⟨379, true, (126291/1000000)⟩, ⟨49, true, (1769/6250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [27, 78, 26, 80, 46, 79, 61], ⟨279, true, (69431/500000)⟩⟩, ⟨.polynomial 51, [107, 16, 29, 22, 45, 46, 66], ⟨89, true, (147199/500000)⟩⟩, ⟨.polynomial 52, [12, 105, 98], ⟨28, true, (86827/250000)⟩⟩, ⟨.polynomial 18, [23, 15, 97], ⟨34, true, (380047/1000000)⟩⟩, ⟨.polynomial 53, [9, 36, 86], ⟨125, true, (194399/500000)⟩⟩, ⟨.polynomial 54, [16, 101, 7], ⟨258, true, (92447/250000)⟩⟩, ⟨.polynomial 55, [45, 102, 9], ⟨128, true, (245487/500000)⟩⟩, ⟨.polynomial 56, [103, 43, 21], ⟨289, true, (397129/1000000)⟩⟩]
def state25 : List Endpoint := [⟨289, true, (397129/1000000)⟩, ⟨128, true, (245487/500000)⟩, ⟨258, true, (92447/250000)⟩, ⟨125, true, (194399/500000)⟩, ⟨34, true, (380047/1000000)⟩, ⟨28, true, (86827/250000)⟩, ⟨89, true, (147199/500000)⟩, ⟨279, true, (69431/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [102, 27, 50], ⟨134, true, (221683/500000)⟩⟩, ⟨.polynomial 21, [28, 99, 12], ⟨138, true, (86157/250000)⟩⟩, ⟨.polynomial 68, [101, 100, 11], ⟨378, true, (37209/125000)⟩⟩, ⟨.polynomial 63, [15, 91, 89], ⟨589, true, (58033/200000)⟩⟩, ⟨.polynomial 23, [40], ⟨13, true, (176281/500000)⟩⟩, ⟨.polynomial 24, [4], ⟨145, false, (278317/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [91, 110, 117, 24, 32, 68, 100], ⟨456, true, (131409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 111, 118, 25, 32, 115, 74], ⟨146, true, (48991/200000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (48991/200000)⟩, ⟨456, true, (131409/1000000)⟩, ⟨145, false, (278317/500000)⟩, ⟨13, true, (176281/500000)⟩, ⟨589, true, (58033/200000)⟩, ⟨378, true, (37209/125000)⟩, ⟨138, true, (86157/250000)⟩, ⟨134, true, (221683/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [93, 112, 119, 26, 14, 8], ⟨689, true, (24227/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [92, 107, 120, 37, 25, 41, 58], ⟨467, true, (183283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [93, 108, 121, 38, 25, 41, 31], ⟨469, true, (40889/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [89, 101, 51, 24, 117, 105, 78], ⟨478, true, (24961/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [53, 2, 111, 114, 16, 55], ⟨36, true, (31513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [54, 3, 112, 115, 8, 38, 58], ⟨16, true, (61881/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [55, 4, 113, 116, 79, 122, 54], ⟨126, true, (129821/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [56, 5, 114, 117, 14, 54], ⟨136, true, (107499/1000000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (107499/1000000)⟩, ⟨126, true, (129821/500000)⟩, ⟨16, true, (61881/250000)⟩, ⟨36, true, (31513/250000)⟩, ⟨478, true, (24961/200000)⟩, ⟨469, true, (40889/200000)⟩, ⟨467, true, (183283/1000000)⟩, ⟨689, true, (24227/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨136, true, (107499/1000000)⟩, ⟨126, true, (129821/500000)⟩, ⟨16, true, (61881/250000)⟩, ⟨36, true, (31513/250000)⟩, ⟨478, true, (24961/200000)⟩, ⟨469, true, (40889/200000)⟩, ⟨467, true, (183283/1000000)⟩, ⟨689, true, (24227/200000)⟩, ⟨146, true, (48991/200000)⟩, ⟨456, true, (131409/1000000)⟩, ⟨145, false, (278317/500000)⟩, ⟨13, true, (176281/500000)⟩, ⟨589, true, (58033/200000)⟩, ⟨378, true, (37209/125000)⟩, ⟨138, true, (86157/250000)⟩, ⟨289, true, (397129/1000000)⟩, ⟨128, true, (245487/500000)⟩, ⟨258, true, (92447/250000)⟩, ⟨125, true, (194399/500000)⟩, ⟨34, true, (380047/1000000)⟩, ⟨28, true, (86827/250000)⟩, ⟨89, true, (147199/500000)⟩, ⟨279, true, (69431/500000)⟩, ⟨178, true, (11887/100000)⟩, ⟨678, true, (13959/125000)⟩, ⟨568, true, (129059/1000000)⟩, ⟨168, true, (144493/1000000)⟩, ⟨578, true, (20833/200000)⟩, ⟨257, true, (57307/500000)⟩, ⟨379, true, (126291/1000000)⟩, ⟨235, true, (260361/1000000)⟩, ⟨26, true, (40327/250000)⟩, ⟨46, true, (32661/200000)⟩, ⟨139, true, (61793/500000)⟩, ⟨15, true, (176281/500000)⟩, ⟨137, true, (102317/500000)⟩, ⟨347, false, (560597/1000000)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 36, 40, 52, 55, 57, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [36, 6, 74, 77, 39, 68], ⟨146, false, (29147/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [49, 66, 36, 42, 48, 46], ⟨378, false, (282751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 65, 31, 43, 13, 36, 89], ⟨17, true, (168591/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [1, 27, 76, 77, 41, 25, 18], ⟨269, true, (193691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 69, 72, 74, 23, 93, 15], ⟨37, true, (48343/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 70, 73, 75, 90, 35, 45], ⟨237, true, (266589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 71, 74, 76, 55, 45], ⟨347, false, (279329/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [50, 68, 70, 34, 25, 23, 87], ⟨127, true, (9267/50000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (9267/50000)⟩, ⟨347, false, (279329/500000)⟩, ⟨237, true, (266589/1000000)⟩, ⟨37, true, (48343/125000)⟩, ⟨269, true, (193691/1000000)⟩, ⟨17, true, (168591/1000000)⟩, ⟨378, false, (282751/500000)⟩, ⟨146, false, (29147/62500)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 69, 71, 35, 83, 22, 41], ⟨137, true, (12941/62500)⟩⟩, ⟨.polynomial 25, [20, 64], ⟨39, true, (287453/1000000)⟩⟩, ⟨.polynomial 57, [13, 42, 87], ⟨34, true, (382357/1000000)⟩⟩, ⟨.polynomial 28, [99, 8, 76], ⟨15, true, (354591/1000000)⟩⟩, ⟨.polynomial 29, [40, 4, 77], ⟨125, true, (196477/500000)⟩⟩, ⟨.polynomial 30, [14, 92, 39], ⟨128, true, (99427/200000)⟩⟩, ⟨.polynomial 31, [93, 10, 21], ⟨289, true, (203913/500000)⟩⟩, ⟨.polynomial 64, [92, 15, 23], ⟨134, true, (222727/500000)⟩⟩]
def state29 : List Endpoint := [⟨134, true, (222727/500000)⟩, ⟨289, true, (203913/500000)⟩, ⟨128, true, (99427/200000)⟩, ⟨125, true, (196477/500000)⟩, ⟨15, true, (354591/1000000)⟩, ⟨34, true, (382357/1000000)⟩, ⟨39, true, (287453/1000000)⟩, ⟨137, true, (12941/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 32, [93, 90, 22], ⟨347, true, (369283/1000000)⟩⟩, ⟨.polynomial 33, [94, 89, 22], ⟨349, true, (78089/200000)⟩⟩, ⟨.polynomial 58, [91, 90, 25], ⟨389, true, (61427/200000)⟩⟩, ⟨.polynomial 35, [8, 93, 14, 96, 12], ⟨36, true, (4001/31250)⟩⟩, ⟨.polynomial 37, [4, 94, 97, 11, 13], ⟨136, true, (108623/1000000)⟩⟩, ⟨.polynomial 4, [110, 92, 9, 99, 69], ⟨45, true, (109283/500000)⟩⟩, ⟨.polynomial 39, [33, 93, 10, 6, 70], ⟨14, true, (73109/250000)⟩⟩, ⟨.polynomial 40, [34, 87, 110, 98, 80], ⟨139, true, (31079/250000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (31079/250000)⟩, ⟨14, true, (73109/250000)⟩, ⟨45, true, (109283/500000)⟩, ⟨136, true, (108623/1000000)⟩, ⟨36, true, (4001/31250)⟩, ⟨389, true, (61427/200000)⟩, ⟨349, true, (78089/200000)⟩, ⟨347, true, (369283/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 59, [10, 86, 104, 47, 75], ⟨189, true, (101039/1000000)⟩⟩, ⟨.polynomial 65, [111, 10, 46, 104, 85], ⟨689, true, (123009/1000000)⟩⟩, ⟨.polynomial 9, [107, 38, 11, 95, 78], ⟨489, true, (143869/1000000)⟩⟩, ⟨.polynomial 10, [110, 113, 69, 58, 108, 29, 77], ⟨46, true, (167029/1000000)⟩⟩, ⟨.polynomial 66, [106, 29, 99, 112, 103, 110, 67], ⟨256, true, (9299/62500)⟩⟩, ⟨.polynomial 43, [108, 24, 115, 23, 49, 103, 27], ⟨26, true, (164561/1000000)⟩⟩, ⟨.polynomial 60, [105, 112, 17, 107, 70, 39, 29], ⟨235, true, (131303/500000)⟩⟩, ⟨.polynomial 12, [120, 99, 19, 14, 42, 101, 79], ⟨47, true, (60751/250000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (60751/250000)⟩, ⟨235, true, (131303/500000)⟩, ⟨26, true, (164561/1000000)⟩, ⟨256, true, (9299/62500)⟩, ⟨46, true, (167029/1000000)⟩, ⟨489, true, (143869/1000000)⟩, ⟨689, true, (123009/1000000)⟩, ⟨189, true, (101039/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨47, true, (60751/250000)⟩, ⟨235, true, (131303/500000)⟩, ⟨26, true, (164561/1000000)⟩, ⟨256, true, (9299/62500)⟩, ⟨46, true, (167029/1000000)⟩, ⟨489, true, (143869/1000000)⟩, ⟨689, true, (123009/1000000)⟩, ⟨189, true, (101039/1000000)⟩, ⟨139, true, (31079/250000)⟩, ⟨14, true, (73109/250000)⟩, ⟨45, true, (109283/500000)⟩, ⟨136, true, (108623/1000000)⟩, ⟨36, true, (4001/31250)⟩, ⟨389, true, (61427/200000)⟩, ⟨349, true, (78089/200000)⟩, ⟨347, true, (369283/1000000)⟩, ⟨128, true, (99427/200000)⟩, ⟨125, true, (196477/500000)⟩, ⟨15, true, (354591/1000000)⟩, ⟨34, true, (382357/1000000)⟩, ⟨39, true, (287453/1000000)⟩, ⟨137, true, (12941/62500)⟩, ⟨127, true, (9267/50000)⟩, ⟨347, false, (279329/500000)⟩, ⟨37, true, (48343/125000)⟩, ⟨269, true, (193691/1000000)⟩, ⟨17, true, (168591/1000000)⟩, ⟨126, true, (129821/500000)⟩, ⟨478, true, (24961/200000)⟩, ⟨146, true, (48991/200000)⟩, ⟨13, true, (176281/500000)⟩, ⟨589, true, (58033/200000)⟩, ⟨378, true, (37209/125000)⟩, ⟨258, true, (92447/250000)⟩, ⟨28, true, (86827/250000)⟩, ⟨568, true, (129059/1000000)⟩, ⟨578, true, (20833/200000)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 36, 40, 43, 44, 45, 49, 52, 57, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 44, [19, 64, 14, 18, 20, 71, 48], ⟨49, true, (145013/500000)⟩⟩, ⟨.polynomial 14, [33, 65, 62, 76, 14, 66, 45], ⟨379, true, (127333/1000000)⟩⟩, ⟨.polynomial 45, [92, 38, 18, 90, 36, 67, 58], ⟨257, true, (2929/25000)⟩⟩, ⟨.polynomial 61, [45, 0, 19, 73, 84, 68, 57], ⟨578, true, (52871/500000)⟩⟩, ⟨.polynomial 46, [79, 90, 22, 77, 34, 39, 63], ⟨168, true, (145737/1000000)⟩⟩, ⟨.polynomial 16, [83, 0, 76, 78, 80, 71, 44], ⟨568, true, (16159/125000)⟩⟩, ⟨.polynomial 67, [74, 79, 27, 72, 21, 1, 45], ⟨678, true, (113347/1000000)⟩⟩, ⟨.polynomial 49, [82, 68, 71, 39, 15, 3, 53], ⟨178, true, (119641/1000000)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (119641/1000000)⟩, ⟨678, true, (113347/1000000)⟩, ⟨568, true, (16159/125000)⟩, ⟨168, true, (145737/1000000)⟩, ⟨578, true, (52871/500000)⟩, ⟨257, true, (2929/25000)⟩, ⟨379, true, (127333/1000000)⟩, ⟨49, true, (145013/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 50, [25, 69, 24, 71, 41, 70, 52], ⟨279, true, (4419/31250)⟩⟩, ⟨.polynomial 51, [98, 16, 27, 22, 39, 40, 57], ⟨89, true, (75507/250000)⟩⟩, ⟨.polynomial 52, [12, 96, 89], ⟨28, true, (350561/1000000)⟩⟩, ⟨.polynomial 18, [23, 15, 88], ⟨34, true, (388061/1000000)⟩⟩, ⟨.polynomial 53, [9, 34, 77], ⟨125, true, (791/2000)⟩⟩, ⟨.polynomial 54, [16, 92, 7], ⟨258, true, (23191/62500)⟩⟩, ⟨.polynomial 55, [41, 93, 9], ⟨128, true, (498379/1000000)⟩⟩, ⟨.polynomial 56, [94, 40, 21], ⟨289, true, (4097/10000)⟩⟩]
def state33 : List Endpoint := [⟨289, true, (4097/10000)⟩, ⟨128, true, (498379/1000000)⟩, ⟨258, true, (23191/62500)⟩, ⟨125, true, (791/2000)⟩, ⟨34, true, (388061/1000000)⟩, ⟨28, true, (350561/1000000)⟩, ⟨89, true, (75507/250000)⟩, ⟨279, true, (4419/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [93, 27, 45], ⟨134, true, (223289/500000)⟩⟩, ⟨.polynomial 21, [28, 90, 12], ⟨138, true, (2171/6250)⟩⟩, ⟨.polynomial 68, [92, 91, 11], ⟨378, true, (299347/1000000)⟩⟩, ⟨.polynomial 63, [15, 82, 80], ⟨589, true, (145871/500000)⟩⟩, ⟨.polynomial 23, [38], ⟨13, true, (354591/1000000)⟩⟩, ⟨.polynomial 24, [4], ⟨145, false, (276711/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 101, 108, 24, 32, 59, 91], ⟨456, true, (131459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [83, 102, 109, 25, 32, 106, 65], ⟨146, true, (245727/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (245727/1000000)⟩, ⟨456, true, (131459/1000000)⟩, ⟨145, false, (276711/500000)⟩, ⟨13, true, (354591/1000000)⟩, ⟨589, true, (145871/500000)⟩, ⟨378, true, (299347/1000000)⟩, ⟨138, true, (2171/6250)⟩, ⟨134, true, (223289/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [84, 103, 110, 26, 14, 8], ⟨689, true, (124673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [83, 98, 111, 37, 25, 40, 53], ⟨467, true, (92379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [84, 99, 112, 38, 25, 40, 31], ⟨469, true, (208791/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [80, 92, 49, 24, 108, 96, 69], ⟨478, true, (62527/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [51, 2, 102, 105, 16, 52], ⟨36, true, (64491/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [52, 3, 103, 106, 8, 38, 55], ⟨16, true, (1567/6250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [53, 4, 104, 107, 70, 113, 52], ⟨126, true, (131131/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [54, 5, 105, 108, 14, 52], ⟨136, true, (10881/100000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (10881/100000)⟩, ⟨126, true, (131131/500000)⟩, ⟨16, true, (1567/6250)⟩, ⟨36, true, (64491/500000)⟩, ⟨478, true, (62527/500000)⟩, ⟨469, true, (208791/1000000)⟩, ⟨467, true, (92379/500000)⟩, ⟨689, true, (124673/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨136, true, (10881/100000)⟩, ⟨126, true, (131131/500000)⟩, ⟨16, true, (1567/6250)⟩, ⟨36, true, (64491/500000)⟩, ⟨478, true, (62527/500000)⟩, ⟨469, true, (208791/1000000)⟩, ⟨467, true, (92379/500000)⟩, ⟨689, true, (124673/1000000)⟩, ⟨146, true, (245727/1000000)⟩, ⟨456, true, (131459/1000000)⟩, ⟨145, false, (276711/500000)⟩, ⟨13, true, (354591/1000000)⟩, ⟨589, true, (145871/500000)⟩, ⟨378, true, (299347/1000000)⟩, ⟨138, true, (2171/6250)⟩, ⟨289, true, (4097/10000)⟩, ⟨128, true, (498379/1000000)⟩, ⟨258, true, (23191/62500)⟩, ⟨125, true, (791/2000)⟩, ⟨34, true, (388061/1000000)⟩, ⟨28, true, (350561/1000000)⟩, ⟨89, true, (75507/250000)⟩, ⟨279, true, (4419/31250)⟩, ⟨178, true, (119641/1000000)⟩, ⟨678, true, (113347/1000000)⟩, ⟨568, true, (16159/125000)⟩, ⟨168, true, (145737/1000000)⟩, ⟨578, true, (52871/500000)⟩, ⟨257, true, (2929/25000)⟩, ⟨379, true, (127333/1000000)⟩, ⟨235, true, (131303/500000)⟩, ⟨26, true, (164561/1000000)⟩, ⟨46, true, (167029/1000000)⟩, ⟨139, true, (31079/250000)⟩, ⟨15, true, (354591/1000000)⟩, ⟨137, true, (12941/62500)⟩, ⟨347, false, (279329/500000)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 36, 40, 50, 53, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [36, 6, 74, 77, 39, 68], ⟨146, false, (116367/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [49, 66, 36, 42, 48, 46], ⟨378, false, (112979/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 65, 31, 43, 13, 36, 89], ⟨17, true, (21193/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [1, 27, 76, 77, 41, 25, 18], ⟨269, true, (197621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 69, 72, 74, 23, 93, 15], ⟨37, true, (97409/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 70, 73, 75, 90, 35, 45], ⟨237, true, (53623/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 71, 74, 76, 55, 45], ⟨347, false, (139429/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [50, 68, 70, 34, 25, 23, 87], ⟨127, true, (93609/500000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (93609/500000)⟩, ⟨347, false, (139429/250000)⟩, ⟨237, true, (53623/200000)⟩, ⟨37, true, (97409/250000)⟩, ⟨269, true, (197621/1000000)⟩, ⟨17, true, (21193/125000)⟩, ⟨378, false, (112979/200000)⟩, ⟨146, false, (116367/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [51, 69, 71, 35, 83, 22, 41], ⟨137, true, (41591/200000)⟩⟩, ⟨.polynomial 25, [20, 64], ⟨39, true, (289107/1000000)⟩⟩, ⟨.polynomial 57, [13, 42, 87], ⟨34, true, (389011/1000000)⟩⟩, ⟨.polynomial 28, [99, 8, 76], ⟨15, true, (44443/125000)⟩⟩, ⟨.polynomial 29, [40, 4, 77], ⟨125, true, (198689/500000)⟩⟩, ⟨.polynomial 30, [14, 92, 39], ⟨128, true, (500999/1000000)⟩⟩, ⟨.polynomial 31, [93, 10, 21], ⟨289, true, (207647/500000)⟩⟩, ⟨.polynomial 64, [92, 15, 23], ⟨134, true, (447537/1000000)⟩⟩]
def state37 : List Endpoint := [⟨134, true, (447537/1000000)⟩, ⟨289, true, (207647/500000)⟩, ⟨128, true, (500999/1000000)⟩, ⟨125, true, (198689/500000)⟩, ⟨15, true, (44443/125000)⟩, ⟨34, true, (389011/1000000)⟩, ⟨39, true, (289107/1000000)⟩, ⟨137, true, (41591/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 32, [93, 90, 22], ⟨347, true, (185379/500000)⟩⟩, ⟨.polynomial 33, [94, 89, 22], ⟨349, true, (394791/1000000)⟩⟩, ⟨.polynomial 58, [91, 90, 25], ⟨389, true, (310673/1000000)⟩⟩, ⟨.polynomial 35, [8, 93, 14, 96, 12], ⟨36, true, (1623/12500)⟩⟩, ⟨.polynomial 37, [4, 94, 97, 11, 13], ⟨136, true, (13663/125000)⟩⟩, ⟨.polynomial 4, [110, 92, 9, 99, 69], ⟨45, true, (2187/10000)⟩⟩, ⟨.polynomial 39, [33, 93, 10, 6, 70], ⟨14, true, (294411/1000000)⟩⟩, ⟨.polynomial 40, [34, 87, 110, 98, 80], ⟨139, true, (62301/500000)⟩⟩]
def state38 : List Endpoint := [⟨139, true, (62301/500000)⟩, ⟨14, true, (294411/1000000)⟩, ⟨45, true, (2187/10000)⟩, ⟨136, true, (13663/125000)⟩, ⟨36, true, (1623/12500)⟩, ⟨389, true, (310673/1000000)⟩, ⟨349, true, (394791/1000000)⟩, ⟨347, true, (185379/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 59, [10, 86, 104, 47, 75], ⟨189, true, (101799/1000000)⟩⟩, ⟨.polynomial 65, [111, 10, 46, 104, 85], ⟨689, true, (125653/1000000)⟩⟩, ⟨.polynomial 9, [107, 38, 11, 95, 78], ⟨489, true, (72621/500000)⟩⟩, ⟨.polynomial 10, [110, 113, 69, 58, 108, 29, 77], ⟨46, true, (168769/1000000)⟩⟩, ⟨.polynomial 66, [106, 29, 99, 112, 103, 110, 67], ⟨256, true, (149233/1000000)⟩⟩, ⟨.polynomial 43, [108, 24, 115, 23, 49, 103, 27], ⟨26, true, (83/500)⟩⟩, ⟨.polynomial 60, [105, 112, 17, 107, 70, 39, 29], ⟨235, true, (264019/1000000)⟩⟩, ⟨.polynomial 12, [120, 99, 19, 14, 42, 101, 79], ⟨47, true, (244219/1000000)⟩⟩]
def state39 : List Endpoint := [⟨47, true, (244219/1000000)⟩, ⟨235, true, (264019/1000000)⟩, ⟨26, true, (83/500)⟩, ⟨256, true, (149233/1000000)⟩, ⟨46, true, (168769/1000000)⟩, ⟨489, true, (72621/500000)⟩, ⟨689, true, (125653/1000000)⟩, ⟨189, true, (101799/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨47, true, (244219/1000000)⟩, ⟨235, true, (264019/1000000)⟩, ⟨26, true, (83/500)⟩, ⟨256, true, (149233/1000000)⟩, ⟨46, true, (168769/1000000)⟩, ⟨489, true, (72621/500000)⟩, ⟨689, true, (125653/1000000)⟩, ⟨189, true, (101799/1000000)⟩, ⟨139, true, (62301/500000)⟩, ⟨14, true, (294411/1000000)⟩, ⟨45, true, (2187/10000)⟩, ⟨136, true, (13663/125000)⟩, ⟨36, true, (1623/12500)⟩, ⟨389, true, (310673/1000000)⟩, ⟨349, true, (394791/1000000)⟩, ⟨347, true, (185379/500000)⟩, ⟨128, true, (500999/1000000)⟩, ⟨125, true, (198689/500000)⟩, ⟨15, true, (44443/125000)⟩, ⟨34, true, (389011/1000000)⟩, ⟨39, true, (289107/1000000)⟩, ⟨137, true, (41591/200000)⟩, ⟨127, true, (93609/500000)⟩, ⟨347, false, (139429/250000)⟩, ⟨37, true, (97409/250000)⟩, ⟨269, true, (197621/1000000)⟩, ⟨17, true, (21193/125000)⟩, ⟨126, true, (131131/500000)⟩, ⟨478, true, (62527/500000)⟩, ⟨146, true, (245727/1000000)⟩, ⟨13, true, (354591/1000000)⟩, ⟨589, true, (145871/500000)⟩, ⟨378, true, (299347/1000000)⟩, ⟨258, true, (23191/62500)⟩, ⟨28, true, (350561/1000000)⟩, ⟨568, true, (16159/125000)⟩, ⟨578, true, (52871/500000)⟩, ⟨245, true, (18699/100000)⟩, ⟨239, true, (201431/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 33, 36, 40, 43, 44, 45, 49, 52, 57, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [19, 64, 14, 18, 20, 71, 48], ⟨49, true, (146723/500000)⟩⟩, ⟨.polynomial 14, [33, 65, 62, 76, 14, 66, 45], ⟨379, true, (63959/500000)⟩⟩, ⟨.polynomial 45, [92, 38, 18, 90, 36, 67, 58], ⟨257, true, (59117/500000)⟩⟩, ⟨.polynomial 61, [45, 0, 19, 73, 84, 68, 57], ⟨578, true, (106367/1000000)⟩⟩, ⟨.polynomial 46, [79, 90, 22, 77, 34, 39, 63], ⟨168, true, (146223/1000000)⟩⟩, ⟨.polynomial 16, [83, 0, 76, 78, 80, 71, 44], ⟨568, true, (32339/250000)⟩⟩, ⟨.polynomial 67, [74, 79, 27, 72, 21, 1, 45], ⟨678, true, (114011/1000000)⟩⟩, ⟨.polynomial 49, [82, 68, 71, 39, 15, 3, 53], ⟨178, true, (119991/1000000)⟩⟩]
def state40 : List Endpoint := [⟨178, true, (119991/1000000)⟩, ⟨678, true, (114011/1000000)⟩, ⟨568, true, (32339/250000)⟩, ⟨168, true, (146223/1000000)⟩, ⟨578, true, (106367/1000000)⟩, ⟨257, true, (59117/500000)⟩, ⟨379, true, (63959/500000)⟩, ⟨49, true, (146723/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [25, 69, 24, 71, 41, 70, 52], ⟨279, true, (1781/12500)⟩⟩, ⟨.polynomial 51, [98, 16, 27, 22, 39, 40, 57], ⟨89, true, (152783/500000)⟩⟩, ⟨.polynomial 52, [12, 96, 89], ⟨28, true, (44/125)⟩⟩, ⟨.polynomial 18, [23, 15, 88], ⟨34, true, (391609/1000000)⟩⟩, ⟨.polynomial 53, [9, 34, 77], ⟨125, true, (99613/250000)⟩⟩, ⟨.polynomial 54, [16, 92, 7], ⟨258, true, (371589/1000000)⟩⟩, ⟨.polynomial 55, [41, 93, 9], ⟨128, true, (100297/200000)⟩⟩, ⟨.polynomial 56, [94, 40, 21], ⟨289, true, (208137/500000)⟩⟩]
def state41 : List Endpoint := [⟨289, true, (208137/500000)⟩, ⟨128, true, (100297/200000)⟩, ⟨258, true, (371589/1000000)⟩, ⟨125, true, (99613/250000)⟩, ⟨34, true, (391609/1000000)⟩, ⟨28, true, (44/125)⟩, ⟨89, true, (152783/500000)⟩, ⟨279, true, (1781/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 62, [93, 27, 45], ⟨134, true, (448031/1000000)⟩⟩, ⟨.polynomial 21, [28, 90, 12], ⟨138, true, (348527/1000000)⟩⟩, ⟨.polynomial 68, [92, 91, 11], ⟨378, true, (300011/1000000)⟩⟩, ⟨.polynomial 69, [84, 15, 11], ⟨158, true, (159679/500000)⟩⟩, ⟨.polynomial 63, [16, 83, 81], ⟨589, true, (292367/1000000)⟩⟩, ⟨.polynomial 23, [39], ⟨13, true, (44443/125000)⟩⟩, ⟨.polynomial 24, [5], ⟨145, false, (551969/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 102, 109, 25, 33, 60, 92], ⟨456, true, (131483/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (131483/1000000)⟩, ⟨145, false, (551969/1000000)⟩, ⟨13, true, (44443/125000)⟩, ⟨589, true, (292367/1000000)⟩, ⟨158, true, (159679/500000)⟩, ⟨378, true, (300011/1000000)⟩, ⟨138, true, (348527/1000000)⟩, ⟨134, true, (448031/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 103, 110, 26, 33, 107, 66], ⟨146, true, (246073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [85, 104, 111, 27, 15, 9], ⟨689, true, (25289/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [84, 99, 112, 38, 26, 41, 54], ⟨467, true, (18537/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 100, 113, 39, 26, 41, 32], ⟨469, true, (105497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [86, 101, 114, 40, 46, 103, 8], ⟨156, true, (180053/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [82, 94, 51, 26, 110, 98, 71], ⟨478, true, (125159/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [53, 3, 104, 107, 18, 54], ⟨36, true, (130273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [54, 4, 105, 108, 9, 40, 57], ⟨16, true, (252187/1000000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (252187/1000000)⟩, ⟨36, true, (130273/1000000)⟩, ⟨478, true, (125159/1000000)⟩, ⟨156, true, (180053/500000)⟩, ⟨469, true, (105497/500000)⟩, ⟨467, true, (18537/100000)⟩, ⟨689, true, (25289/200000)⟩, ⟨146, true, (246073/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [55, 5, 106, 109, 72, 115, 54], ⟨126, true, (52687/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [56, 6, 107, 110, 16, 54], ⟨136, true, (54693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [57, 7, 108, 111, 73, 102], ⟨146, false, (465037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [58, 8, 109, 112, 43, 102, 97], ⟨169, true, (103503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [84, 101, 57, 77, 83, 81], ⟨378, false, (56467/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [83, 100, 35, 78, 15, 55, 124], ⟨17, true, (170027/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [1, 31, 111, 112, 76, 29, 22], ⟨269, true, (7979/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 104, 107, 109, 27, 128, 17], ⟨37, true, (195479/500000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (195479/500000)⟩, ⟨269, true, (7979/40000)⟩, ⟨17, true, (170027/1000000)⟩, ⟨378, false, (56467/100000)⟩, ⟨169, true, (103503/1000000)⟩, ⟨146, false, (465037/1000000)⟩, ⟨136, true, (54693/500000)⟩, ⟨126, true, (52687/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨37, true, (195479/500000)⟩, ⟨269, true, (7979/40000)⟩, ⟨17, true, (170027/1000000)⟩, ⟨378, false, (56467/100000)⟩, ⟨169, true, (103503/1000000)⟩, ⟨146, false, (465037/1000000)⟩, ⟨136, true, (54693/500000)⟩, ⟨126, true, (52687/200000)⟩, ⟨16, true, (252187/1000000)⟩, ⟨36, true, (130273/1000000)⟩, ⟨478, true, (125159/1000000)⟩, ⟨156, true, (180053/500000)⟩, ⟨469, true, (105497/500000)⟩, ⟨467, true, (18537/100000)⟩, ⟨689, true, (25289/200000)⟩, ⟨146, true, (246073/1000000)⟩, ⟨456, true, (131483/1000000)⟩, ⟨145, false, (551969/1000000)⟩, ⟨13, true, (44443/125000)⟩, ⟨589, true, (292367/1000000)⟩, ⟨378, true, (300011/1000000)⟩, ⟨138, true, (348527/1000000)⟩, ⟨128, true, (100297/200000)⟩, ⟨258, true, (371589/1000000)⟩, ⟨125, true, (99613/250000)⟩, ⟨28, true, (44/125)⟩, ⟨89, true, (152783/500000)⟩, ⟨178, true, (119991/1000000)⟩, ⟨568, true, (32339/250000)⟩, ⟨168, true, (146223/1000000)⟩, ⟨578, true, (106367/1000000)⟩, ⟨257, true, (59117/500000)⟩, ⟨235, true, (264019/1000000)⟩, ⟨26, true, (83/500)⟩, ⟨46, true, (168769/1000000)⟩, ⟨139, true, (62301/500000)⟩, ⟨245, true, (18699/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 29, 30, 32, 34, 35, 36, 37, 41, 42, 44, 48, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [17, 63, 66, 68, 83, 32, 38], ⟨237, true, (269067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 64, 67, 69, 48, 38], ⟨347, false, (278643/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [43, 61, 63, 32, 26, 24, 80], ⟨127, true, (23503/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [44, 62, 64, 33, 76, 24, 38], ⟨137, true, (208321/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [45, 63, 65, 34, 15, 33, 8], ⟨167, true, (71671/500000)⟩⟩, ⟨.polynomial 25, [23, 58], ⟨39, true, (72471/250000)⟩⟩, ⟨.polynomial 57, [15, 40, 81], ⟨34, true, (196021/500000)⟩⟩, ⟨.polynomial 70, [16, 91, 78], ⟨38, true, (316273/1000000)⟩⟩]
def state45 : List Endpoint := [⟨38, true, (316273/1000000)⟩, ⟨34, true, (196021/500000)⟩, ⟨39, true, (72471/250000)⟩, ⟨167, true, (71671/500000)⟩, ⟨137, true, (208321/1000000)⟩, ⟨127, true, (23503/125000)⟩, ⟨347, false, (278643/500000)⟩, ⟨237, true, (269067/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [94, 10, 71], ⟨15, true, (356027/1000000)⟩⟩, ⟨.polynomial 29, [40, 6, 72], ⟨125, true, (199629/500000)⟩⟩, ⟨.polynomial 30, [17, 87, 39], ⟨128, true, (251329/500000)⟩⟩, ⟨.polynomial 31, [88, 12, 25], ⟨289, true, (10473/25000)⟩⟩, ⟨.polynomial 64, [87, 18, 27], ⟨134, true, (448459/1000000)⟩⟩, ⟨.polynomial 32, [88, 85, 26], ⟨347, true, (37137/100000)⟩⟩, ⟨.polynomial 33, [89, 84, 26], ⟨349, true, (198497/500000)⟩⟩, ⟨.polynomial 58, [86, 85, 29], ⟨389, true, (62489/200000)⟩⟩]
def state46 : List Endpoint := [⟨389, true, (62489/200000)⟩, ⟨349, true, (198497/500000)⟩, ⟨347, true, (37137/100000)⟩, ⟨134, true, (448459/1000000)⟩, ⟨289, true, (10473/25000)⟩, ⟨128, true, (251329/500000)⟩, ⟨125, true, (199629/500000)⟩, ⟨15, true, (356027/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [9, 88, 16, 91, 14], ⟨36, true, (130667/1000000)⟩⟩, ⟨.polynomial 71, [100, 52, 55, 2, 54], ⟨239, true, (100919/500000)⟩⟩, ⟨.polynomial 37, [5, 90, 93, 14, 16], ⟨136, true, (109603/1000000)⟩⟩, ⟨.polynomial 4, [106, 88, 10, 95, 65], ⟨45, true, (13673/62500)⟩⟩, ⟨.polynomial 39, [38, 89, 11, 7, 66], ⟨14, true, (36917/125000)⟩⟩, ⟨.polynomial 40, [39, 83, 106, 94, 76], ⟨139, true, (1949/15625)⟩⟩, ⟨.polynomial 59, [11, 82, 100, 49, 71], ⟨189, true, (102129/1000000)⟩⟩, ⟨.polynomial 65, [107, 11, 49, 100, 81], ⟨689, true, (31727/250000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (31727/250000)⟩, ⟨189, true, (102129/1000000)⟩, ⟨139, true, (1949/15625)⟩, ⟨14, true, (36917/125000)⟩, ⟨45, true, (13673/62500)⟩, ⟨136, true, (109603/1000000)⟩, ⟨239, true, (100919/500000)⟩, ⟨36, true, (130667/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 9, [103, 43, 12, 91, 74], ⟨489, true, (145861/1000000)⟩⟩, ⟨.polynomial 10, [106, 109, 65, 58, 104, 33, 73], ⟨46, true, (169557/1000000)⟩⟩, ⟨.polynomial 66, [102, 33, 95, 108, 99, 106, 63], ⟨256, true, (74717/500000)⟩⟩, ⟨.polynomial 43, [104, 27, 111, 26, 52, 99, 30], ⟨26, true, (83339/500000)⟩⟩, ⟨.polynomial 72, [28, 68, 48, 7, 20, 94, 65], ⟨78, true, (10343/40000)⟩⟩, ⟨.polynomial 60, [102, 109, 19, 104, 67, 45, 34], ⟨235, true, (132327/500000)⟩⟩, ⟨.polynomial 12, [117, 96, 21, 16, 48, 98, 76], ⟨47, true, (244773/1000000)⟩⟩, ⟨.polynomial 44, [24, 93, 16, 22, 25, 100, 77], ⟨49, true, (36891/125000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (36891/125000)⟩, ⟨47, true, (244773/1000000)⟩, ⟨235, true, (132327/500000)⟩, ⟨78, true, (10343/40000)⟩, ⟨26, true, (83339/500000)⟩, ⟨256, true, (74717/500000)⟩, ⟨46, true, (169557/1000000)⟩, ⟨489, true, (145861/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 14, [52, 94, 91, 105, 16, 95, 74], ⟨379, true, (2003/15625)⟩⟩, ⟨.polynomial 45, [121, 63, 22, 119, 58, 96, 87], ⟨257, true, (59347/500000)⟩⟩, ⟨.polynomial 61, [74, 0, 23, 102, 113, 97, 86], ⟨578, true, (53317/500000)⟩⟩, ⟨.polynomial 73, [118, 30, 116, 107, 73, 48, 72], ⟨267, true, (186707/1000000)⟩⟩, ⟨.polynomial 46, [109, 120, 27, 107, 54, 64, 93], ⟨168, true, (9153/62500)⟩⟩, ⟨.polynomial 16, [113, 0, 106, 108, 110, 101, 74], ⟨568, true, (64697/500000)⟩⟩, ⟨.polynomial 67, [104, 109, 34, 102, 24, 1, 75], ⟨678, true, (57149/500000)⟩⟩, ⟨.polynomial 49, [112, 98, 101, 59, 17, 4, 83], ⟨178, true, (15017/125000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (15017/125000)⟩, ⟨678, true, (57149/500000)⟩, ⟨568, true, (64697/500000)⟩, ⟨168, true, (9153/62500)⟩, ⟨267, true, (186707/1000000)⟩, ⟨578, true, (53317/500000)⟩, ⟨257, true, (59347/500000)⟩, ⟨379, true, (2003/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨178, true, (15017/125000)⟩, ⟨678, true, (57149/500000)⟩, ⟨568, true, (64697/500000)⟩, ⟨168, true, (9153/62500)⟩, ⟨267, true, (186707/1000000)⟩, ⟨578, true, (53317/500000)⟩, ⟨257, true, (59347/500000)⟩, ⟨379, true, (2003/15625)⟩, ⟨49, true, (36891/125000)⟩, ⟨47, true, (244773/1000000)⟩, ⟨235, true, (132327/500000)⟩, ⟨78, true, (10343/40000)⟩, ⟨26, true, (83339/500000)⟩, ⟨256, true, (74717/500000)⟩, ⟨46, true, (169557/1000000)⟩, ⟨489, true, (145861/1000000)⟩, ⟨689, true, (31727/250000)⟩, ⟨189, true, (102129/1000000)⟩, ⟨139, true, (1949/15625)⟩, ⟨14, true, (36917/125000)⟩, ⟨45, true, (13673/62500)⟩, ⟨136, true, (109603/1000000)⟩, ⟨239, true, (100919/500000)⟩, ⟨36, true, (130667/1000000)⟩, ⟨389, true, (62489/200000)⟩, ⟨349, true, (198497/500000)⟩, ⟨347, true, (37137/100000)⟩, ⟨128, true, (251329/500000)⟩, ⟨125, true, (199629/500000)⟩, ⟨15, true, (356027/1000000)⟩, ⟨137, true, (208321/1000000)⟩, ⟨127, true, (23503/125000)⟩, ⟨347, false, (278643/500000)⟩, ⟨37, true, (195479/500000)⟩, ⟨269, true, (7979/40000)⟩, ⟨17, true, (170027/1000000)⟩, ⟨126, true, (52687/200000)⟩, ⟨478, true, (125159/1000000)⟩, ⟨146, true, (246073/1000000)⟩, ⟨13, true, (44443/125000)⟩, ⟨589, true, (292367/1000000)⟩, ⟨258, true, (371589/1000000)⟩, ⟨245, true, (18699/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 36, 37, 38, 40, 41, 42, 47, 50, 55, 58, 59, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [28, 63, 27, 65, 41, 64, 48], ⟨279, true, (71469/500000)⟩⟩, ⟨.polynomial 51, [92, 18, 30, 25, 40, 41, 53], ⟨89, true, (307227/1000000)⟩⟩, ⟨.polynomial 52, [14, 90, 83], ⟨28, true, (176339/500000)⟩⟩, ⟨.polynomial 18, [26, 17, 82], ⟨34, true, (49153/125000)⟩⟩, ⟨.polynomial 53, [10, 35, 71], ⟨125, true, (199859/500000)⟩⟩, ⟨.polynomial 54, [18, 86, 7], ⟨258, true, (92957/250000)⟩⟩, ⟨.polynomial 55, [42, 87, 9], ⟨128, true, (502883/1000000)⟩⟩, ⟨.polynomial 74, [11, 88, 8], ⟨278, true, (78801/200000)⟩⟩]
def state50 : List Endpoint := [⟨278, true, (78801/200000)⟩, ⟨128, true, (502883/1000000)⟩, ⟨258, true, (92957/250000)⟩, ⟨125, true, (199859/500000)⟩, ⟨34, true, (49153/125000)⟩, ⟨28, true, (176339/500000)⟩, ⟨89, true, (307227/1000000)⟩, ⟨279, true, (71469/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 56, [89, 42, 24], ⟨289, true, (419383/1000000)⟩⟩, ⟨.polynomial 62, [88, 30, 47], ⟨134, true, (112169/250000)⟩⟩, ⟨.polynomial 21, [31, 85, 13], ⟨138, true, (349051/1000000)⟩⟩, ⟨.polynomial 69, [78, 16, 11], ⟨158, true, (31977/100000)⟩⟩, ⟨.polynomial 63, [17, 77, 75], ⟨589, true, (146317/500000)⟩⟩, ⟨.polynomial 23, [42], ⟨13, true, (356027/1000000)⟩⟩, ⟨.polynomial 24, [4], ⟨145, false, (137831/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [77, 96, 103, 27, 35, 57, 86], ⟨456, true, (26299/200000)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (26299/200000)⟩, ⟨145, false, (137831/250000)⟩, ⟨13, true, (356027/1000000)⟩, ⟨589, true, (146317/500000)⟩, ⟨158, true, (31977/100000)⟩, ⟨138, true, (349051/1000000)⟩, ⟨134, true, (112169/250000)⟩, ⟨289, true, (419383/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [78, 97, 104, 28, 35, 101, 62], ⟨146, true, (49247/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [79, 98, 105, 29, 28, 9], ⟨678, true, (14289/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [80, 99, 106, 30, 16, 9], ⟨689, true, (1591/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [79, 94, 107, 42, 28, 45, 56], ⟨467, true, (185633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [80, 95, 108, 43, 28, 45, 35], ⟨469, true, (4241/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [81, 96, 109, 44, 50, 98, 9], ⟨156, true, (180231/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [78, 89, 53, 28, 105, 93, 68], ⟨478, true, (31301/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [55, 3, 99, 102, 19, 56], ⟨36, true, (8179/62500)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (8179/62500)⟩, ⟨478, true, (31301/250000)⟩, ⟨156, true, (180231/500000)⟩, ⟨469, true, (4241/20000)⟩, ⟨467, true, (185633/1000000)⟩, ⟨689, true, (1591/12500)⟩, ⟨678, true, (14289/125000)⟩, ⟨146, true, (49247/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [56, 4, 100, 103, 10, 43, 59], ⟨16, true, (50579/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 5, 101, 104, 69, 110, 56], ⟨126, true, (13197/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [58, 6, 102, 105, 16, 56], ⟨136, true, (109639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [59, 7, 103, 106, 70, 97], ⟨146, false, (464839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [60, 8, 104, 107, 46, 97, 92], ⟨169, true, (103571/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [81, 96, 59, 74, 80, 78], ⟨378, false, (282289/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [80, 95, 37, 75, 16, 59, 119], ⟨17, true, (21283/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [1, 13, 106, 107, 53, 30, 22], ⟨269, true, (200401/1000000)⟩⟩]
def state53 : List Endpoint := [⟨269, true, (200401/1000000)⟩, ⟨17, true, (21283/125000)⟩, ⟨378, false, (282289/500000)⟩, ⟨169, true, (103571/1000000)⟩, ⟨146, false, (464839/1000000)⟩, ⟨136, true, (109639/1000000)⟩, ⟨126, true, (13197/50000)⟩, ⟨16, true, (50579/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨269, true, (200401/1000000)⟩, ⟨17, true, (21283/125000)⟩, ⟨378, false, (282289/500000)⟩, ⟨169, true, (103571/1000000)⟩, ⟨146, false, (464839/1000000)⟩, ⟨136, true, (109639/1000000)⟩, ⟨126, true, (13197/50000)⟩, ⟨16, true, (50579/200000)⟩, ⟨36, true, (8179/62500)⟩, ⟨478, true, (31301/250000)⟩, ⟨156, true, (180231/500000)⟩, ⟨469, true, (4241/20000)⟩, ⟨467, true, (185633/1000000)⟩, ⟨689, true, (1591/12500)⟩, ⟨678, true, (14289/125000)⟩, ⟨146, true, (49247/200000)⟩, ⟨456, true, (26299/200000)⟩, ⟨145, false, (137831/250000)⟩, ⟨13, true, (356027/1000000)⟩, ⟨589, true, (146317/500000)⟩, ⟨138, true, (349051/1000000)⟩, ⟨128, true, (502883/1000000)⟩, ⟨258, true, (92957/250000)⟩, ⟨125, true, (199859/500000)⟩, ⟨34, true, (49153/125000)⟩, ⟨28, true, (176339/500000)⟩, ⟨89, true, (307227/1000000)⟩, ⟨178, true, (15017/125000)⟩, ⟨568, true, (64697/500000)⟩, ⟨168, true, (9153/62500)⟩, ⟨578, true, (53317/500000)⟩, ⟨257, true, (59347/500000)⟩, ⟨235, true, (132327/500000)⟩, ⟨26, true, (83339/500000)⟩, ⟨46, true, (169557/1000000)⟩, ⟨139, true, (1949/15625)⟩, ⟨245, true, (18699/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27, 28, 29, 30, 32, 34, 35, 37, 38, 42, 44, 46, 50, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 61, 64, 66, 24, 85, 18], ⟨37, true, (48949/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [18, 62, 65, 67, 82, 33, 39], ⟨237, true, (269493/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 63, 66, 68, 49, 39], ⟨347, false, (278547/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [44, 60, 62, 33, 26, 24, 79], ⟨127, true, (188379/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [45, 61, 63, 34, 75, 24, 39], ⟨137, true, (208489/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [46, 62, 64, 35, 15, 34, 8], ⟨167, true, (14347/100000)⟩⟩, ⟨.polynomial 57, [14, 40, 79], ⟨34, true, (393421/1000000)⟩⟩, ⟨.polynomial 70, [15, 89, 76], ⟨38, true, (4951/15625)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (4951/15625)⟩, ⟨34, true, (393421/1000000)⟩, ⟨167, true, (14347/100000)⟩, ⟨137, true, (208489/1000000)⟩, ⟨127, true, (188379/1000000)⟩, ⟨347, false, (278547/500000)⟩, ⟨237, true, (269493/1000000)⟩, ⟨37, true, (48949/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 28, [92, 9, 69], ⟨15, true, (44533/125000)⟩⟩, ⟨.polynomial 29, [40, 5, 70], ⟨125, true, (400073/1000000)⟩⟩, ⟨.polynomial 30, [16, 85, 39], ⟨128, true, (125847/250000)⟩⟩, ⟨.polynomial 31, [86, 11, 24], ⟨289, true, (420681/1000000)⟩⟩, ⟨.polynomial 64, [85, 17, 27], ⟨134, true, (224437/500000)⟩⟩, ⟨.polynomial 32, [86, 83, 25], ⟨347, true, (371633/1000000)⟩⟩, ⟨.polynomial 33, [87, 82, 25], ⟨349, true, (7961/20000)⟩⟩, ⟨.polynomial 34, [85, 84, 29], ⟨378, true, (37539/125000)⟩⟩]
def state55 : List Endpoint := [⟨378, true, (37539/125000)⟩, ⟨349, true, (7961/20000)⟩, ⟨347, true, (371633/1000000)⟩, ⟨134, true, (224437/500000)⟩, ⟨289, true, (420681/1000000)⟩, ⟨128, true, (125847/250000)⟩, ⟨125, true, (400073/1000000)⟩, ⟨15, true, (44533/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [85, 84, 29], ⟨389, true, (979/3125)⟩⟩, ⟨.polynomial 35, [10, 87, 16, 90, 14], ⟨36, true, (16381/125000)⟩⟩, ⟨.polynomial 71, [99, 53, 56, 3, 55], ⟨239, true, (101149/500000)⟩⟩, ⟨.polynomial 37, [6, 89, 92, 14, 16], ⟨136, true, (54869/500000)⟩⟩, ⟨.polynomial 4, [105, 87, 11, 94, 66], ⟨45, true, (109401/500000)⟩⟩, ⟨.polynomial 39, [39, 88, 12, 8, 67], ⟨14, true, (295779/1000000)⟩⟩, ⟨.polynomial 40, [40, 82, 105, 93, 75], ⟨139, true, (31201/250000)⟩⟩, ⟨.polynomial 59, [12, 81, 99, 50, 72], ⟨189, true, (1598/15625)⟩⟩]
def state56 : List Endpoint := [⟨189, true, (1598/15625)⟩, ⟨139, true, (31201/250000)⟩, ⟨14, true, (295779/1000000)⟩, ⟨45, true, (109401/500000)⟩, ⟨136, true, (54869/500000)⟩, ⟨239, true, (101149/500000)⟩, ⟨36, true, (16381/125000)⟩, ⟨389, true, (979/3125)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 65, [106, 12, 50, 99, 80], ⟨689, true, (31877/250000)⟩⟩, ⟨.polynomial 10, [104, 107, 65, 58, 102, 32, 73], ⟨46, true, (84967/500000)⟩⟩, ⟨.polynomial 43, [101, 25, 108, 24, 51, 96, 28], ⟨26, true, (166991/1000000)⟩⟩, ⟨.polynomial 72, [26, 67, 11, 5, 19, 91, 64], ⟨78, true, (259113/1000000)⟩⟩, ⟨.polynomial 60, [99, 106, 18, 101, 66, 44, 32], ⟨235, true, (264937/1000000)⟩⟩, ⟨.polynomial 12, [114, 93, 20, 15, 47, 95, 75], ⟨47, true, (30629/125000)⟩⟩, ⟨.polynomial 14, [14, 90, 87, 101, 13, 91, 72], ⟨379, true, (128319/1000000)⟩⟩, ⟨.polynomial 45, [117, 61, 20, 115, 56, 92, 83], ⟨257, true, (118901/1000000)⟩⟩]
def state57 : List Endpoint := [⟨257, true, (118901/1000000)⟩, ⟨379, true, (128319/1000000)⟩, ⟨47, true, (30629/125000)⟩, ⟨235, true, (264937/1000000)⟩, ⟨78, true, (259113/1000000)⟩, ⟨26, true, (166991/1000000)⟩, ⟨46, true, (84967/500000)⟩, ⟨689, true, (31877/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨257, true, (118901/1000000)⟩, ⟨379, true, (128319/1000000)⟩, ⟨47, true, (30629/125000)⟩, ⟨235, true, (264937/1000000)⟩, ⟨78, true, (259113/1000000)⟩, ⟨26, true, (166991/1000000)⟩, ⟨46, true, (84967/500000)⟩, ⟨689, true, (31877/250000)⟩, ⟨189, true, (1598/15625)⟩, ⟨139, true, (31201/250000)⟩, ⟨14, true, (295779/1000000)⟩, ⟨45, true, (109401/500000)⟩, ⟨136, true, (54869/500000)⟩, ⟨239, true, (101149/500000)⟩, ⟨36, true, (16381/125000)⟩, ⟨389, true, (979/3125)⟩, ⟨378, true, (37539/125000)⟩, ⟨347, true, (371633/1000000)⟩, ⟨128, true, (125847/250000)⟩, ⟨125, true, (400073/1000000)⟩, ⟨15, true, (44533/125000)⟩, ⟨167, true, (14347/100000)⟩, ⟨137, true, (208489/1000000)⟩, ⟨127, true, (188379/1000000)⟩, ⟨347, false, (278547/500000)⟩, ⟨37, true, (48949/125000)⟩, ⟨269, true, (200401/1000000)⟩, ⟨17, true, (21283/125000)⟩, ⟨126, true, (13197/50000)⟩, ⟨478, true, (31301/250000)⟩, ⟨467, true, (185633/1000000)⟩, ⟨146, true, (49247/200000)⟩, ⟨13, true, (356027/1000000)⟩, ⟨589, true, (146317/500000)⟩, ⟨258, true, (92957/250000)⟩, ⟨568, true, (64697/500000)⟩, ⟨245, true, (18699/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 38, 41, 44, 47, 50, 51, 54, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 61, [40, 0, 18, 66, 77, 61, 51], ⟨578, true, (106753/1000000)⟩⟩, ⟨.polynomial 73, [82, 22, 80, 71, 39, 31, 38], ⟨267, true, (93429/500000)⟩⟩, ⟨.polynomial 46, [73, 84, 22, 71, 34, 37, 57], ⟨168, true, (458/3125)⟩⟩, ⟨.polynomial 16, [77, 0, 70, 72, 74, 65, 40], ⟨568, true, (129413/1000000)⟩⟩, ⟨.polynomial 67, [68, 73, 26, 66, 21, 1, 41], ⟨678, true, (114431/1000000)⟩⟩, ⟨.polynomial 49, [76, 62, 65, 21, 14, 4, 49], ⟨178, true, (120203/1000000)⟩⟩, ⟨.polynomial 50, [25, 63, 24, 65, 40, 64, 48], ⟨279, true, (71569/500000)⟩⟩, ⟨.polynomial 51, [92, 15, 27, 22, 39, 40, 53], ⟨89, true, (308007/1000000)⟩⟩]
def state58 : List Endpoint := [⟨89, true, (308007/1000000)⟩, ⟨279, true, (71569/500000)⟩, ⟨178, true, (120203/1000000)⟩, ⟨678, true, (114431/1000000)⟩, ⟨568, true, (129413/1000000)⟩, ⟨168, true, (458/3125)⟩, ⟨267, true, (93429/500000)⟩, ⟨578, true, (106753/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 52, [13, 90, 83], ⟨28, true, (352991/1000000)⟩⟩, ⟨.polynomial 18, [23, 15, 82], ⟨34, true, (196991/500000)⟩⟩, ⟨.polynomial 53, [10, 33, 71], ⟨125, true, (10007/25000)⟩⟩, ⟨.polynomial 55, [39, 86, 8], ⟨128, true, (1007/2000)⟩⟩, ⟨.polynomial 74, [10, 87, 7], ⟨278, true, (394289/1000000)⟩⟩, ⟨.polynomial 56, [88, 39, 20], ⟨289, true, (420909/1000000)⟩⟩, ⟨.polynomial 62, [87, 26, 45], ⟨134, true, (448973/1000000)⟩⟩, ⟨.polynomial 21, [27, 84, 12], ⟨138, true, (174649/500000)⟩⟩]
def state59 : List Endpoint := [⟨138, true, (174649/500000)⟩, ⟨134, true, (448973/1000000)⟩, ⟨289, true, (420909/1000000)⟩, ⟨278, true, (394289/1000000)⟩, ⟨128, true, (1007/2000)⟩, ⟨125, true, (10007/25000)⟩, ⟨34, true, (196991/500000)⟩, ⟨28, true, (352991/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [77, 15, 10], ⟨158, true, (79989/250000)⟩⟩, ⟨.polynomial 63, [16, 76, 74], ⟨589, true, (292753/1000000)⟩⟩, ⟨.polynomial 23, [38], ⟨13, true, (44533/125000)⟩⟩, ⟨.polynomial 24, [4], ⟨145, false, (551027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [76, 95, 102, 25, 31, 56, 85], ⟨456, true, (131501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 96, 103, 26, 31, 100, 61], ⟨146, true, (30789/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [78, 97, 104, 27, 26, 9], ⟨678, true, (14307/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [79, 98, 105, 28, 15, 9], ⟨689, true, (31921/250000)⟩⟩]
def state60 : List Endpoint := [⟨689, true, (31921/250000)⟩, ⟨678, true, (14307/125000)⟩, ⟨146, true, (30789/125000)⟩, ⟨456, true, (131501/1000000)⟩, ⟨145, false, (551027/1000000)⟩, ⟨13, true, (44533/125000)⟩, ⟨589, true, (292753/1000000)⟩, ⟨158, true, (79989/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 93, 106, 38, 26, 41, 53], ⟨467, true, (185749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 94, 107, 39, 45, 96, 8], ⟨156, true, (577/1600)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [76, 87, 49, 26, 103, 91, 66], ⟨478, true, (15653/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [51, 2, 97, 100, 17, 52], ⟨36, true, (131141/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [52, 3, 98, 101, 9, 38, 55], ⟨16, true, (126617/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [53, 4, 99, 102, 67, 108, 52], ⟨126, true, (264163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [54, 5, 100, 103, 15, 52], ⟨136, true, (21951/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [55, 6, 101, 104, 68, 95], ⟨146, false, (464751/1000000)⟩⟩]
def state61 : List Endpoint := [⟨146, false, (464751/1000000)⟩, ⟨136, true, (21951/200000)⟩, ⟨126, true, (264163/1000000)⟩, ⟨16, true, (126617/500000)⟩, ⟨36, true, (131141/1000000)⟩, ⟨478, true, (15653/125000)⟩, ⟨156, true, (577/1600)⟩, ⟨467, true, (185749/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨146, false, (464751/1000000)⟩, ⟨136, true, (21951/200000)⟩, ⟨126, true, (264163/1000000)⟩, ⟨16, true, (126617/500000)⟩, ⟨36, true, (131141/1000000)⟩, ⟨478, true, (15653/125000)⟩, ⟨156, true, (577/1600)⟩, ⟨467, true, (185749/1000000)⟩, ⟨689, true, (31921/250000)⟩, ⟨678, true, (14307/125000)⟩, ⟨146, true, (30789/125000)⟩, ⟨456, true, (131501/1000000)⟩, ⟨145, false, (551027/1000000)⟩, ⟨13, true, (44533/125000)⟩, ⟨589, true, (292753/1000000)⟩, ⟨138, true, (174649/500000)⟩, ⟨289, true, (420909/1000000)⟩, ⟨128, true, (1007/2000)⟩, ⟨125, true, (10007/25000)⟩, ⟨34, true, (196991/500000)⟩, ⟨28, true, (352991/1000000)⟩, ⟨89, true, (308007/1000000)⟩, ⟨279, true, (71569/500000)⟩, ⟨178, true, (120203/1000000)⟩, ⟨568, true, (129413/1000000)⟩, ⟨168, true, (458/3125)⟩, ⟨578, true, (106753/1000000)⟩, ⟨257, true, (118901/1000000)⟩, ⟨379, true, (128319/1000000)⟩, ⟨235, true, (264937/1000000)⟩, ⟨26, true, (166991/1000000)⟩, ⟨46, true, (84967/500000)⟩, ⟨139, true, (31201/250000)⟩, ⟨239, true, (101149/500000)⟩, ⟨15, true, (44533/125000)⟩, ⟨137, true, (208489/1000000)⟩, ⟨347, false, (278547/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨127, false, (1778931/3137500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 35, 37, 38, 41, 45, 52, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [36, 7, 70, 73, 32, 63, 58], ⟨169, true, (25901/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [47, 62, 36, 40, 46, 44], ⟨378, false, (70567/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 61, 30, 41, 15, 36, 85], ⟨17, true, (85189/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,9, true⟩, [1, 12, 72, 73, 36, 25, 19], ⟨269, true, (200891/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 65, 68, 70, 23, 89, 17], ⟨37, true, (48987/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [17, 66, 69, 71, 86, 34, 43], ⟨237, true, (269683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 67, 70, 72, 53, 43], ⟨347, false, (278503/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [48, 64, 66, 33, 25, 24, 83], ⟨127, true, (23567/125000)⟩⟩]
def state62 : List Endpoint := [⟨127, true, (23567/125000)⟩, ⟨347, false, (278503/500000)⟩, ⟨237, true, (269683/1000000)⟩, ⟨37, true, (48987/125000)⟩, ⟨269, true, (200891/1000000)⟩, ⟨17, true, (85189/500000)⟩, ⟨378, false, (70567/125000)⟩, ⟨169, true, (25901/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 65, 67, 34, 79, 23, 40], ⟨137, true, (208571/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [50, 66, 68, 35, 15, 34, 8], ⟨167, true, (14353/100000)⟩⟩, ⟨.polynomial 57, [14, 41, 83], ⟨34, true, (15763/40000)⟩⟩, ⟨.polynomial 70, [15, 93, 80], ⟨38, true, (317141/1000000)⟩⟩, ⟨.polynomial 28, [96, 9, 73], ⟨15, true, (178189/500000)⟩⟩, ⟨.polynomial 29, [40, 5, 74], ⟨125, true, (400437/1000000)⟩⟩, ⟨.polynomial 30, [16, 89, 39], ⟨128, true, (503723/1000000)⟩⟩, ⟨.polynomial 31, [90, 11, 23], ⟨289, true, (16863/40000)⟩⟩]
def state63 : List Endpoint := [⟨289, true, (16863/40000)⟩, ⟨128, true, (503723/1000000)⟩, ⟨125, true, (400437/1000000)⟩, ⟨15, true, (178189/500000)⟩, ⟨38, true, (317141/1000000)⟩, ⟨34, true, (15763/40000)⟩, ⟨167, true, (14353/100000)⟩, ⟨137, true, (208571/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 64, [89, 17, 26], ⟨134, true, (449067/1000000)⟩⟩, ⟨.polynomial 32, [90, 87, 24], ⟨347, true, (371749/1000000)⟩⟩, ⟨.polynomial 34, [88, 87, 27], ⟨378, true, (37557/125000)⟩⟩, ⟨.polynomial 58, [88, 87, 27], ⟨389, true, (78421/250000)⟩⟩, ⟨.polynomial 35, [9, 90, 15, 93, 13], ⟨36, true, (32807/250000)⟩⟩, ⟨.polynomial 37, [4, 91, 94, 12, 14], ⟨136, true, (109801/1000000)⟩⟩, ⟨.polynomial 39, [35, 89, 9, 5, 68], ⟨14, true, (36999/125000)⟩⟩, ⟨.polynomial 40, [36, 83, 106, 94, 76], ⟨139, true, (62419/500000)⟩⟩]
def state64 : List Endpoint := [⟨139, true, (62419/500000)⟩, ⟨14, true, (36999/125000)⟩, ⟨136, true, (109801/1000000)⟩, ⟨36, true, (32807/250000)⟩, ⟨389, true, (78421/250000)⟩, ⟨378, true, (37557/125000)⟩, ⟨347, true, (371749/1000000)⟩, ⟨134, true, (449067/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 59, [9, 82, 100, 47, 73], ⟨189, true, (51169/500000)⟩⟩, ⟨.polynomial 65, [107, 9, 46, 100, 81], ⟨689, true, (127801/1000000)⟩⟩, ⟨.polynomial 10, [105, 108, 66, 56, 103, 29, 74], ⟨46, true, (2658/15625)⟩⟩, ⟨.polynomial 66, [101, 29, 94, 107, 98, 105, 64], ⟨256, true, (149559/1000000)⟩⟩, ⟨.polynomial 43, [103, 23, 110, 22, 48, 98, 26], ⟨26, true, (167137/1000000)⟩⟩, ⟨.polynomial 72, [24, 69, 10, 6, 17, 93, 66], ⟨78, true, (25937/100000)⟩⟩, ⟨.polynomial 60, [101, 108, 16, 103, 68, 41, 30], ⟨235, true, (33133/125000)⟩⟩, ⟨.polynomial 12, [116, 95, 18, 13, 44, 97, 77], ⟨47, true, (7661/31250)⟩⟩]
def state65 : List Endpoint := [⟨47, true, (7661/31250)⟩, ⟨235, true, (33133/125000)⟩, ⟨78, true, (25937/100000)⟩, ⟨26, true, (167137/1000000)⟩, ⟨256, true, (149559/1000000)⟩, ⟨46, true, (2658/15625)⟩, ⟨689, true, (127801/1000000)⟩, ⟨189, true, (51169/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨47, true, (7661/31250)⟩, ⟨235, true, (33133/125000)⟩, ⟨78, true, (25937/100000)⟩, ⟨26, true, (167137/1000000)⟩, ⟨256, true, (149559/1000000)⟩, ⟨46, true, (2658/15625)⟩, ⟨689, true, (127801/1000000)⟩, ⟨189, true, (51169/500000)⟩, ⟨139, true, (62419/500000)⟩, ⟨14, true, (36999/125000)⟩, ⟨136, true, (109801/1000000)⟩, ⟨36, true, (32807/250000)⟩, ⟨389, true, (78421/250000)⟩, ⟨378, true, (37557/125000)⟩, ⟨347, true, (371749/1000000)⟩, ⟨128, true, (503723/1000000)⟩, ⟨15, true, (178189/500000)⟩, ⟨167, true, (14353/100000)⟩, ⟨137, true, (208571/1000000)⟩, ⟨127, true, (23567/125000)⟩, ⟨347, false, (278503/500000)⟩, ⟨37, true, (48987/125000)⟩, ⟨269, true, (200891/1000000)⟩, ⟨126, true, (264163/1000000)⟩, ⟨478, true, (15653/125000)⟩, ⟨467, true, (185749/1000000)⟩, ⟨146, true, (30789/125000)⟩, ⟨13, true, (44533/125000)⟩, ⟨589, true, (292753/1000000)⟩, ⟨28, true, (352991/1000000)⟩, ⟨568, true, (129413/1000000)⟩, ⟨578, true, (106753/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (321200918117/605000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 22, 23, 24, 25, 27, 28, 34, 37, 39, 42, 45, 46, 52, 56, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 14, [13, 52, 49, 63, 12, 53, 37], ⟨379, true, (128381/1000000)⟩⟩, ⟨.polynomial 45, [79, 32, 16, 77, 30, 54, 46], ⟨257, true, (23799/200000)⟩⟩, ⟨.polynomial 61, [37, 0, 17, 60, 71, 55, 46], ⟨578, true, (13351/125000)⟩⟩, ⟨.polynomial 73, [76, 20, 74, 65, 36, 28, 35], ⟨267, true, (93463/500000)⟩⟩, ⟨.polynomial 46, [67, 78, 20, 65, 31, 34, 51], ⟨168, true, (29323/200000)⟩⟩, ⟨.polynomial 16, [71, 0, 64, 66, 68, 59, 37], ⟨568, true, (129423/1000000)⟩⟩, ⟨.polynomial 67, [62, 67, 24, 60, 20, 1, 38], ⟨678, true, (114493/1000000)⟩⟩, ⟨.polynomial 49, [70, 56, 59, 20, 15, 4, 46], ⟨178, true, (60117/500000)⟩⟩]
def state66 : List Endpoint := [⟨178, true, (60117/500000)⟩, ⟨678, true, (114493/1000000)⟩, ⟨568, true, (129423/1000000)⟩, ⟨168, true, (29323/200000)⟩, ⟨267, true, (93463/500000)⟩, ⟨578, true, (13351/125000)⟩, ⟨257, true, (23799/200000)⟩, ⟨379, true, (128381/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 51, [85, 15, 24, 20, 35, 36, 49], ⟨89, true, (308379/1000000)⟩⟩, ⟨.polynomial 52, [12, 83, 76], ⟨28, true, (353137/1000000)⟩⟩, ⟨.polynomial 18, [21, 15, 75], ⟨34, true, (19717/50000)⟩⟩, ⟨.polynomial 53, [9, 30, 64], ⟨125, true, (400531/1000000)⟩⟩, ⟨.polynomial 54, [16, 79, 6], ⟨258, true, (185991/500000)⟩⟩, ⟨.polynomial 55, [36, 80, 8], ⟨128, true, (251889/500000)⟩⟩, ⟨.polynomial 74, [10, 81, 7], ⟨278, true, (394419/1000000)⟩⟩, ⟨.polynomial 56, [82, 37, 21], ⟨289, true, (105423/250000)⟩⟩]
def state67 : List Endpoint := [⟨289, true, (105423/250000)⟩, ⟨278, true, (394419/1000000)⟩, ⟨128, true, (251889/500000)⟩, ⟨258, true, (185991/500000)⟩, ⟨125, true, (400531/1000000)⟩, ⟨34, true, (19717/50000)⟩, ⟨28, true, (353137/1000000)⟩, ⟨89, true, (308379/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 62, [81, 26, 42], ⟨134, true, (449113/1000000)⟩⟩, ⟨.polynomial 69, [70, 14, 9], ⟨158, true, (160021/500000)⟩⟩, ⟨.polynomial 23, [34], ⟨13, true, (178189/500000)⟩⟩, ⟨.polynomial 24, [2], ⟨145, false, (550887/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 87, 94, 23, 29, 91, 55], ⟨146, true, (4927/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [69, 88, 95, 24, 23, 6], ⟨678, true, (28631/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [70, 89, 96, 25, 13, 6], ⟨689, true, (127887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [69, 84, 97, 34, 23, 37, 47], ⟨467, true, (92901/500000)⟩⟩]
def state68 : List Endpoint := [⟨467, true, (92901/500000)⟩, ⟨689, true, (127887/1000000)⟩, ⟨678, true, (28631/250000)⟩, ⟨146, true, (4927/20000)⟩, ⟨145, false, (550887/1000000)⟩, ⟨13, true, (178189/500000)⟩, ⟨158, true, (160021/500000)⟩, ⟨134, true, (449113/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨467, true, (92901/500000)⟩, ⟨689, true, (127887/1000000)⟩, ⟨678, true, (28631/250000)⟩, ⟨146, true, (4927/20000)⟩, ⟨145, false, (550887/1000000)⟩, ⟨13, true, (178189/500000)⟩, ⟨158, true, (160021/500000)⟩, ⟨134, true, (449113/1000000)⟩, ⟨128, true, (251889/500000)⟩, ⟨258, true, (185991/500000)⟩, ⟨125, true, (400531/1000000)⟩, ⟨34, true, (19717/50000)⟩, ⟨28, true, (353137/1000000)⟩, ⟨168, true, (29323/200000)⟩, ⟨578, true, (13351/125000)⟩, ⟨257, true, (23799/200000)⟩, ⟨379, true, (128381/1000000)⟩, ⟨235, true, (33133/125000)⟩, ⟨46, true, (2658/15625)⟩, ⟨139, true, (62419/500000)⟩, ⟨36, true, (32807/250000)⟩, ⟨15, true, (178189/500000)⟩, ⟨137, true, (208571/1000000)⟩, ⟨127, true, (23567/125000)⟩, ⟨347, false, (278503/500000)⟩, ⟨37, true, (48987/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 19, 21, 22, 23, 25, 29, 32, 35, 40, 42, 43, 44, 45, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [40, 53, 65, 20, 21, 55, 6], ⟨156, true, (180351/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [38, 46, 24, 16, 61, 50, 30], ⟨478, true, (125233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [26, 2, 56, 59, 13, 27], ⟨36, true, (131273/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [27, 3, 57, 60, 30, 65, 26], ⟨126, true, (132131/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [28, 4, 58, 61, 11, 26], ⟨136, true, (109809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [29, 5, 59, 62, 24, 52, 47], ⟨169, true, (5181/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [41, 51, 28, 34, 40, 38], ⟨378, false, (112903/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 50, 23, 35, 12, 28, 73], ⟨17, true, (85217/500000)⟩⟩]
def state69 : List Endpoint := [⟨17, true, (85217/500000)⟩, ⟨378, false, (112903/200000)⟩, ⟨169, true, (5181/50000)⟩, ⟨136, true, (109809/1000000)⟩, ⟨126, true, (132131/500000)⟩, ⟨36, true, (131273/1000000)⟩, ⟨478, true, (125233/1000000)⟩, ⟨156, true, (180351/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [12, 53, 56, 58, 19, 76, 13], ⟨37, true, (392041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [13, 54, 57, 59, 73, 26, 36], ⟨237, true, (269769/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [14, 55, 58, 60, 46, 36], ⟨347, false, (139241/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [41, 52, 54, 25, 21, 19, 70], ⟨127, true, (94303/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [42, 53, 55, 26, 11, 25, 6], ⟨167, true, (3589/25000)⟩⟩, ⟨.polynomial 57, [10, 31, 70], ⟨34, true, (78877/200000)⟩⟩, ⟨.polynomial 28, [81, 6, 59], ⟨15, true, (178217/500000)⟩⟩, ⟨.polynomial 29, [30, 3, 60], ⟨125, true, (400601/1000000)⟩⟩]
def state70 : List Endpoint := [⟨125, true, (400601/1000000)⟩, ⟨15, true, (178217/500000)⟩, ⟨34, true, (78877/200000)⟩, ⟨167, true, (3589/25000)⟩, ⟨127, true, (94303/500000)⟩, ⟨347, false, (139241/250000)⟩, ⟨237, true, (269769/1000000)⟩, ⟨37, true, (392041/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 30, [12, 74, 29], ⟨128, true, (503877/1000000)⟩⟩, ⟨.polynomial 64, [74, 12, 20], ⟨134, true, (449159/1000000)⟩⟩, ⟨.polynomial 32, [75, 72, 18], ⟨347, true, (185901/500000)⟩⟩, ⟨.polynomial 34, [73, 72, 21], ⟨378, true, (75131/250000)⟩⟩, ⟨.polynomial 58, [73, 72, 21], ⟨389, true, (313887/1000000)⟩⟩, ⟨.polynomial 35, [7, 75, 12, 78, 10], ⟨36, true, (65657/500000)⟩⟩, ⟨.polynomial 39, [27, 73, 7, 4, 57], ⟨14, true, (148047/500000)⟩⟩, ⟨.polynomial 43, [81, 14, 88, 13, 35, 77, 16], ⟨26, true, (33441/200000)⟩⟩]
def state71 : List Endpoint := [⟨26, true, (33441/200000)⟩, ⟨14, true, (148047/500000)⟩, ⟨36, true, (65657/500000)⟩, ⟨389, true, (313887/1000000)⟩, ⟨378, true, (75131/250000)⟩, ⟨347, true, (185901/500000)⟩, ⟨134, true, (449159/1000000)⟩, ⟨128, true, (503877/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨26, true, (33441/200000)⟩, ⟨14, true, (148047/500000)⟩, ⟨36, true, (65657/500000)⟩, ⟨389, true, (313887/1000000)⟩, ⟨378, true, (75131/250000)⟩, ⟨347, true, (185901/500000)⟩, ⟨128, true, (503877/1000000)⟩, ⟨125, true, (400601/1000000)⟩, ⟨15, true, (178217/500000)⟩, ⟨167, true, (3589/25000)⟩, ⟨347, false, (139241/250000)⟩, ⟨17, true, (85217/500000)⟩, ⟨478, true, (125233/1000000)⟩, ⟨467, true, (92901/500000)⟩, ⟨13, true, (178189/500000)⟩, ⟨258, true, (185991/500000)⟩, ⟨28, true, (353137/1000000)⟩, ⟨578, true, (13351/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨148, true, (87497/500000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 22, 24, 29, 33, 36, 38, 50, 51, 52, 53, 55, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 12, [50, 34, 8, 5, 14, 35, 24], ⟨47, true, (24521/100000)⟩⟩, ⟨.polynomial 14, [5, 32, 29, 39, 4, 33, 23], ⟨379, true, (128411/1000000)⟩⟩, ⟨.polynomial 45, [53, 19, 8, 51, 18, 34, 28], ⟨257, true, (119039/1000000)⟩⟩, ⟨.polynomial 61, [24, 0, 9, 38, 45, 35, 28], ⟨578, true, (106833/1000000)⟩⟩, ⟨.polynomial 73, [50, 13, 48, 41, 23, 17, 22], ⟨267, true, (186959/1000000)⟩⟩, ⟨.polynomial 17, [55, 34, 13, 3, 19, 35, 29], ⟨79, true, (146233/1000000)⟩⟩, ⟨.polynomial 50, [13, 34, 12, 36, 21, 35, 28], ⟨279, true, (143269/1000000)⟩⟩, ⟨.polynomial 52, [7, 54, 48], ⟨28, true, (70641/200000)⟩⟩]
def state72 : List Endpoint := [⟨28, true, (70641/200000)⟩, ⟨279, true, (143269/1000000)⟩, ⟨79, true, (146233/1000000)⟩, ⟨267, true, (186959/1000000)⟩, ⟨578, true, (106833/1000000)⟩, ⟨257, true, (119039/1000000)⟩, ⟨379, true, (128411/1000000)⟩, ⟨47, true, (24521/100000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [10, 55, 44], ⟨38, true, (158657/500000)⟩⟩, ⟨.polynomial 19, [58, 3, 39], ⟨59, true, (332233/1000000)⟩⟩, ⟨.polynomial 20, [30, 8, 40], ⟨359, true, (92671/250000)⟩⟩, ⟨.polynomial 63, [7, 41, 39], ⟨589, true, (292833/1000000)⟩⟩, ⟨.polynomial 23, [20], ⟨13, true, (178217/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [40, 49, 60, 15, 12, 18, 25], ⟨467, true, (92913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [41, 50, 61, 16, 4, 3, 2], ⟨569, true, (62443/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [25, 1, 52, 55, 2, 16, 26], ⟨16, true, (253473/1000000)⟩⟩]
def state73 : List Endpoint := [⟨16, true, (253473/1000000)⟩, ⟨569, true, (62443/200000)⟩, ⟨467, true, (92913/500000)⟩, ⟨13, true, (178217/500000)⟩, ⟨589, true, (292833/1000000)⟩, ⟨359, true, (92671/250000)⟩, ⟨59, true, (332233/1000000)⟩, ⟨38, true, (158657/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨16, true, (253473/1000000)⟩, ⟨569, true, (62443/200000)⟩, ⟨467, true, (92913/500000)⟩, ⟨13, true, (178217/500000)⟩, ⟨38, true, (158657/500000)⟩, ⟨28, true, (70641/200000)⟩, ⟨279, true, (143269/1000000)⟩, ⟨79, true, (146233/1000000)⟩, ⟨267, true, (186959/1000000)⟩, ⟨379, true, (128411/1000000)⟩, ⟨26, true, (33441/200000)⟩, ⟨347, true, (185901/500000)⟩, ⟨15, true, (178217/500000)⟩, ⟨347, false, (139241/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 7, 8, 9, 10, 11, 14, 16, 21, 24, 26, 34, 36, 39, 46, 47, 48, 49, 50, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [13, 2, 22, 24, 14, 21], ⟨146, false, (464691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [17, 18, 10, 16, 4, 13, 32], ⟨17, true, (8523/50000)⟩⟩]
def state74 : List Endpoint := [⟨17, true, (8523/50000)⟩, ⟨146, false, (464691/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-158657/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-178217/500000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-62443/200000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-253473/1000000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-8523/50000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-185901/500000),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-186959/1000000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-146233/1000000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation27
def factor27 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (1,0,2,6,4) true (103774969/100000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-57305869/100000000),[5]), ((57305869/100000000),[0]), ((103774969/100000000),[5, 6]), ((-103774969/100000000),[0, 6])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-70641/200000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor36 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-143269/1000000),[])]
def factor40 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor43 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (158657/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((158657/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (178217/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((178217/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (62443/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((62443/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (253473/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((253473/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (8523/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((8523/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (185901/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((185901/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (186959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((186959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (146233/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((146233/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 6 4 true (3049/10000) (4089/10000) (3049/10000) (103774969/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,6) true (4089/10000) (33441/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨26, true, (33441/200000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨246, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (464691/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((464691/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (70641/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((70641/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (143269/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((143269/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((212659/1000000),(88391/200000)), ((142207/1000000),(7759/20000)), ((297181/500000),(838579/1000000)), ((140921/250000),(98751/125000)), ((297181/500000),(838579/1000000)), ((31459/50000),(433317/500000)), ((138053/250000),(164073/200000)), ((20903/100000),(405239/1000000)), ((284519/1000000),(286423/500000)), ((338539/500000),(169679/200000)), ((49551/62500),1), ((106939/500000),(249921/500000)), ((142207/1000000),(372783/1000000)), ((399533/500000),1)]

def box0 : Box := [((31/251),(117459/250000)), ((31/251),(558181/1000000)), ((529671/1000000),(433099/500000)), ((99951/200000),(220/251)), ((529671/1000000),(220/251)), ((132541/250000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((733137/1000000),1), ((90721/500000),(558181/1000000)), ((31/251),(227813/500000)), ((686381/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(90721/500000)⟩, ⟨1,0,false,(117459/250000)⟩, ⟨1,5,true,(132541/250000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨3,3,true,(99951/200000)⟩, ⟨3,11,false,(558181/1000000)⟩, ⟨4,2,false,(433099/500000)⟩, ⟨4,10,true,(733137/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(117459/250000)), ((31/251),(558181/1000000)), ((529671/1000000),(433099/500000)), ((99951/200000),(220/251)), ((529671/1000000),(220/251)), ((132541/250000),(220/251)), ((70301/200000),(433099/500000)), ((6261/50000),(292683/500000)), ((113189/500000),(152647/250000)), ((34259/62500),(220/251)), ((733137/1000000),1), ((90721/500000),(558181/1000000)), ((31/251),(227813/500000)), ((87809/125000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(87809/125000)⟩, ⟨6,7,true,(6261/50000)⟩, ⟨7,6,false,(433099/500000)⟩, ⟨8,7,false,(292683/500000)⟩, ⟨9,6,true,(168311/500000)⟩, ⟨10,8,true,(113189/500000)⟩, ⟨11,8,false,(152647/250000)⟩, ⟨12,6,true,(70301/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6261/50000),(117459/250000)), ((31/251),(558181/1000000)), ((529671/1000000),(433099/500000)), ((99951/200000),(43739/50000)), ((529671/1000000),(433099/500000)), ((132541/250000),(220/251)), ((35483/100000),(433099/500000)), ((6261/50000),(510221/1000000)), ((58657/250000),(152647/250000)), ((151149/250000),(220/251)), ((733137/1000000),1), ((90721/500000),(558181/1000000)), ((31/251),(227813/500000)), ((87809/125000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(176297/500000)⟩, ⟨14,9,true,(151149/250000)⟩, ⟨15,7,false,(510221/1000000)⟩, ⟨16,6,true,(35483/100000)⟩, ⟨17,8,true,(58657/250000)⟩, ⟨18,4,false,(433099/500000)⟩, ⟨19,0,true,(6261/50000)⟩, ⟨20,3,false,(43739/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((6261/50000),(463707/1000000)), ((15509/125000),(28351/62500)), ((529671/1000000),(433099/500000)), ((108063/200000),(433099/500000)), ((66379/125000),(433099/500000)), ((132541/250000),(43739/50000)), ((35483/100000),(433099/500000)), ((6261/50000),(510221/1000000)), ((58657/250000),(152647/250000)), ((151149/250000),(220/251)), ((733137/1000000),1), ((90721/500000),(558181/1000000)), ((15509/125000),(227813/500000)), ((87809/125000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(43739/50000)⟩, ⟨22,12,true,(15509/125000)⟩, ⟨23,1,true,(15509/125000)⟩, ⟨24,3,false,(433099/500000)⟩, ⟨25,0,false,(463707/1000000)⟩, ⟨25,4,true,(66379/125000)⟩, ⟨26,1,false,(28351/62500)⟩, ⟨26,3,true,(108063/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((18303/100000),(463707/1000000)), ((134441/1000000),(28351/62500)), ((66379/125000),(433099/500000)), ((108063/200000),(433099/500000)), ((66379/125000),(433099/500000)), ((108063/200000),(43739/50000)), ((138053/250000),(433099/500000)), ((6261/50000),(510221/1000000)), ((58657/250000),(152647/250000)), ((151149/250000),(220/251)), ((733137/1000000),1), ((18803/100000),(558181/1000000)), ((15509/125000),(410697/1000000)), ((87809/125000),1)]
def cutGroup4 : List Cut := [⟨27,12,false,(410697/1000000)⟩, ⟨28,5,true,(108063/200000)⟩, ⟨29,2,true,(66379/125000)⟩, ⟨30,6,true,(138053/250000)⟩, ⟨31,0,true,(25063/200000)⟩, ⟨32,0,true,(18303/100000)⟩, ⟨33,1,true,(134441/1000000)⟩, ⟨0,11,true,(18803/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((18303/100000),(57911/125000)), ((134441/1000000),(28351/62500)), ((66379/125000),(431433/500000)), ((108063/200000),(104087/125000)), ((66379/125000),(433099/500000)), ((297261/500000),(872909/1000000)), ((138053/250000),(433099/500000)), ((6261/50000),(510221/1000000)), ((58657/250000),(152647/250000)), ((151149/250000),(220/251)), ((740199/1000000),1), ((18803/100000),(543863/1000000)), ((134441/1000000),(410697/1000000)), ((87809/125000),1)]
def cutGroup5 : List Cut := [⟨1,0,false,(57911/125000)⟩, ⟨1,5,true,(297261/500000)⟩, ⟨34,12,true,(134441/1000000)⟩, ⟨3,11,false,(543863/1000000)⟩, ⟨4,2,false,(431433/500000)⟩, ⟨4,10,true,(740199/1000000)⟩, ⟨35,3,false,(104087/125000)⟩, ⟨5,5,false,(872909/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((18303/100000),(57911/125000)), ((134441/1000000),(28351/62500)), ((66379/125000),(431433/500000)), ((108063/200000),(104087/125000)), ((66379/125000),(433099/500000)), ((297261/500000),(872909/1000000)), ((138053/250000),(104401/125000)), ((15959/125000),(510221/1000000)), ((123543/500000),(150139/250000)), ((654967/1000000),(872909/1000000)), ((740199/1000000),1), ((18803/100000),(543863/1000000)), ((134441/1000000),(410697/1000000)), ((764821/1000000),1)]
def cutGroup6 : List Cut := [⟨5,13,true,(764821/1000000)⟩, ⟨6,7,true,(15959/125000)⟩, ⟨7,6,false,(42787/50000)⟩, ⟨36,6,false,(104401/125000)⟩, ⟨37,9,false,(872909/1000000)⟩, ⟨10,8,true,(123543/500000)⟩, ⟨11,8,false,(150139/250000)⟩, ⟨14,9,true,(654967/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((18303/100000),(57911/125000)), ((134441/1000000),(28351/62500)), ((66379/125000),(42787/50000)), ((108063/200000),(104087/125000)), ((66379/125000),(42787/50000)), ((297261/500000),(435533/500000)), ((138053/250000),(104401/125000)), ((198199/1000000),(464537/1000000)), ((276657/1000000),(150139/250000)), ((654967/1000000),(872909/1000000)), ((740199/1000000),1), ((18803/100000),(543863/1000000)), ((134441/1000000),(410697/1000000)), ((764821/1000000),1)]
def cutGroup7 : List Cut := [⟨15,7,false,(464537/1000000)⟩, ⟨38,7,true,(198199/1000000)⟩, ⟨17,8,true,(16041/62500)⟩, ⟨39,8,true,(276657/1000000)⟩, ⟨18,4,false,(431433/500000)⟩, ⟨40,2,false,(42787/50000)⟩, ⟨41,4,false,(42787/50000)⟩, ⟨21,5,false,(435533/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((18303/100000),(454943/1000000)), ((135167/1000000),(428213/1000000)), ((66379/125000),(42787/50000)), ((27527/50000),(104087/125000)), ((570923/1000000),(42787/50000)), ((297261/500000),(435533/500000)), ((138053/250000),(104401/125000)), ((198199/1000000),(464537/1000000)), ((276657/1000000),(150139/250000)), ((654967/1000000),(872909/1000000)), ((740199/1000000),1), ((18803/100000),(543863/1000000)), ((135167/1000000),(50243/125000)), ((764821/1000000),1)]
def cutGroup8 : List Cut := [⟨22,12,true,(135167/1000000)⟩, ⟨23,1,true,(135167/1000000)⟩, ⟨24,4,true,(108063/200000)⟩, ⟨25,0,false,(454943/1000000)⟩, ⟨25,4,true,(570923/1000000)⟩, ⟨26,1,false,(428213/1000000)⟩, ⟨26,3,true,(27527/50000)⟩, ⟨27,12,false,(50243/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((212659/1000000),(90909/200000)), ((113/800),(428213/1000000)), ((570923/1000000),(42787/50000)), ((27527/50000),(104087/125000)), ((570923/1000000),(42787/50000)), ((31459/50000),(435533/500000)), ((138053/250000),(104401/125000)), ((198199/1000000),(464537/1000000)), ((276657/1000000),(150139/250000)), ((654967/1000000),(872909/1000000)), ((740199/1000000),1), ((106939/500000),(540873/1000000)), ((113/800),(50243/125000)), ((764821/1000000),1)]
def cutGroup9 : List Cut := [⟨42,11,false,(540873/1000000)⟩, ⟨29,2,true,(570923/1000000)⟩, ⟨32,0,true,(212659/1000000)⟩, ⟨33,1,true,(113/800)⟩, ⟨0,11,true,(106939/500000)⟩, ⟨1,0,false,(90909/200000)⟩, ⟨1,5,true,(31459/50000)⟩, ⟨34,12,true,(113/800)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((212659/1000000),(90909/200000)), ((113/800),(428213/1000000)), ((570923/1000000),(424857/500000)), ((27527/50000),(98751/125000)), ((570923/1000000),(42787/50000)), ((31459/50000),(434919/500000)), ((138053/250000),(164073/200000)), ((198199/1000000),(464537/1000000)), ((276657/1000000),(150139/250000)), ((654967/1000000),(434919/500000)), ((49551/62500),1), ((106939/500000),(253903/500000)), ((113/800),(50243/125000)), ((399533/500000),1)]
def cutGroup10 : List Cut := [⟨3,11,false,(253903/500000)⟩, ⟨4,2,false,(424857/500000)⟩, ⟨4,10,true,(49551/62500)⟩, ⟨35,3,false,(98751/125000)⟩, ⟨5,5,false,(434919/500000)⟩, ⟨5,13,true,(399533/500000)⟩, ⟨36,6,false,(164073/200000)⟩, ⟨37,9,false,(434919/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((212659/1000000),(90909/200000)), ((113/800),(428213/1000000)), ((570923/1000000),(424857/500000)), ((27527/50000),(98751/125000)), ((570923/1000000),(424857/500000)), ((31459/50000),(434919/500000)), ((138053/250000),(164073/200000)), ((20903/100000),(405239/1000000)), ((284519/1000000),(286423/500000)), ((338539/500000),(169679/200000)), ((49551/62500),1), ((106939/500000),(253903/500000)), ((113/800),(50243/125000)), ((399533/500000),1)]
def cutGroup11 : List Cut := [⟨11,8,false,(573513/1000000)⟩, ⟨43,9,false,(169679/200000)⟩, ⟨14,9,true,(338539/500000)⟩, ⟨44,8,false,(286423/500000)⟩, ⟨15,7,false,(405239/1000000)⟩, ⟨38,7,true,(20903/100000)⟩, ⟨39,8,true,(284519/1000000)⟩, ⟨18,4,false,(424857/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((212659/1000000),(88391/200000)), ((142207/1000000),(7759/20000)), ((570923/1000000),(838579/1000000)), ((27527/50000),(98751/125000)), ((297181/500000),(838579/1000000)), ((31459/50000),(433317/500000)), ((138053/250000),(164073/200000)), ((20903/100000),(405239/1000000)), ((284519/1000000),(286423/500000)), ((338539/500000),(169679/200000)), ((49551/62500),1), ((106939/500000),(253903/500000)), ((142207/1000000),(50243/125000)), ((399533/500000),1)]
def cutGroup12 : List Cut := [⟨40,2,false,(838579/1000000)⟩, ⟨41,4,false,(838579/1000000)⟩, ⟨21,5,false,(433317/500000)⟩, ⟨22,12,true,(142207/1000000)⟩, ⟨23,1,true,(142207/1000000)⟩, ⟨25,0,false,(88391/200000)⟩, ⟨25,4,true,(297181/500000)⟩, ⟨26,1,false,(7759/20000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨26,3,true,(140921/250000)⟩, ⟨27,12,false,(372783/1000000)⟩, ⟨42,11,false,(249921/500000)⟩, ⟨29,2,true,(297181/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact coordinate_bounds p hbox hs hstate74


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (2,7,5) false, Bracket.fact (1,7,8) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-9745368177/200000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-265492771171/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-17871115581/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6325695367/31250000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-76624469983/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((14029528011/200000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-120292256871/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((18350445331/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-9222177683/50000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-86517794423/500000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-67213268651/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-45426768779/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-5379/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-28332448627/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((10649588369/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb19 := (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨145, false, (53217946273/125000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨378, false, (62376724477/125000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨347, false, (294459849877/500000000000)⟩, ⟨134, false, (205272604347/250000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨127, false, (493854106891/1000000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨124, false, (427868623209/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨234, false, (17191857843/31250000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨14, false, (26159/40000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨34, false, (733824936687/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨12, false, (202967681/800000000)⟩, ⟨25, false, (117421547939/200000000000)⟩, ⟨24, false, (11539643227/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (4046774067/12500000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (71782053727/125000000000)⟩, ⟨345, true, (161421/1000000)⟩, ⟨289, true, (163379271391/500000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (9222177683/50000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (4266938829/10000000000)⟩, ⟨249, true, (31101108783/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨245, true, (32006185621/125000000000)⟩, ⟨239, true, (20617101399/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (383390909299/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (34160700559/125000000000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (266175063313/1000000000000)⟩, ⟨39, true, (275102302867/1000000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (265492771171/1000000000000)⟩, ⟨35, true, (297181/500000)⟩, ⟨34, true, (8425898421/20000000000)⟩, ⟨29, true, (56816389331/500000000000)⟩, ⟨26, true, (58012490579/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (47672366029/200000000000)⟩, ⟨24, true, (10503088487/40000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (289934158299/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((289934158299/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,9) false (28109229873/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((28109229873/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (359541767929/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((359541767929/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (168136606383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((168136606383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (53217946273/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((53217946273/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (63164405951/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((63164405951/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (62376724477/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((62376724477/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (40539173331/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((40539173331/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (174093/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((174093/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (202819/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((202819/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (838579/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((838579/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (19071101681/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((19071101681/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (294459849877/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((294459849877/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (205272604347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((205272604347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (202819/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((202819/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (101809201257/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((101809201257/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (493854106891/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((493854106891/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (76108699291/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((76108699291/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (389240206393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((389240206393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (427868623209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((427868623209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (30146023049/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((30146023049/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (17191857843/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((17191857843/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (26159/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((26159/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (137070556713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((137070556713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (393308236361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((393308236361/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (21936388061/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((21936388061/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (26159/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((26159/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (490497822573/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((490497822573/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (733824936687/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((733824936687/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (9288245233/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((9288245233/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (202967681/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((202967681/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (117421547939/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((117421547939/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (11539643227/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((11539643227/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (4046774067/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-4046774067/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (297181/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-297181/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (71782053727/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-71782053727/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (161421/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-161421/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (163379271391/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-163379271391/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (9222177683/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-9222177683/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4266938829/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4266938829/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (31101108783/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-31101108783/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (1509427067/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-1509427067/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (32006185621/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-32006185621/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,9) true (20617101399/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-20617101399/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (383390909299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-383390909299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (34160700559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-34160700559/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (266175063313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-266175063313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (275102302867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-275102302867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (265492771171/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-265492771171/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (297181/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-297181/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (8425898421/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-8425898421/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (56816389331/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-56816389331/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (58012490579/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-58012490579/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (47672366029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-47672366029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (10503088487/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10503088487/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 3 4 5 1 7
def clause : Clause := [[(1,[145, 237]), (-1,[157, 234]), (-1,[147, 235]), (-1,[457, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 0 2 6 8
def clause : Clause := [[(1,[26, 378]), (-1,[268, 37]), (-1,[68, 237]), (-1,[28, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1708249/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨1,0,2,5,8⟩
def clause : Clause := [[(-1,[12, 158]), (-1,[15, 128]), (1,[18, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨8,0,2,4,6⟩
def clause : Clause := [[(1,[28, 468]), (-1,[48, 268]), (-1,[68, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 7 0 4 6 8
def clause : Clause := [[(1,[46, 378]), (-1,[468, 37]), (-1,[68, 347]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 7 0 2 1 8
def clause : Clause := [[(-1,[12, 578]), (-1,[128, 57]), (1,[18, 257]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,4,5,1,8⟩
def clause : Clause := [[(-1,[456, 168]), (1,[146, 568]), (-1,[468, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 6 0 4 1 8
def clause : Clause := [[(-1,[14, 268]), (-1,[148, 26]), (-1,[18, 246]), (1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 8 0 2 5 1
def clause : Clause := [[(1,[25, 168]), (-1,[125, 68]), (-1,[15, 268]), (-1,[12, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(1,[45, 146]), (-1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,0,2,3,8⟩
def clause : Clause := [[(1,[26, 368]), (-1,[36, 268]), (-1,[68, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [[(-1,[145, 268]), (-1,[158, 246]), (1,[148, 256]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 6 2 4 5 8
def clause : Clause := [[(-1,[245, 168]), (-1,[458, 126]), (1,[258, 146]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C111

namespace C112
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 4 1 6 8
def clause : Clause := [[(1,[146, 58]), (-1,[168, 45]), (-1,[468, 15]), (-1,[148, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 4 5 0 2 6 8
def clause : Clause := [[(-1,[26, 458]), (-1,[268, 45]), (-1,[68, 245]), (1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(-1,[25, 789]), (-1,[258, 79]), (1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(-1,[13]), (1,[16]), (1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,2,5,1,8⟩
def clause : Clause := [[(-1,[256, 168]), (1,[126, 568]), (-1,[268, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 1 3 4 6 7
def clause : Clause := [[(-1,[346, 17]), (-1,[467, 13]), (-1,[367, 14]), (1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (103/200) (61/125) (1708249/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (103/200) (266175063313/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,0) true (266175063313/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 0 false
              [(-1,[0, 4]), (1,[3, 4]), (1,[0]), (-1,[])] ((-266175063313/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,0,2) true (61/125) (47672366029/200000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,0,2) true (47672366029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 0 2 false
              [(1,[0, 1]), (-1,[0, 4]), (-1,[1])] ((-47672366029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    signed_clause hs C111.terms (by
      have h := p.upper_area.2
      norm_num [C111.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [84, 70, 58], ⟨28, true, (37753/125000)⟩⟩, ⟨.polynomial 0, [30, 71, 59], ⟨26, false, (278413/1000000)⟩⟩, ⟨.polynomial 1, [27, 76, 42], ⟨17, false, (36241/100000)⟩⟩, ⟨.polynomial 2, [62, 61, 38], ⟨128, true, (370443/1000000)⟩⟩, ⟨.polynomial 3, [92, 80, 89, 85, 35], ⟨13, true, (138343/1000000)⟩⟩, ⟨.polynomial 4, [90, 78, 4, 81, 36], ⟨18, true, (40851/200000)⟩⟩, ⟨.polynomial 5, [94, 71, 91, 75, 38], ⟨123, true, (8893/62500)⟩⟩, ⟨.polynomial 6, [95, 63, 88, 76, 35], ⟨235, true, (246433/1000000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (246433/1000000)⟩, ⟨123, true, (8893/62500)⟩, ⟨18, true, (40851/200000)⟩, ⟨13, true, (138343/1000000)⟩, ⟨128, true, (370443/1000000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨28, true, (37753/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [73, 52, 71, 54, 28], ⟨148, true, (222237/1000000)⟩⟩, ⟨.polynomial 8, [90, 49, 83, 61, 34], ⟨357, true, (40317/200000)⟩⟩, ⟨.polynomial 9, [84, 49, 83, 50, 35], ⟨578, true, (29979/250000)⟩⟩, ⟨.polynomial 10, [96, 57, 87, 76, 29], ⟨14, true, (62429/250000)⟩⟩, ⟨.polynomial 11, [97, 54, 83, 77, 38], ⟨129, true, (19817/200000)⟩⟩, ⟨.polynomial 12, [8, 51, 84, 65, 38], ⟨139, true, (124253/1000000)⟩⟩, ⟨.polynomial 13, [2, 54, 90, 57, 18], ⟨17, true, (115493/1000000)⟩⟩, ⟨.polynomial 14, [80, 55, 76, 58, 19], ⟨127, true, (28137/125000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (28137/125000)⟩, ⟨17, true, (115493/1000000)⟩, ⟨139, true, (124253/1000000)⟩, ⟨129, true, (19817/200000)⟩, ⟨14, true, (62429/250000)⟩, ⟨578, true, (29979/250000)⟩, ⟨357, true, (40317/200000)⟩, ⟨148, true, (222237/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 50, 3, 59, 32], ⟨149, true, (66179/500000)⟩⟩, ⟨.polynomial 16, [72, 57, 69, 60, 21], ⟨137, true, (127637/500000)⟩⟩, ⟨.polynomial 17, [91, 76, 88, 78, 47], ⟨568, true, (26529/200000)⟩⟩, ⟨.polynomial 18, [82, 55, 76, 63, 36], ⟨489, true, (142203/1000000)⟩⟩, ⟨.polynomial 19, [86, 99, 64, 108, 83, 101, 48], ⟨258, true, (41889/125000)⟩⟩, ⟨.polynomial 20, [87, 91, 65, 105, 84, 96, 38], ⟨46, true, (72823/500000)⟩⟩, ⟨.polynomial 21, [78, 93, 68, 100, 77, 94, 32], ⟨49, true, (37561/125000)⟩⟩, ⟨.polynomial 22, [63, 92, 66, 15, 68, 16, 27], ⟨237, true, (145857/1000000)⟩⟩]
def state2 : List Endpoint := [⟨237, true, (145857/1000000)⟩, ⟨49, true, (37561/125000)⟩, ⟨46, true, (72823/500000)⟩, ⟨258, true, (41889/125000)⟩, ⟨489, true, (142203/1000000)⟩, ⟨568, true, (26529/200000)⟩, ⟨137, true, (127637/500000)⟩, ⟨149, true, (66179/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [80, 83, 70, 92, 76, 88, 37], ⟨256, true, (6759/50000)⟩⟩, ⟨.polynomial 24, [83, 105, 95, 1, 24, 76, 31], ⟨26, true, (132949/1000000)⟩⟩, ⟨.polynomial 25, [74, 64, 59, 78, 73, 66, 28], ⟨379, true, (37259/250000)⟩⟩, ⟨.polynomial 26, [114, 67, 92, 101, 112, 72, 53], ⟨257, true, (68213/500000)⟩⟩, ⟨.polynomial 27, [93, 98, 16, 86, 113, 69, 60], ⟨168, true, (76279/500000)⟩⟩, ⟨.polynomial 28, [91, 99, 6, 87, 112, 70, 61], ⟨689, true, (146957/1000000)⟩⟩, ⟨.polynomial 29, [82, 63, 68, 78, 16, 19, 38], ⟨178, true, (138033/1000000)⟩⟩, ⟨.polynomial 30, [112, 65, 107, 4, 26, 68, 41], ⟨79, true, (130843/1000000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (130843/1000000)⟩, ⟨178, true, (138033/1000000)⟩, ⟨689, true, (146957/1000000)⟩, ⟨168, true, (76279/500000)⟩, ⟨257, true, (68213/500000)⟩, ⟨379, true, (37259/250000)⟩, ⟨26, true, (132949/1000000)⟩, ⟨256, true, (6759/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [93, 65, 28, 69, 11, 66, 34], ⟨279, true, (29287/200000)⟩⟩, ⟨.polynomial 32, [7, 103, 91], ⟨28, true, (318949/1000000)⟩⟩, ⟨.polynomial 33, [108, 19, 74], ⟨15, true, (301493/1000000)⟩⟩, ⟨.polynomial 34, [109, 3, 72], ⟨59, true, (316843/1000000)⟩⟩, ⟨.polynomial 35, [8, 20, 76], ⟨125, true, (227261/500000)⟩⟩, ⟨.polynomial 36, [12, 95, 18], ⟨258, true, (14433/40000)⟩⟩, ⟨.polynomial 37, [88, 87, 8], ⟨389, true, (332957/1000000)⟩⟩, ⟨.polynomial 38, [79, 28, 8], ⟨158, true, (350949/1000000)⟩⟩]
def state4 : List Endpoint := [⟨158, true, (350949/1000000)⟩, ⟨389, true, (332957/1000000)⟩, ⟨258, true, (14433/40000)⟩, ⟨125, true, (227261/500000)⟩, ⟨59, true, (316843/1000000)⟩, ⟨15, true, (301493/1000000)⟩, ⟨28, true, (318949/1000000)⟩, ⟨279, true, (29287/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [109], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 40, [6], ⟨13, true, (301493/1000000)⟩⟩, ⟨.polynomial 41, [88], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,3, true⟩, [72, 101, 113, 17, 131, 70], ⟨36, false, (275427/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,1, false⟩, [73, 102, 114, 18, 74, 66], ⟨16, false, (442861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [74, 103, 115, 19, 130, 60], ⟨126, false, (469649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 104, 116, 20, 123, 112, 90], ⟨456, true, (16033/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 105, 117, 21, 35, 112, 38], ⟨146, true, (304143/1000000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (304143/1000000)⟩, ⟨456, true, (16033/100000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301493/1000000)⟩, ⟨123, true, (279/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨146, true, (304143/1000000)⟩, ⟨456, true, (16033/100000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301493/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (350949/1000000)⟩, ⟨389, true, (332957/1000000)⟩, ⟨258, true, (14433/40000)⟩, ⟨125, true, (227261/500000)⟩, ⟨59, true, (316843/1000000)⟩, ⟨15, true, (301493/1000000)⟩, ⟨28, true, (318949/1000000)⟩, ⟨279, true, (29287/200000)⟩, ⟨79, true, (130843/1000000)⟩, ⟨178, true, (138033/1000000)⟩, ⟨689, true, (146957/1000000)⟩, ⟨168, true, (76279/500000)⟩, ⟨257, true, (68213/500000)⟩, ⟨379, true, (37259/250000)⟩, ⟨26, true, (132949/1000000)⟩, ⟨49, true, (37561/125000)⟩, ⟨46, true, (72823/500000)⟩, ⟨489, true, (142203/1000000)⟩, ⟨137, true, (127637/500000)⟩, ⟨149, true, (66179/500000)⟩, ⟨127, true, (28137/125000)⟩, ⟨17, true, (115493/1000000)⟩, ⟨139, true, (124253/1000000)⟩, ⟨129, true, (19817/200000)⟩, ⟨357, true, (40317/200000)⟩, ⟨148, true, (222237/1000000)⟩, ⟨235, true, (246433/1000000)⟩, ⟨18, true, (40851/200000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨145, false, (53217946273/125000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨347, false, (294459849877/500000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨127, false, (493854106891/1000000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨124, false, (427868623209/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨234, false, (17191857843/31250000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨14, false, (26159/40000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨24, false, (11539643227/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (71782053727/125000000000)⟩, ⟨345, true, (161421/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (31101108783/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨239, true, (20617101399/125000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (383390909299/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (266175063313/1000000000000)⟩, ⟨39, true, (275102302867/1000000000000)⟩, ⟨35, true, (297181/500000)⟩, ⟨34, true, (8425898421/20000000000)⟩, ⟨29, true, (56816389331/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (47672366029/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 30, 31, 32, 33, 34, 35, 38, 39, 40, 42, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 80, 81, 82, 85, 86, 88, 91, 92, 93, 94, 97, 98, 99, 100, 101, 102, 103, 104, 106, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 122, 125, 126, 129, 130, 131, 133, 134, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [64, 83, 91, 22, 23, 84, 25], ⟨469, true, (15317/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [65, 84, 92, 23, 94, 11], ⟨568, true, (149031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [63, 72, 31, 96, 8, 49], ⟨137, false, (503037/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 73, 32, 97, 27, 4, 3], ⟨467, true, (2744/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [65, 74, 33, 98, 97, 12], ⟨578, true, (12453/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 6,8, false⟩, [64, 73, 21, 99, 96, 3, 23], ⟨678, true, (115523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [63, 86, 92, 95, 37, 36, 33], ⟨169, true, (27241/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [61, 77, 35, 27, 92, 79, 40], ⟨478, true, (34467/250000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (34467/250000)⟩, ⟨169, true, (27241/250000)⟩, ⟨678, true, (115523/1000000)⟩, ⟨578, true, (12453/100000)⟩, ⟨467, true, (2744/15625)⟩, ⟨137, false, (503037/1000000)⟩, ⟨568, true, (149031/1000000)⟩, ⟨469, true, (15317/62500)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 4, 85, 88, 15, 95, 36], ⟨126, true, (300969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [58, 5, 86, 89, 97, 93, 24], ⟨269, true, (207409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [59, 6, 87, 90, 15, 81], ⟨146, false, (478599/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [58, 81, 37, 43, 113, 112, 111], ⟨27, true, (137249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [57, 80, 33, 44, 18, 25, 104], ⟨17, true, (33093/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [58, 81, 34, 45, 59, 56], ⟨378, false, (12473/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [0, 8, 90, 91, 116, 2, 28], ⟨26, true, (28673/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [1, 9, 91, 92, 21, 2, 50], ⟨16, true, (6381/31250)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (6381/31250)⟩, ⟨26, true, (28673/200000)⟩, ⟨378, false, (12473/25000)⟩, ⟨17, true, (33093/200000)⟩, ⟨27, true, (137249/1000000)⟩, ⟨146, false, (478599/1000000)⟩, ⟨269, true, (207409/1000000)⟩, ⟨126, true, (300969/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 86, 87, 89, 114, 113, 22], ⟨37, true, (391637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 87, 88, 90, 107, 51, 24], ⟨237, true, (13033/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [60, 88, 89, 91, 105, 29], ⟨127, true, (115587/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 89, 90, 92, 69, 24], ⟨347, false, (61827/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [62, 90, 91, 93, 92, 60], ⟨578, false, (192307/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, true⟩, [59, 87, 89, 16, 67, 64], ⟨378, false, (247047/500000)⟩⟩, ⟨.polynomial 42, [107, 86], ⟨48, true, (203149/1000000)⟩⟩, ⟨.polynomial 0, [8, 114, 106], ⟨28, true, (65873/200000)⟩⟩]
def state8 : List Endpoint := [⟨28, true, (65873/200000)⟩, ⟨48, true, (203149/1000000)⟩, ⟨378, false, (247047/500000)⟩, ⟨578, false, (192307/500000)⟩, ⟨347, false, (61827/125000)⟩, ⟨127, true, (115587/500000)⟩, ⟨237, true, (13033/50000)⟩, ⟨37, true, (391637/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [118, 11, 94], ⟨15, true, (70293/200000)⟩⟩, ⟨.polynomial 43, [45, 6, 95], ⟨125, true, (2303/5000)⟩⟩, ⟨.polynomial 2, [17, 109, 45], ⟨128, true, (546527/1000000)⟩⟩, ⟨.polynomial 44, [110, 17, 45], ⟨289, true, (223683/500000)⟩⟩, ⟨.polynomial 45, [108, 105, 24], ⟨347, true, (22601/62500)⟩⟩, ⟨.polynomial 46, [109, 104, 28], ⟨349, true, (13471/31250)⟩⟩, ⟨.polynomial 47, [100, 25, 47], ⟨158, true, (355563/1000000)⟩⟩, ⟨.polynomial 48, [26, 99, 97], ⟨589, true, (31053/100000)⟩⟩]
def state9 : List Endpoint := [⟨589, true, (31053/100000)⟩, ⟨158, true, (355563/1000000)⟩, ⟨349, true, (13471/31250)⟩, ⟨347, true, (22601/62500)⟩, ⟨289, true, (223683/500000)⟩, ⟨128, true, (546527/1000000)⟩, ⟨125, true, (2303/5000)⟩, ⟨15, true, (70293/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨589, true, (31053/100000)⟩, ⟨158, true, (355563/1000000)⟩, ⟨349, true, (13471/31250)⟩, ⟨347, true, (22601/62500)⟩, ⟨289, true, (223683/500000)⟩, ⟨128, true, (546527/1000000)⟩, ⟨125, true, (2303/5000)⟩, ⟨15, true, (70293/200000)⟩, ⟨28, true, (65873/200000)⟩, ⟨48, true, (203149/1000000)⟩, ⟨378, false, (247047/500000)⟩, ⟨578, false, (192307/500000)⟩, ⟨347, false, (61827/125000)⟩, ⟨237, true, (13033/50000)⟩, ⟨37, true, (391637/1000000)⟩, ⟨16, true, (6381/31250)⟩, ⟨17, true, (33093/200000)⟩, ⟨146, false, (478599/1000000)⟩, ⟨126, true, (300969/1000000)⟩, ⟨478, true, (34467/250000)⟩, ⟨169, true, (27241/250000)⟩, ⟨137, false, (503037/1000000)⟩, ⟨469, true, (15317/62500)⟩, ⟨456, true, (16033/100000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (301493/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨389, true, (332957/1000000)⟩, ⟨59, true, (316843/1000000)⟩, ⟨178, true, (138033/1000000)⟩, ⟨379, true, (37259/250000)⟩, ⟨137, true, (127637/500000)⟩, ⟨149, true, (66179/500000)⟩, ⟨357, true, (40317/200000)⟩, ⟨148, true, (222237/1000000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨145, false, (53217946273/125000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨127, false, (493854106891/1000000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨124, false, (427868623209/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨14, false, (26159/40000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨24, false, (11539643227/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (71782053727/125000000000)⟩, ⟨345, true, (161421/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (31101108783/62500000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (383390909299/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (266175063313/1000000000000)⟩, ⟨39, true, (275102302867/1000000000000)⟩, ⟨35, true, (297181/500000)⟩, ⟨34, true, (8425898421/20000000000)⟩, ⟨29, true, (56816389331/500000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 23, 24, 25, 29, 31, 33, 34, 35, 36, 37, 38, 39, 41, 44, 49, 53, 58, 59, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [94, 75, 14, 78, 12], ⟨36, true, (152851/1000000)⟩⟩, ⟨.polynomial 50, [87, 76, 14, 79, 13], ⟨236, true, (101469/1000000)⟩⟩, ⟨.polynomial 51, [81, 77, 80, 36, 14], ⟨136, true, (38993/250000)⟩⟩, ⟨.polynomial 52, [81, 36, 5, 78, 15], ⟨369, true, (54537/500000)⟩⟩, ⟨.polynomial 53, [89, 27, 88, 77, 21], ⟨245, true, (64119/250000)⟩⟩, ⟨.polynomial 9, [95, 6, 94, 75, 66], ⟨578, true, (1958/15625)⟩⟩, ⟨.polynomial 11, [102, 41, 94, 91, 68], ⟨129, true, (52341/500000)⟩⟩, ⟨.polynomial 54, [103, 8, 14, 12, 62], ⟨18, true, (14461/50000)⟩⟩]
def state10 : List Endpoint := [⟨18, true, (14461/50000)⟩, ⟨129, true, (52341/500000)⟩, ⟨578, true, (1958/15625)⟩, ⟨245, true, (64119/250000)⟩, ⟨369, true, (54537/500000)⟩, ⟨136, true, (38993/250000)⟩, ⟨236, true, (101469/1000000)⟩, ⟨36, true, (152851/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [36, 81, 15, 87, 57], ⟨14, true, (34099/100000)⟩⟩, ⟨.polynomial 12, [37, 78, 97, 85, 70], ⟨139, true, (1899/12500)⟩⟩, ⟨.polynomial 14, [95, 80, 16, 81, 54], ⟨127, true, (116251/500000)⟩⟩, ⟨.polynomial 56, [16, 78, 4, 43, 64], ⟨189, true, (132177/1000000)⟩⟩, ⟨.polynomial 57, [91, 79, 2, 83, 33], ⟨149, true, (134253/1000000)⟩⟩, ⟨.polynomial 58, [28, 94, 100, 31, 52], ⟨168, true, (84371/500000)⟩⟩, ⟨.polynomial 59, [17, 84, 50, 85, 35], ⟨457, true, (52061/500000)⟩⟩, ⟨.polynomial 60, [24, 96, 102, 98, 79], ⟨468, true, (96551/1000000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (96551/1000000)⟩, ⟨457, true, (52061/500000)⟩, ⟨168, true, (84371/500000)⟩, ⟨149, true, (134253/1000000)⟩, ⟨189, true, (132177/1000000)⟩, ⟨127, true, (116251/500000)⟩, ⟨139, true, (1899/12500)⟩, ⟨14, true, (34099/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [99, 16, 20, 88, 70], ⟨489, true, (168499/1000000)⟩⟩, ⟨.polynomial 21, [97, 105, 90, 109, 96, 48, 66], ⟨49, true, (326403/1000000)⟩⟩, ⟨.polynomial 24, [99, 32, 105, 31, 26, 93, 28], ⟨26, true, (184771/1000000)⟩⟩, ⟨.polynomial 24, [100, 33, 106, 32, 27, 94, 58], ⟨378, true, (32791/100000)⟩⟩, ⟨.polynomial 61, [4, 34, 107, 23, 29, 95, 30], ⟨46, true, (182831/1000000)⟩⟩, ⟨.polynomial 62, [97, 105, 27, 99, 50, 44, 38], ⟨235, true, (298461/1000000)⟩⟩, ⟨.polynomial 63, [115, 93, 29, 25, 50, 7, 71], ⟨47, true, (254911/1000000)⟩⟩, ⟨.polynomial 25, [3, 92, 89, 99, 53, 93, 65], ⟨379, true, (8117/50000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (8117/50000)⟩, ⟨47, true, (254911/1000000)⟩, ⟨235, true, (298461/1000000)⟩, ⟨46, true, (182831/1000000)⟩, ⟨378, true, (32791/100000)⟩, ⟨26, true, (184771/1000000)⟩, ⟨49, true, (326403/1000000)⟩, ⟨489, true, (168499/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [120, 18, 29, 114, 32, 94, 82], ⟨257, true, (71189/500000)⟩⟩, ⟨.polynomial 65, [62, 0, 30, 10, 108, 95, 81], ⟨578, true, (26759/200000)⟩⟩, ⟨.polynomial 28, [108, 113, 8, 107, 121, 10, 91], ⟨689, true, (151833/1000000)⟩⟩, ⟨.polynomial 66, [113, 47, 112, 23, 56, 49, 54], ⟨269, true, (114169/500000)⟩⟩, ⟨.polynomial 67, [107, 94, 15, 8, 18, 47, 78], ⟨178, true, (77587/500000)⟩⟩, ⟨.polynomial 68, [122, 17, 36, 59, 57, 29, 78], ⟨89, true, (86219/250000)⟩⟩, ⟨.polynomial 32, [11, 117, 111], ⟨28, true, (370771/1000000)⟩⟩, ⟨.polynomial 69, [30, 10, 109], ⟨34, true, (214341/500000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (214341/500000)⟩, ⟨28, true, (370771/1000000)⟩, ⟨89, true, (86219/250000)⟩, ⟨178, true, (77587/500000)⟩, ⟨269, true, (114169/500000)⟩, ⟨689, true, (151833/1000000)⟩, ⟨578, true, (26759/200000)⟩, ⟨257, true, (71189/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (214341/500000)⟩, ⟨28, true, (370771/1000000)⟩, ⟨89, true, (86219/250000)⟩, ⟨178, true, (77587/500000)⟩, ⟨269, true, (114169/500000)⟩, ⟨689, true, (151833/1000000)⟩, ⟨578, true, (26759/200000)⟩, ⟨257, true, (71189/500000)⟩, ⟨379, true, (8117/50000)⟩, ⟨47, true, (254911/1000000)⟩, ⟨235, true, (298461/1000000)⟩, ⟨46, true, (182831/1000000)⟩, ⟨26, true, (184771/1000000)⟩, ⟨49, true, (326403/1000000)⟩, ⟨489, true, (168499/1000000)⟩, ⟨468, true, (96551/1000000)⟩, ⟨457, true, (52061/500000)⟩, ⟨168, true, (84371/500000)⟩, ⟨149, true, (134253/1000000)⟩, ⟨127, true, (116251/500000)⟩, ⟨139, true, (1899/12500)⟩, ⟨14, true, (34099/100000)⟩, ⟨18, true, (14461/50000)⟩, ⟨129, true, (52341/500000)⟩, ⟨245, true, (64119/250000)⟩, ⟨369, true, (54537/500000)⟩, ⟨136, true, (38993/250000)⟩, ⟨236, true, (101469/1000000)⟩, ⟨36, true, (152851/1000000)⟩, ⟨347, true, (22601/62500)⟩, ⟨15, true, (70293/200000)⟩, ⟨48, true, (203149/1000000)⟩, ⟨378, false, (247047/500000)⟩, ⟨578, false, (192307/500000)⟩, ⟨347, false, (61827/125000)⟩, ⟨237, true, (13033/50000)⟩, ⟨37, true, (391637/1000000)⟩, ⟨17, true, (33093/200000)⟩, ⟨146, false, (478599/1000000)⟩, ⟨126, true, (300969/1000000)⟩, ⟨478, true, (34467/250000)⟩, ⟨469, true, (15317/62500)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨357, true, (40317/200000)⟩, ⟨148, true, (222237/1000000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨145, false, (53217946273/125000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨127, false, (493854106891/1000000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨14, false, (26159/40000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (71782053727/125000000000)⟩, ⟨345, true, (161421/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (31101108783/62500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (266175063313/1000000000000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 54, 56, 57, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120, 122, 123, 125, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [27, 89, 84], ⟨234, true, (287469/1000000)⟩⟩, ⟨.polynomial 71, [90, 43, 39], ⟨124, false, (53453/62500)⟩⟩, ⟨.polynomial 72, [91, 89, 17], ⟨248, true, (282551/1000000)⟩⟩, ⟨.polynomial 35, [10, 22, 80], ⟨125, true, (11697/25000)⟩⟩, ⟨.polynomial 73, [43, 91, 21], ⟨128, true, (562711/1000000)⟩⟩, ⟨.polynomial 74, [92, 9, 10], ⟨289, true, (473171/1000000)⟩⟩, ⟨.polynomial 75, [90, 31, 47], ⟨349, true, (223573/500000)⟩⟩, ⟨.polynomial 76, [33, 87, 24], ⟨138, true, (208857/500000)⟩⟩]
def state14 : List Endpoint := [⟨138, true, (208857/500000)⟩, ⟨349, true, (223573/500000)⟩, ⟨289, true, (473171/1000000)⟩, ⟨128, true, (562711/1000000)⟩, ⟨125, true, (11697/25000)⟩, ⟨248, true, (282551/1000000)⟩, ⟨124, false, (53453/62500)⟩, ⟨234, true, (287469/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [24, 86, 85], ⟨145, true, (145061/500000)⟩⟩, ⟨.polynomial 38, [86, 15, 12], ⟨158, true, (381969/1000000)⟩⟩, ⟨.polynomial 78, [16, 85, 83], ⟨589, true, (63959/200000)⟩⟩, ⟨.polynomial 39, [10], ⟨123, true, (287469/1000000)⟩⟩, ⟨.polynomial 40, [42], ⟨13, true, (70293/200000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (354939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [86, 101, 105, 26, 108, 38, 93], ⟨456, true, (32083/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 102, 106, 27, 36, 105, 61], ⟨146, true, (16121/50000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (16121/50000)⟩, ⟨456, true, (32083/200000)⟩, ⟨134, false, (354939/500000)⟩, ⟨13, true, (70293/200000)⟩, ⟨123, true, (287469/1000000)⟩, ⟨589, true, (63959/200000)⟩, ⟨158, true, (381969/1000000)⟩, ⟨145, true, (145061/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [88, 103, 107, 28, 47, 13], ⟨468, true, (48631/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [89, 104, 108, 29, 30, 105, 31], ⟨469, true, (133013/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [90, 105, 109, 30, 40, 13], ⟨168, true, (170601/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [91, 106, 110, 31, 21, 13], ⟨689, true, (20477/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [91, 100, 111, 48, 29, 49, 60], ⟨467, true, (202483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [92, 101, 112, 49, 51, 103, 11], ⟨156, true, (25439/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [91, 99, 59, 115, 9, 80], ⟨137, false, (494563/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [87, 100, 42, 30, 20, 102, 69], ⟨478, true, (1741/12500)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (1741/12500)⟩, ⟨137, false, (494563/1000000)⟩, ⟨156, true, (25439/62500)⟩, ⟨467, true, (202483/1000000)⟩, ⟨689, true, (20477/125000)⟩, ⟨168, true, (170601/1000000)⟩, ⟨469, true, (133013/500000)⟩, ⟨468, true, (48631/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [58, 3, 105, 108, 24, 60], ⟨36, true, (482/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 4, 106, 109, 12, 46, 62], ⟨16, true, (274611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [60, 5, 107, 110, 25, 61], ⟨236, true, (103061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [61, 6, 108, 111, 15, 117, 46], ⟨126, true, (324811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [62, 7, 109, 112, 21, 36], ⟨369, true, (57299/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [63, 8, 110, 113, 15, 107], ⟨146, false, (425443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [64, 9, 111, 114, 87, 109, 63], ⟨568, false, (307929/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,8, false⟩, [65, 10, 112, 115, 86, 77, 34], ⟨168, false, (333749/1000000)⟩⟩]
def state17 : List Endpoint := [⟨168, false, (333749/1000000)⟩, ⟨568, false, (307929/1000000)⟩, ⟨146, false, (425443/1000000)⟩, ⟨369, true, (57299/500000)⟩, ⟨126, true, (324811/1000000)⟩, ⟨236, true, (103061/1000000)⟩, ⟨16, true, (274611/1000000)⟩, ⟨36, true, (482/3125)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [66, 11, 113, 116, 52, 50, 106], ⟨169, true, (31219/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [89, 108, 41, 78, 20, 63, 125], ⟨17, true, (187771/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [87, 111, 112, 50, 34, 129, 21], ⟨37, true, (421391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [88, 112, 113, 51, 34, 45, 23], ⟨237, true, (28987/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [89, 113, 114, 52, 96, 22], ⟨347, false, (488353/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [86, 110, 112, 43, 33, 32, 60], ⟨127, true, (236391/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [87, 111, 113, 44, 120, 30, 58], ⟨137, true, (265507/1000000)⟩⟩, ⟨.polynomial 79, [14, 50, 123], ⟨34, true, (430071/1000000)⟩⟩]
def state18 : List Endpoint := [⟨34, true, (430071/1000000)⟩, ⟨137, true, (265507/1000000)⟩, ⟨127, true, (236391/1000000)⟩, ⟨347, false, (488353/1000000)⟩, ⟨237, true, (28987/100000)⟩, ⟨37, true, (421391/1000000)⟩, ⟨17, true, (187771/1000000)⟩, ⟨169, true, (31219/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨34, true, (430071/1000000)⟩, ⟨137, true, (265507/1000000)⟩, ⟨127, true, (236391/1000000)⟩, ⟨347, false, (488353/1000000)⟩, ⟨237, true, (28987/100000)⟩, ⟨37, true, (421391/1000000)⟩, ⟨17, true, (187771/1000000)⟩, ⟨169, true, (31219/250000)⟩, ⟨168, false, (333749/1000000)⟩, ⟨568, false, (307929/1000000)⟩, ⟨146, false, (425443/1000000)⟩, ⟨369, true, (57299/500000)⟩, ⟨126, true, (324811/1000000)⟩, ⟨236, true, (103061/1000000)⟩, ⟨16, true, (274611/1000000)⟩, ⟨478, true, (1741/12500)⟩, ⟨137, false, (494563/1000000)⟩, ⟨156, true, (25439/62500)⟩, ⟨467, true, (202483/1000000)⟩, ⟨689, true, (20477/125000)⟩, ⟨168, true, (170601/1000000)⟩, ⟨469, true, (133013/500000)⟩, ⟨468, true, (48631/500000)⟩, ⟨146, true, (16121/50000)⟩, ⟨456, true, (32083/200000)⟩, ⟨134, false, (354939/500000)⟩, ⟨13, true, (70293/200000)⟩, ⟨123, true, (287469/1000000)⟩, ⟨589, true, (63959/200000)⟩, ⟨158, true, (381969/1000000)⟩, ⟨145, true, (145061/500000)⟩, ⟨124, false, (53453/62500)⟩, ⟨28, true, (370771/1000000)⟩, ⟨178, true, (77587/500000)⟩, ⟨578, true, (26759/200000)⟩, ⟨257, true, (71189/500000)⟩, ⟨379, true, (8117/50000)⟩, ⟨26, true, (184771/1000000)⟩, ⟨149, true, (134253/1000000)⟩, ⟨136, true, (38993/250000)⟩, ⟨378, false, (247047/500000)⟩, ⟨578, false, (192307/500000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨357, true, (40317/200000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨127, false, (493854106891/1000000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨14, false, (26159/40000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (71782053727/125000000000)⟩, ⟨345, true, (161421/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 38, 41, 43, 46, 47, 48, 52, 58, 66, 72, 73, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 1, [90, 6, 75], ⟨15, true, (373771/1000000)⟩⟩, ⟨.polynomial 80, [14, 87, 83], ⟨234, true, (289061/1000000)⟩⟩, ⟨.polynomial 81, [88, 87, 24], ⟨248, true, (141631/500000)⟩⟩, ⟨.polynomial 43, [38, 5, 78], ⟨125, true, (471769/1000000)⟩⟩, ⟨.polynomial 2, [16, 89, 24], ⟨128, true, (147103/250000)⟩⟩, ⟨.polynomial 45, [87, 84, 23], ⟨347, true, (388483/1000000)⟩⟩, ⟨.polynomial 46, [88, 17, 27], ⟨349, true, (59203/125000)⟩⟩, ⟨.polynomial 82, [46, 85, 27], ⟨138, true, (419573/1000000)⟩⟩]
def state19 : List Endpoint := [⟨138, true, (419573/1000000)⟩, ⟨349, true, (59203/125000)⟩, ⟨347, true, (388483/1000000)⟩, ⟨128, true, (147103/250000)⟩, ⟨125, true, (471769/1000000)⟩, ⟨248, true, (141631/500000)⟩, ⟨234, true, (289061/1000000)⟩, ⟨15, true, (373771/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 83, [86, 19, 27], ⟨389, true, (185707/500000)⟩⟩, ⟨.polynomial 49, [9, 88, 14, 91, 12], ⟨36, true, (162149/1000000)⟩⟩, ⟨.polynomial 50, [8, 89, 14, 92, 13], ⟨236, true, (110249/1000000)⟩⟩, ⟨.polynomial 51, [94, 90, 93, 12, 14], ⟨136, true, (159921/1000000)⟩⟩, ⟨.polynomial 52, [94, 48, 5, 91, 15], ⟨369, true, (12111/100000)⟩⟩, ⟨.polynomial 84, [11, 89, 100, 7, 38], ⟨247, true, (92071/250000)⟩⟩, ⟨.polynomial 53, [101, 38, 100, 44, 24], ⟨245, true, (291073/1000000)⟩⟩, ⟨.polynomial 7, [102, 92, 12, 45, 78], ⟨148, true, (45887/200000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (45887/200000)⟩, ⟨245, true, (291073/1000000)⟩, ⟨247, true, (92071/250000)⟩, ⟨369, true, (12111/100000)⟩, ⟨136, true, (159921/1000000)⟩, ⟨236, true, (110249/1000000)⟩, ⟨36, true, (162149/1000000)⟩, ⟨389, true, (185707/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 85, [107, 46, 15, 100, 72], ⟨45, true, (277579/1000000)⟩⟩, ⟨.polynomial 11, [109, 55, 106, 104, 85], ⟨129, true, (13119/125000)⟩⟩, ⟨.polynomial 55, [44, 48, 17, 101, 74], ⟨14, true, (377553/1000000)⟩⟩, ⟨.polynomial 86, [45, 48, 18, 11, 75], ⟨18, true, (173551/500000)⟩⟩, ⟨.polynomial 12, [46, 94, 109, 100, 87], ⟨139, true, (80197/500000)⟩⟩, ⟨.polynomial 56, [16, 93, 3, 54, 81], ⟨189, true, (143783/1000000)⟩⟩, ⟨.polynomial 57, [105, 94, 1, 98, 38], ⟨149, true, (138147/1000000)⟩⟩, ⟨.polynomial 58, [37, 108, 111, 35, 70], ⟨168, true, (50057/250000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (50057/250000)⟩, ⟨149, true, (138147/1000000)⟩, ⟨189, true, (143783/1000000)⟩, ⟨139, true, (80197/500000)⟩, ⟨18, true, (173551/500000)⟩, ⟨14, true, (377553/1000000)⟩, ⟨129, true, (13119/125000)⟩, ⟨45, true, (277579/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 87, [110, 0, 109, 47, 66], ⟨468, true, (51747/500000)⟩⟩, ⟨.polynomial 88, [49, 1, 0, 42, 35], ⟨568, true, (17451/100000)⟩⟩, ⟨.polynomial 88, [36, 35, 50, 2, 43], ⟨468, false, (242951/1000000)⟩⟩, ⟨.polynomial 59, [21, 102, 72, 103, 43], ⟨457, true, (110959/1000000)⟩⟩, ⟨.polynomial 89, [115, 116, 12, 65, 25, 42, 87], ⟨46, true, (13531/62500)⟩⟩, ⟨.polynomial 90, [10, 114, 13, 66, 9, 115, 71], ⟨48, true, (233761/1000000)⟩⟩, ⟨.polynomial 24, [115, 35, 118, 34, 62, 109, 70], ⟨26, true, (203663/1000000)⟩⟩, ⟨.polynomial 24, [116, 36, 119, 35, 63, 110, 78], ⟨378, true, (361437/1000000)⟩⟩]
def state22 : List Endpoint := [⟨378, true, (361437/1000000)⟩, ⟨26, true, (203663/1000000)⟩, ⟨48, true, (233761/1000000)⟩, ⟨46, true, (13531/62500)⟩, ⟨457, true, (110959/1000000)⟩, ⟨468, false, (242951/1000000)⟩, ⟨568, true, (17451/100000)⟩, ⟨468, true, (51747/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [112, 118, 28, 114, 59, 56, 42], ⟨235, true, (170721/500000)⟩⟩, ⟨.polynomial 63, [124, 109, 32, 27, 59, 5, 89], ⟨47, true, (11423/40000)⟩⟩, ⟨.polynomial 25, [2, 108, 105, 114, 25, 109, 84], ⟨379, true, (3433/20000)⟩⟩, ⟨.polynomial 64, [127, 69, 30, 125, 67, 110, 99], ⟨257, true, (155429/1000000)⟩⟩, ⟨.polynomial 91, [36, 111, 119, 126, 62, 8, 104], ⟨357, true, (40491/200000)⟩⟩, ⟨.polynomial 65, [21, 1, 32, 9, 34, 112, 68], ⟨578, true, (74419/500000)⟩⟩, ⟨.polynomial 92, [34, 126, 37, 123, 130, 12, 46], ⟨25, true, (284239/1000000)⟩⟩, ⟨.polynomial 93, [16, 117, 18, 14, 32, 15, 64], ⟨689, true, (5471/31250)⟩⟩]
def state23 : List Endpoint := [⟨689, true, (5471/31250)⟩, ⟨25, true, (284239/1000000)⟩, ⟨578, true, (74419/500000)⟩, ⟨357, true, (40491/200000)⟩, ⟨257, true, (155429/1000000)⟩, ⟨379, true, (3433/20000)⟩, ⟨47, true, (11423/40000)⟩, ⟨235, true, (170721/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨689, true, (5471/31250)⟩, ⟨25, true, (284239/1000000)⟩, ⟨578, true, (74419/500000)⟩, ⟨357, true, (40491/200000)⟩, ⟨257, true, (155429/1000000)⟩, ⟨379, true, (3433/20000)⟩, ⟨47, true, (11423/40000)⟩, ⟨235, true, (170721/500000)⟩, ⟨378, true, (361437/1000000)⟩, ⟨26, true, (203663/1000000)⟩, ⟨48, true, (233761/1000000)⟩, ⟨46, true, (13531/62500)⟩, ⟨457, true, (110959/1000000)⟩, ⟨468, false, (242951/1000000)⟩, ⟨468, true, (51747/500000)⟩, ⟨168, true, (50057/250000)⟩, ⟨149, true, (138147/1000000)⟩, ⟨189, true, (143783/1000000)⟩, ⟨139, true, (80197/500000)⟩, ⟨14, true, (377553/1000000)⟩, ⟨129, true, (13119/125000)⟩, ⟨45, true, (277579/1000000)⟩, ⟨148, true, (45887/200000)⟩, ⟨245, true, (291073/1000000)⟩, ⟨247, true, (92071/250000)⟩, ⟨369, true, (12111/100000)⟩, ⟨136, true, (159921/1000000)⟩, ⟨236, true, (110249/1000000)⟩, ⟨36, true, (162149/1000000)⟩, ⟨389, true, (185707/500000)⟩, ⟨234, true, (289061/1000000)⟩, ⟨15, true, (373771/1000000)⟩, ⟨137, true, (265507/1000000)⟩, ⟨127, true, (236391/1000000)⟩, ⟨347, false, (488353/1000000)⟩, ⟨237, true, (28987/100000)⟩, ⟨37, true, (421391/1000000)⟩, ⟨17, true, (187771/1000000)⟩, ⟨169, true, (31219/250000)⟩, ⟨146, false, (425443/1000000)⟩, ⟨126, true, (324811/1000000)⟩, ⟨478, true, (1741/12500)⟩, ⟨469, true, (133013/500000)⟩, ⟨146, true, (16121/50000)⟩, ⟨134, false, (354939/500000)⟩, ⟨13, true, (70293/200000)⟩, ⟨123, true, (287469/1000000)⟩, ⟨589, true, (63959/200000)⟩, ⟨578, false, (192307/500000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (71782053727/125000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 38, 39, 41, 42, 43, 44, 45, 46, 47, 50, 52, 55, 61, 63, 65, 66, 67, 68, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 66, [30, 38, 90, 25, 46, 42, 44], ⟨269, true, (52317/200000)⟩⟩, ⟨.polynomial 67, [88, 76, 17, 9, 19, 42, 64], ⟨178, true, (164747/1000000)⟩⟩, ⟨.polynomial 68, [96, 19, 33, 31, 47, 49, 64], ⟨89, true, (25093/62500)⟩⟩, ⟨.polynomial 32, [12, 94, 91], ⟨28, true, (389663/1000000)⟩⟩, ⟨.polynomial 69, [32, 15, 90], ⟨34, true, (94329/200000)⟩⟩, ⟨.polynomial 94, [16, 55, 44], ⟨14, false, (20369/31250)⟩⟩, ⟨.polynomial 70, [33, 95, 92], ⟨234, true, (296249/1000000)⟩⟩, ⟨.polynomial 71, [96, 56, 46], ⟨124, false, (200523/250000)⟩⟩]
def state24 : List Endpoint := [⟨124, false, (200523/250000)⟩, ⟨234, true, (296249/1000000)⟩, ⟨14, false, (20369/31250)⟩, ⟨34, true, (94329/200000)⟩, ⟨28, true, (389663/1000000)⟩, ⟨89, true, (25093/62500)⟩, ⟨178, true, (164747/1000000)⟩, ⟨269, true, (52317/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 72, [97, 96, 22], ⟨248, true, (144747/500000)⟩⟩, ⟨.polynomial 35, [13, 42, 88], ⟨125, true, (24241/50000)⟩⟩, ⟨.polynomial 73, [50, 98, 25], ⟨128, true, (618039/1000000)⟩⟩, ⟨.polynomial 74, [99, 10, 11], ⟨289, true, (529657/1000000)⟩⟩, ⟨.polynomial 95, [98, 38, 55], ⟨134, true, (575341/1000000)⟩⟩, ⟨.polynomial 75, [99, 38, 55], ⟨349, true, (60017/125000)⟩⟩, ⟨.polynomial 76, [40, 96, 29], ⟨138, true, (453149/1000000)⟩⟩, ⟨.polynomial 77, [27, 95, 94], ⟨145, true, (296959/1000000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (296959/1000000)⟩, ⟨138, true, (453149/1000000)⟩, ⟨349, true, (60017/125000)⟩, ⟨134, true, (575341/1000000)⟩, ⟨289, true, (529657/1000000)⟩, ⟨128, true, (618039/1000000)⟩, ⟨125, true, (24241/50000)⟩, ⟨248, true, (144747/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 96, [55, 29, 31], ⟨148, false, (234083/500000)⟩⟩, ⟨.polynomial 38, [96, 19, 15], ⟨158, true, (81317/200000)⟩⟩, ⟨.polynomial 39, [11], ⟨123, true, (296249/1000000)⟩⟩, ⟨.polynomial 40, [50], ⟨13, true, (373771/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (703041/1000000)⟩⟩, ⟨.polynomial 41, [8], ⟨145, false, (424659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [96, 110, 113, 31, 23, 88], ⟨256, false, (99837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [97, 111, 114, 32, 44, 46, 104], ⟨456, true, (169627/1000000)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (169627/1000000)⟩, ⟨256, false, (99837/250000)⟩, ⟨145, false, (424659/1000000)⟩, ⟨134, false, (703041/1000000)⟩, ⟨13, true, (373771/1000000)⟩, ⟨123, true, (296249/1000000)⟩, ⟨158, true, (81317/200000)⟩, ⟨148, false, (234083/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 112, 115, 33, 43, 114, 46], ⟨146, true, (167029/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 113, 116, 34, 31, 49, 66], ⟨467, true, (107217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [100, 114, 117, 35, 36, 17], ⟨468, true, (104783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [101, 115, 118, 36, 24, 15], ⟨689, true, (5827/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [101, 110, 119, 56, 59, 112, 10], ⟨156, true, (426443/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [101, 108, 66, 122, 9, 91], ⟨137, false, (24539/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [97, 109, 63, 34, 21, 111, 52], ⟨478, true, (71857/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [65, 5, 114, 117, 26, 67], ⟨36, true, (85033/500000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (85033/500000)⟩, ⟨478, true, (71857/500000)⟩, ⟨137, false, (24539/50000)⟩, ⟨156, true, (426443/1000000)⟩, ⟨689, true, (5827/31250)⟩, ⟨468, true, (104783/1000000)⟩, ⟨467, true, (107217/500000)⟩, ⟨146, true, (167029/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨36, true, (85033/500000)⟩, ⟨478, true, (71857/500000)⟩, ⟨137, false, (24539/50000)⟩, ⟨156, true, (426443/1000000)⟩, ⟨689, true, (5827/31250)⟩, ⟨468, true, (104783/1000000)⟩, ⟨467, true, (107217/500000)⟩, ⟨146, true, (167029/500000)⟩, ⟨456, true, (169627/1000000)⟩, ⟨256, false, (99837/250000)⟩, ⟨145, false, (424659/1000000)⟩, ⟨134, false, (703041/1000000)⟩, ⟨13, true, (373771/1000000)⟩, ⟨123, true, (296249/1000000)⟩, ⟨158, true, (81317/200000)⟩, ⟨148, false, (234083/500000)⟩, ⟨145, true, (296959/1000000)⟩, ⟨138, true, (453149/1000000)⟩, ⟨349, true, (60017/125000)⟩, ⟨134, true, (575341/1000000)⟩, ⟨128, true, (618039/1000000)⟩, ⟨125, true, (24241/50000)⟩, ⟨124, false, (200523/250000)⟩, ⟨234, true, (296249/1000000)⟩, ⟨14, false, (20369/31250)⟩, ⟨34, true, (94329/200000)⟩, ⟨28, true, (389663/1000000)⟩, ⟨178, true, (164747/1000000)⟩, ⟨578, true, (74419/500000)⟩, ⟨357, true, (40491/200000)⟩, ⟨257, true, (155429/1000000)⟩, ⟨379, true, (3433/20000)⟩, ⟨235, true, (170721/500000)⟩, ⟨26, true, (203663/1000000)⟩, ⟨46, true, (13531/62500)⟩, ⟨457, true, (110959/1000000)⟩, ⟨168, true, (50057/250000)⟩, ⟨149, true, (138147/1000000)⟩, ⟨189, true, (143783/1000000)⟩, ⟨139, true, (80197/500000)⟩, ⟨14, true, (377553/1000000)⟩, ⟨129, true, (13119/125000)⟩, ⟨148, true, (45887/200000)⟩, ⟨15, true, (373771/1000000)⟩, ⟨137, true, (265507/1000000)⟩, ⟨127, true, (236391/1000000)⟩, ⟨347, false, (488353/1000000)⟩, ⟨237, true, (28987/100000)⟩, ⟨17, true, (187771/1000000)⟩, ⟨578, false, (192307/500000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 30, 34, 35, 36, 37, 39, 41, 43, 44, 47, 48, 49, 50, 51, 52, 54, 63, 64, 65, 66, 67, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [46, 6, 84, 87, 12, 40, 48], ⟨16, true, (19099/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [47, 7, 85, 88, 24, 48], ⟨236, true, (55809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 8, 86, 89, 15, 92, 47], ⟨126, true, (83159/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 9, 87, 90, 22, 47], ⟨136, true, (160127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [50, 10, 88, 91, 22, 35], ⟨369, true, (124123/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [51, 11, 89, 92, 16, 86], ⟨146, false, (208781/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [52, 12, 90, 93, 68, 88, 55], ⟨568, false, (76669/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,8, false⟩, [53, 13, 91, 94, 67, 49, 34], ⟨168, false, (326517/1000000)⟩⟩]
def state28 : List Endpoint := [⟨168, false, (326517/1000000)⟩, ⟨568, false, (76669/250000)⟩, ⟨146, false, (208781/500000)⟩, ⟨369, true, (124123/1000000)⟩, ⟨136, true, (160127/1000000)⟩, ⟨126, true, (83159/250000)⟩, ⟨236, true, (55809/500000)⟩, ⟨16, true, (19099/62500)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [54, 14, 92, 95, 47, 45, 85], ⟨169, true, (13119/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [70, 87, 40, 38, 21, 52, 101], ⟨17, true, (24963/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [71, 88, 41, 39, 72, 69], ⟨378, false, (24579/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 91, 92, 46, 36, 105, 23], ⟨37, true, (221757/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 92, 93, 47, 35, 44, 25], ⟨237, true, (153073/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 93, 94, 48, 78, 24], ⟨347, false, (96789/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [69, 90, 92, 42, 35, 34, 55], ⟨127, true, (49633/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 91, 93, 43, 100, 32, 54], ⟨137, true, (138473/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (138473/500000)⟩, ⟨127, true, (49633/200000)⟩, ⟨347, false, (96789/200000)⟩, ⟨237, true, (153073/500000)⟩, ⟨37, true, (221757/500000)⟩, ⟨378, false, (24579/50000)⟩, ⟨17, true, (24963/125000)⟩, ⟨169, true, (13119/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [71, 92, 94, 44, 19, 52, 7], ⟨167, true, (37923/200000)⟩⟩, ⟨.polynomial 79, [17, 51, 104], ⟨34, true, (239781/500000)⟩⟩, ⟨.polynomial 97, [18, 109, 101], ⟨38, true, (178033/500000)⟩⟩, ⟨.polynomial 1, [112, 9, 99], ⟨15, true, (48213/125000)⟩⟩, ⟨.polynomial 80, [18, 109, 107], ⟨234, true, (148809/500000)⟩⟩, ⟨.polynomial 81, [110, 109, 26], ⟨248, true, (290783/1000000)⟩⟩, ⟨.polynomial 43, [52, 7, 102], ⟨125, true, (248297/500000)⟩⟩, ⟨.polynomial 2, [20, 111, 59], ⟨128, true, (78233/125000)⟩⟩]
def state30 : List Endpoint := [⟨128, true, (78233/125000)⟩, ⟨125, true, (248297/500000)⟩, ⟨248, true, (290783/1000000)⟩, ⟨234, true, (148809/500000)⟩, ⟨15, true, (48213/125000)⟩, ⟨38, true, (178033/500000)⟩, ⟨34, true, (239781/500000)⟩, ⟨167, true, (37923/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 98, [111, 20, 31], ⟨134, true, (117437/200000)⟩⟩, ⟨.polynomial 45, [112, 109, 31], ⟨347, true, (200217/500000)⟩⟩, ⟨.polynomial 82, [22, 109, 62], ⟨138, true, (90671/200000)⟩⟩, ⟨.polynomial 83, [110, 22, 31], ⟨389, true, (403587/1000000)⟩⟩, ⟨.polynomial 49, [10, 112, 16, 115, 14], ⟨36, true, (44347/250000)⟩⟩, ⟨.polynomial 50, [8, 113, 16, 116, 15], ⟨236, true, (4641/40000)⟩⟩, ⟨.polynomial 51, [5, 114, 117, 14, 16], ⟨136, true, (8303/50000)⟩⟩, ⟨.polynomial 99, [71, 39, 65, 47, 25], ⟨45, true, (15367/50000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (15367/50000)⟩, ⟨136, true, (8303/50000)⟩, ⟨236, true, (4641/40000)⟩, ⟨36, true, (44347/250000)⟩, ⟨389, true, (403587/1000000)⟩, ⟨138, true, (90671/200000)⟩, ⟨347, true, (200217/500000)⟩, ⟨134, true, (117437/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨45, true, (15367/50000)⟩, ⟨136, true, (8303/50000)⟩, ⟨236, true, (4641/40000)⟩, ⟨36, true, (44347/250000)⟩, ⟨389, true, (403587/1000000)⟩, ⟨138, true, (90671/200000)⟩, ⟨347, true, (200217/500000)⟩, ⟨134, true, (117437/200000)⟩, ⟨128, true, (78233/125000)⟩, ⟨125, true, (248297/500000)⟩, ⟨248, true, (290783/1000000)⟩, ⟨234, true, (148809/500000)⟩, ⟨15, true, (48213/125000)⟩, ⟨38, true, (178033/500000)⟩, ⟨34, true, (239781/500000)⟩, ⟨167, true, (37923/200000)⟩, ⟨137, true, (138473/500000)⟩, ⟨127, true, (49633/200000)⟩, ⟨347, false, (96789/200000)⟩, ⟨237, true, (153073/500000)⟩, ⟨37, true, (221757/500000)⟩, ⟨378, false, (24579/50000)⟩, ⟨17, true, (24963/125000)⟩, ⟨168, false, (326517/1000000)⟩, ⟨568, false, (76669/250000)⟩, ⟨146, false, (208781/500000)⟩, ⟨126, true, (83159/250000)⟩, ⟨16, true, (19099/62500)⟩, ⟨478, true, (71857/500000)⟩, ⟨137, false, (24539/50000)⟩, ⟨156, true, (426443/1000000)⟩, ⟨467, true, (107217/500000)⟩, ⟨146, true, (167029/500000)⟩, ⟨456, true, (169627/1000000)⟩, ⟨256, false, (99837/250000)⟩, ⟨134, false, (703041/1000000)⟩, ⟨13, true, (373771/1000000)⟩, ⟨123, true, (296249/1000000)⟩, ⟨158, true, (81317/200000)⟩, ⟨148, false, (234083/500000)⟩, ⟨145, true, (296959/1000000)⟩, ⟨124, false, (200523/250000)⟩, ⟨14, false, (20369/31250)⟩, ⟨28, true, (389663/1000000)⟩, ⟨578, true, (74419/500000)⟩, ⟨357, true, (40491/200000)⟩, ⟨26, true, (203663/1000000)⟩, ⟨189, true, (143783/1000000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨17, false, (36241/100000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨245, false, (30146023049/50000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 31, 33, 34, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 54, 56, 58, 60, 61, 65, 70, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 53, [87, 33, 86, 40, 25], ⟨245, true, (31141/100000)⟩⟩, ⟨.polynomial 7, [88, 81, 11, 41, 68], ⟨148, true, (236351/1000000)⟩⟩, ⟨.polynomial 100, [9, 82, 85, 42, 41], ⟨345, true, (10977/62500)⟩⟩, ⟨.polynomial 101, [95, 50, 92, 11, 71], ⟨129, true, (109449/1000000)⟩⟩, ⟨.polynomial 55, [40, 44, 16, 11, 65], ⟨14, true, (80487/200000)⟩⟩, ⟨.polynomial 86, [41, 43, 17, 10, 66], ⟨18, true, (389743/1000000)⟩⟩, ⟨.polynomial 102, [42, 81, 95, 22, 57], ⟨139, true, (20873/125000)⟩⟩, ⟨.polynomial 57, [14, 82, 0, 86, 36], ⟨149, true, (14291/100000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (14291/100000)⟩, ⟨139, true, (20873/125000)⟩, ⟨18, true, (389743/1000000)⟩, ⟨14, true, (80487/200000)⟩, ⟨129, true, (109449/1000000)⟩, ⟨345, true, (10977/62500)⟩, ⟨148, true, (236351/1000000)⟩, ⟨245, true, (31141/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 103, [11, 93, 96, 10, 60], ⟨368, true, (9801/100000)⟩⟩, ⟨.polynomial 58, [36, 94, 97, 35, 61], ⟨168, true, (53297/250000)⟩⟩, ⟨.polynomial 87, [96, 0, 95, 42, 58], ⟨468, true, (21673/200000)⟩⟩, ⟨.polynomial 88, [44, 1, 0, 41, 36], ⟨568, true, (197273/1000000)⟩⟩, ⟨.polynomial 88, [37, 36, 45, 2, 42], ⟨468, false, (21549/100000)⟩⟩, ⟨.polynomial 59, [19, 91, 58, 92, 42], ⟨457, true, (28561/250000)⟩⟩, ⟨.polynomial 104, [57, 12, 8, 24, 78], ⟨48, true, (252221/1000000)⟩⟩, ⟨.polynomial 60, [0, 100, 103, 25, 88], ⟨468, true, (54369/500000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (54369/500000)⟩, ⟨48, true, (252221/1000000)⟩, ⟨457, true, (28561/250000)⟩, ⟨468, false, (21549/100000)⟩, ⟨568, true, (197273/1000000)⟩, ⟨468, true, (21673/200000)⟩, ⟨168, true, (53297/250000)⟩, ⟨368, true, (9801/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 89, [103, 104, 14, 62, 26, 43, 80], ⟨46, true, (237141/1000000)⟩⟩, ⟨.polynomial 90, [12, 102, 15, 63, 11, 103, 65], ⟨48, true, (1621/6250)⟩⟩, ⟨.polynomial 105, [58, 103, 56, 104, 98, 44, 52], ⟨148, true, (48261/200000)⟩⟩, ⟨.polynomial 24, [104, 39, 107, 38, 62, 100, 40], ⟨26, true, (215543/1000000)⟩⟩, ⟨.polynomial 24, [105, 40, 108, 39, 63, 101, 72], ⟨378, true, (15223/40000)⟩⟩, ⟨.polynomial 106, [41, 2, 0, 16, 34, 100, 56], ⟨78, true, (417177/1000000)⟩⟩, ⟨.polynomial 62, [104, 108, 31, 106, 59, 55, 47], ⟨235, true, (14533/40000)⟩⟩, ⟨.polynomial 63, [114, 102, 35, 29, 59, 9, 84], ⟨47, true, (37627/125000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (37627/125000)⟩, ⟨235, true, (14533/40000)⟩, ⟨78, true, (417177/1000000)⟩, ⟨378, true, (15223/40000)⟩, ⟨26, true, (215543/1000000)⟩, ⟨148, true, (48261/200000)⟩, ⟨48, true, (1621/6250)⟩, ⟨46, true, (237141/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [3, 101, 98, 106, 28, 102, 79], ⟨379, true, (89143/500000)⟩⟩, ⟨.polynomial 64, [117, 69, 33, 115, 68, 103, 93], ⟨257, true, (165581/1000000)⟩⟩, ⟨.polynomial 91, [40, 104, 33, 116, 62, 12, 68], ⟨357, true, (43543/200000)⟩⟩, ⟨.polynomial 65, [8, 1, 35, 13, 37, 105, 68], ⟨578, true, (2698/15625)⟩⟩, ⟨.polynomial 107, [27, 18, 108, 54, 38, 58, 53], ⟨258, true, (132511/250000)⟩⟩, ⟨.polynomial 108, [40, 44, 116, 110, 66, 60, 64], ⟨267, true, (3914/15625)⟩⟩, ⟨.polynomial 92, [39, 118, 42, 115, 122, 18, 53], ⟨25, true, (9609/31250)⟩⟩, ⟨.polynomial 109, [110, 22, 47, 15, 37, 21, 66], ⟨678, true, (88613/500000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (88613/500000)⟩, ⟨25, true, (9609/31250)⟩, ⟨267, true, (3914/15625)⟩, ⟨258, true, (132511/250000)⟩, ⟨578, true, (2698/15625)⟩, ⟨357, true, (43543/200000)⟩, ⟨257, true, (165581/1000000)⟩, ⟨379, true, (89143/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨678, true, (88613/500000)⟩, ⟨25, true, (9609/31250)⟩, ⟨267, true, (3914/15625)⟩, ⟨258, true, (132511/250000)⟩, ⟨578, true, (2698/15625)⟩, ⟨357, true, (43543/200000)⟩, ⟨257, true, (165581/1000000)⟩, ⟨379, true, (89143/500000)⟩, ⟨47, true, (37627/125000)⟩, ⟨235, true, (14533/40000)⟩, ⟨78, true, (417177/1000000)⟩, ⟨378, true, (15223/40000)⟩, ⟨26, true, (215543/1000000)⟩, ⟨148, true, (48261/200000)⟩, ⟨48, true, (1621/6250)⟩, ⟨46, true, (237141/1000000)⟩, ⟨468, true, (54369/500000)⟩, ⟨457, true, (28561/250000)⟩, ⟨468, false, (21549/100000)⟩, ⟨168, true, (53297/250000)⟩, ⟨368, true, (9801/100000)⟩, ⟨149, true, (14291/100000)⟩, ⟨139, true, (20873/125000)⟩, ⟨14, true, (80487/200000)⟩, ⟨129, true, (109449/1000000)⟩, ⟨345, true, (10977/62500)⟩, ⟨245, true, (31141/100000)⟩, ⟨45, true, (15367/50000)⟩, ⟨136, true, (8303/50000)⟩, ⟨236, true, (4641/40000)⟩, ⟨36, true, (44347/250000)⟩, ⟨347, true, (200217/500000)⟩, ⟨134, true, (117437/200000)⟩, ⟨128, true, (78233/125000)⟩, ⟨125, true, (248297/500000)⟩, ⟨15, true, (48213/125000)⟩, ⟨137, true, (138473/500000)⟩, ⟨127, true, (49633/200000)⟩, ⟨347, false, (96789/200000)⟩, ⟨237, true, (153073/500000)⟩, ⟨37, true, (221757/500000)⟩, ⟨17, true, (24963/125000)⟩, ⟨146, false, (208781/500000)⟩, ⟨126, true, (83159/250000)⟩, ⟨478, true, (71857/500000)⟩, ⟨146, true, (167029/500000)⟩, ⟨13, true, (373771/1000000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨135, false, (838579/1000000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨125, false, (389240206393/500000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨15, false, (21936388061/40000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 38, 39, 40, 41, 44, 48, 49, 50, 51, 52, 54, 57, 58, 60, 64, 68, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 67, [32, 71, 21, 11, 22, 44, 60], ⟨178, true, (174339/1000000)⟩⟩, ⟨.polynomial 30, [88, 73, 36, 8, 47, 74, 60], ⟨79, true, (18937/100000)⟩⟩, ⟨.polynomial 31, [36, 73, 35, 75, 5, 74, 55], ⟨279, true, (5343/25000)⟩⟩, ⟨.polynomial 32, [15, 87, 84], ⟨28, true, (401543/1000000)⟩⟩, ⟨.polynomial 69, [34, 19, 84], ⟨34, true, (507529/1000000)⟩⟩, ⟨.polynomial 94, [20, 53, 47], ⟨14, false, (311641/500000)⟩⟩, ⟨.polynomial 70, [35, 88, 86], ⟨234, true, (12081/40000)⟩⟩, ⟨.polynomial 71, [89, 54, 49], ⟨124, false, (794211/1000000)⟩⟩]
def state36 : List Endpoint := [⟨124, false, (794211/1000000)⟩, ⟨234, true, (12081/40000)⟩, ⟨14, false, (311641/500000)⟩, ⟨34, true, (507529/1000000)⟩, ⟨28, true, (401543/1000000)⟩, ⟨279, true, (5343/25000)⟩, ⟨79, true, (18937/100000)⟩, ⟨178, true, (174339/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 72, [90, 89, 24], ⟨248, true, (147369/500000)⟩⟩, ⟨.polynomial 35, [15, 46, 83], ⟨125, true, (253373/500000)⟩⟩, ⟨.polynomial 73, [53, 91, 29], ⟨128, true, (79853/125000)⟩⟩, ⟨.polynomial 110, [13, 92, 11], ⟨278, true, (260361/500000)⟩⟩, ⟨.polynomial 95, [92, 40, 57], ⟨134, true, (296559/500000)⟩⟩, ⟨.polynomial 76, [41, 33, 32], ⟨138, true, (238629/500000)⟩⟩, ⟨.polynomial 77, [31, 89, 88], ⟨145, true, (75061/250000)⟩⟩, ⟨.polynomial 96, [57, 33, 34], ⟨148, false, (52483/125000)⟩⟩]
def state37 : List Endpoint := [⟨148, false, (52483/125000)⟩, ⟨145, true, (75061/250000)⟩, ⟨138, true, (238629/500000)⟩, ⟨134, true, (296559/500000)⟩, ⟨278, true, (260361/500000)⟩, ⟨128, true, (79853/125000)⟩, ⟨125, true, (253373/500000)⟩, ⟨248, true, (147369/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 38, [90, 20, 15], ⟨158, true, (440011/1000000)⟩⟩, ⟨.polynomial 39, [10], ⟨123, true, (12081/40000)⟩⟩, ⟨.polynomial 40, [53], ⟨13, true, (48213/125000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (174939/250000)⟩⟩, ⟨.polynomial 41, [7], ⟨145, false, (203441/500000)⟩⟩, ⟨.polynomial 111, [46], ⟨135, false, (51523/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [92, 103, 106, 34, 23, 85], ⟨256, false, (98673/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 104, 107, 35, 50, 49, 99], ⟨456, true, (179659/1000000)⟩⟩]
def state38 : List Endpoint := [⟨456, true, (179659/1000000)⟩, ⟨256, false, (98673/250000)⟩, ⟨135, false, (51523/62500)⟩, ⟨145, false, (203441/500000)⟩, ⟨134, false, (174939/250000)⟩, ⟨13, true, (48213/125000)⟩, ⟨123, true, (12081/40000)⟩, ⟨158, true, (440011/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 105, 108, 36, 47, 107, 37], ⟨146, true, (86539/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [95, 106, 109, 37, 39, 16], ⟨468, true, (110959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [96, 107, 110, 38, 36, 14], ⟨678, true, (187817/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [97, 108, 111, 39, 25, 24, 98], ⟨679, true, (17059/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [97, 48, 112, 58, 36, 59, 72], ⟨467, true, (11191/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [98, 49, 113, 59, 64, 107, 12], ⟨156, true, (222453/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [99, 50, 114, 60, 116, 35, 34], ⟨567, true, (145459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [100, 51, 115, 61, 72, 67, 30], ⟨167, true, (198861/1000000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (198861/1000000)⟩, ⟨567, true, (145459/1000000)⟩, ⟨156, true, (222453/500000)⟩, ⟨467, true, (11191/50000)⟩, ⟨679, true, (17059/125000)⟩, ⟨678, true, (187817/1000000)⟩, ⟨468, true, (110959/1000000)⟩, ⟨146, true, (86539/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [100, 106, 73, 118, 13, 10], ⟨137, false, (239683/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,8, true⟩, [97, 107, 70, 39, 29, 100, 98], ⟨78, false, (616463/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [98, 108, 71, 40, 25, 110, 47], ⟨478, true, (37161/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [73, 6, 112, 115, 30, 75], ⟨36, true, (91381/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [74, 7, 113, 116, 17, 59, 77], ⟨16, true, (162343/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [75, 8, 114, 117, 30, 76], ⟨236, true, (14609/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [76, 9, 115, 118, 25, 74], ⟨136, true, (209/1250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [77, 10, 116, 119, 19, 114], ⟨146, false, (20647/50000)⟩⟩]
def state40 : List Endpoint := [⟨146, false, (20647/50000)⟩, ⟨136, true, (209/1250)⟩, ⟨236, true, (14609/125000)⟩, ⟨16, true, (162343/500000)⟩, ⟨36, true, (91381/500000)⟩, ⟨478, true, (37161/250000)⟩, ⟨78, false, (616463/1000000)⟩, ⟨137, false, (239683/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨146, false, (20647/50000)⟩, ⟨136, true, (209/1250)⟩, ⟨236, true, (14609/125000)⟩, ⟨16, true, (162343/500000)⟩, ⟨36, true, (91381/500000)⟩, ⟨478, true, (37161/250000)⟩, ⟨78, false, (616463/1000000)⟩, ⟨137, false, (239683/500000)⟩, ⟨167, true, (198861/1000000)⟩, ⟨567, true, (145459/1000000)⟩, ⟨156, true, (222453/500000)⟩, ⟨467, true, (11191/50000)⟩, ⟨679, true, (17059/125000)⟩, ⟨678, true, (187817/1000000)⟩, ⟨468, true, (110959/1000000)⟩, ⟨146, true, (86539/250000)⟩, ⟨456, true, (179659/1000000)⟩, ⟨256, false, (98673/250000)⟩, ⟨135, false, (51523/62500)⟩, ⟨145, false, (203441/500000)⟩, ⟨134, false, (174939/250000)⟩, ⟨13, true, (48213/125000)⟩, ⟨123, true, (12081/40000)⟩, ⟨158, true, (440011/1000000)⟩, ⟨148, false, (52483/125000)⟩, ⟨145, true, (75061/250000)⟩, ⟨138, true, (238629/500000)⟩, ⟨128, true, (79853/125000)⟩, ⟨125, true, (253373/500000)⟩, ⟨124, false, (794211/1000000)⟩, ⟨234, true, (12081/40000)⟩, ⟨14, false, (311641/500000)⟩, ⟨34, true, (507529/1000000)⟩, ⟨28, true, (401543/1000000)⟩, ⟨79, true, (18937/100000)⟩, ⟨178, true, (174339/1000000)⟩, ⟨258, true, (132511/250000)⟩, ⟨578, true, (2698/15625)⟩, ⟨357, true, (43543/200000)⟩, ⟨257, true, (165581/1000000)⟩, ⟨379, true, (89143/500000)⟩, ⟨235, true, (14533/40000)⟩, ⟨378, true, (15223/40000)⟩, ⟨26, true, (215543/1000000)⟩, ⟨148, true, (48261/200000)⟩, ⟨46, true, (237141/1000000)⟩, ⟨457, true, (28561/250000)⟩, ⟨168, true, (53297/250000)⟩, ⟨368, true, (9801/100000)⟩, ⟨149, true, (14291/100000)⟩, ⟨139, true, (20873/125000)⟩, ⟨14, true, (80487/200000)⟩, ⟨129, true, (109449/1000000)⟩, ⟨15, true, (48213/125000)⟩, ⟨127, true, (49633/200000)⟩, ⟨347, false, (96789/200000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨158, false, (359541767929/500000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨389, false, (63164405951/100000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨345, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (297181/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (297181/500000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 35, 36, 38, 39, 43, 44, 45, 46, 47, 49, 51, 52, 53, 55, 57, 59, 60, 61, 62, 63, 64, 75, 77, 78, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [55, 11, 83, 86, 66, 63, 61], ⟨569, false, (134141/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,8, false⟩, [56, 12, 84, 87, 66, 45, 36], ⟨168, false, (319459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,8, true⟩, [68, 81, 42, 40, 69, 66], ⟨378, false, (489427/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [0, 16, 51, 86, 25, 57, 30], ⟨126, true, (68613/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 84, 85, 50, 36, 97, 25], ⟨37, true, (461241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [24, 85, 86, 51, 35, 46, 27], ⟨237, true, (79009/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 86, 87, 52, 75, 26], ⟨347, false, (472589/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,8, false⟩, [26, 87, 88, 53, 89, 69], ⟨578, false, (369109/1000000)⟩⟩]
def state41 : List Endpoint := [⟨578, false, (369109/1000000)⟩, ⟨347, false, (472589/1000000)⟩, ⟨237, true, (79009/250000)⟩, ⟨37, true, (461241/1000000)⟩, ⟨126, true, (68613/200000)⟩, ⟨378, false, (489427/1000000)⟩, ⟨168, false, (319459/1000000)⟩, ⟨569, false, (134141/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 20, 87, 17, 61, 11, 99], ⟨17, true, (51901/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 2,1, true⟩, [69, 86, 88, 46, 37, 36, 61], ⟨127, true, (258069/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 87, 89, 47, 94, 36, 60], ⟨137, true, (285289/1000000)⟩⟩, ⟨.polynomial 79, [15, 56, 97], ⟨34, true, (512903/1000000)⟩⟩, ⟨.polynomial 1, [104, 3, 92], ⟨15, true, (98401/250000)⟩⟩, ⟨.polynomial 80, [15, 101, 99], ⟨234, true, (37859/125000)⟩⟩, ⟨.polynomial 81, [102, 101, 28], ⟨248, true, (296959/1000000)⟩⟩, ⟨.polynomial 43, [54, 5, 95], ⟨125, true, (10333/20000)⟩⟩]
def state42 : List Endpoint := [⟨125, true, (10333/20000)⟩, ⟨248, true, (296959/1000000)⟩, ⟨234, true, (37859/125000)⟩, ⟨15, true, (98401/250000)⟩, ⟨34, true, (512903/1000000)⟩, ⟨137, true, (285289/1000000)⟩, ⟨127, true, (258069/1000000)⟩, ⟨17, true, (51901/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 2, [12, 103, 63], ⟨128, true, (649253/1000000)⟩⟩, ⟨.polynomial 98, [103, 18, 32], ⟨134, true, (151589/250000)⟩⟩, ⟨.polynomial 45, [104, 101, 29], ⟨347, true, (20491/50000)⟩⟩, ⟨.polynomial 45, [12, 105, 102], ⟨467, false, (286589/1000000)⟩⟩, ⟨.polynomial 112, [58, 9, 100], ⟨135, true, (149001/250000)⟩⟩, ⟨.polynomial 82, [22, 69, 68], ⟨138, true, (239199/500000)⟩⟩, ⟨.polynomial 113, [116, 58, 55, 6, 92], ⟨25, true, (63047/200000)⟩⟩, ⟨.polynomial 49, [11, 106, 18, 109, 16], ⟨36, true, (1917/10000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (1917/10000)⟩, ⟨25, true, (63047/200000)⟩, ⟨138, true, (239199/500000)⟩, ⟨135, true, (149001/250000)⟩, ⟨467, false, (286589/1000000)⟩, ⟨347, true, (20491/50000)⟩, ⟨134, true, (151589/250000)⟩, ⟨128, true, (649253/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨36, true, (1917/10000)⟩, ⟨25, true, (63047/200000)⟩, ⟨138, true, (239199/500000)⟩, ⟨135, true, (149001/250000)⟩, ⟨467, false, (286589/1000000)⟩, ⟨347, true, (20491/50000)⟩, ⟨134, true, (151589/250000)⟩, ⟨128, true, (649253/1000000)⟩, ⟨125, true, (10333/20000)⟩, ⟨248, true, (296959/1000000)⟩, ⟨234, true, (37859/125000)⟩, ⟨15, true, (98401/250000)⟩, ⟨34, true, (512903/1000000)⟩, ⟨137, true, (285289/1000000)⟩, ⟨17, true, (51901/250000)⟩, ⟨578, false, (369109/1000000)⟩, ⟨347, false, (472589/1000000)⟩, ⟨237, true, (79009/250000)⟩, ⟨37, true, (461241/1000000)⟩, ⟨126, true, (68613/200000)⟩, ⟨378, false, (489427/1000000)⟩, ⟨168, false, (319459/1000000)⟩, ⟨146, false, (20647/50000)⟩, ⟨16, true, (162343/500000)⟩, ⟨478, true, (37161/250000)⟩, ⟨78, false, (616463/1000000)⟩, ⟨137, false, (239683/500000)⟩, ⟨167, true, (198861/1000000)⟩, ⟨156, true, (222453/500000)⟩, ⟨467, true, (11191/50000)⟩, ⟨146, true, (86539/250000)⟩, ⟨456, true, (179659/1000000)⟩, ⟨256, false, (98673/250000)⟩, ⟨135, false, (51523/62500)⟩, ⟨134, false, (174939/250000)⟩, ⟨13, true, (48213/125000)⟩, ⟨123, true, (12081/40000)⟩, ⟨158, true, (440011/1000000)⟩, ⟨148, false, (52483/125000)⟩, ⟨145, true, (75061/250000)⟩, ⟨124, false, (794211/1000000)⟩, ⟨14, false, (311641/500000)⟩, ⟨28, true, (401543/1000000)⟩, ⟨79, true, (18937/100000)⟩, ⟨578, true, (2698/15625)⟩, ⟨357, true, (43543/200000)⟩, ⟨378, true, (15223/40000)⟩, ⟨26, true, (215543/1000000)⟩, ⟨148, true, (48261/200000)⟩, ⟨46, true, (237141/1000000)⟩, ⟨149, true, (14291/100000)⟩, ⟨14, true, (80487/200000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨18, false, (26159/40000)⟩, ⟨59, false, (137070556713/250000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 29, 30, 31, 32, 34, 35, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 53, 55, 57, 58, 61, 62, 66, 67, 68, 69, 73, 75, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [10, 76, 17, 78, 16], ⟨236, true, (121793/1000000)⟩⟩, ⟨.polynomial 99, [52, 32, 50, 40, 23], ⟨45, true, (347511/1000000)⟩⟩, ⟨.polynomial 7, [83, 77, 11, 41, 40], ⟨245, true, (34609/100000)⟩⟩, ⟨.polynomial 100, [9, 78, 80, 42, 41], ⟨345, true, (50203/250000)⟩⟩, ⟨.polynomial 55, [39, 43, 15, 10, 37], ⟨14, true, (429989/1000000)⟩⟩, ⟨.polynomial 114, [40, 55, 88, 11, 46], ⟨139, true, (178911/1000000)⟩⟩, ⟨.polynomial 86, [41, 43, 17, 8, 39], ⟨18, true, (27143/62500)⟩⟩, ⟨.polynomial 57, [13, 78, 1, 81, 33], ⟨149, true, (76173/500000)⟩⟩]
def state44 : List Endpoint := [⟨149, true, (76173/500000)⟩, ⟨18, true, (27143/62500)⟩, ⟨139, true, (178911/1000000)⟩, ⟨14, true, (429989/1000000)⟩, ⟨345, true, (50203/250000)⟩, ⟨245, true, (34609/100000)⟩, ⟨45, true, (347511/1000000)⟩, ⟨236, true, (121793/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 115, [10, 0, 2, 56, 42], ⟨189, true, (165849/1000000)⟩⟩, ⟨.polynomial 103, [9, 88, 91, 8, 64], ⟨368, true, (104717/1000000)⟩⟩, ⟨.polynomial 58, [33, 89, 92, 29, 65], ⟨168, true, (55763/250000)⟩⟩, ⟨.polynomial 116, [60, 39, 34, 42, 33], ⟨56, true, (9919/25000)⟩⟩, ⟨.polynomial 87, [92, 1, 91, 42, 64], ⟨468, true, (56357/500000)⟩⟩, ⟨.polynomial 117, [91, 40, 89, 43, 17], ⟨136, true, (176861/1000000)⟩⟩, ⟨.polynomial 88, [45, 3, 1, 42, 36], ⟨568, true, (218483/1000000)⟩⟩, ⟨.polynomial 118, [33, 85, 58, 61, 40], ⟨379, true, (186491/1000000)⟩⟩]
def state45 : List Endpoint := [⟨379, true, (186491/1000000)⟩, ⟨568, true, (218483/1000000)⟩, ⟨136, true, (176861/1000000)⟩, ⟨468, true, (56357/500000)⟩, ⟨56, true, (9919/25000)⟩, ⟨168, true, (55763/250000)⟩, ⟨368, true, (104717/1000000)⟩, ⟨189, true, (165849/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 59, [21, 89, 61, 90, 42], ⟨457, true, (24349/200000)⟩⟩, ⟨.polynomial 104, [59, 65, 10, 26, 80], ⟨48, true, (69327/250000)⟩⟩, ⟨.polynomial 60, [0, 97, 100, 27, 87], ⟨468, true, (57499/500000)⟩⟩, ⟨.polynomial 119, [28, 56, 26, 94, 83], ⟨148, true, (31377/125000)⟩⟩, ⟨.polynomial 120, [9, 18, 1, 31, 0, 8, 42], ⟨58, true, (538503/1000000)⟩⟩, ⟨.polynomial 121, [91, 32, 12, 105, 92, 0, 87], ⟨178, true, (46559/250000)⟩⟩, ⟨.polynomial 89, [103, 104, 2, 69, 31, 45, 85], ⟨46, true, (253751/1000000)⟩⟩, ⟨.polynomial 90, [18, 102, 3, 70, 16, 103, 75], ⟨48, true, (143173/500000)⟩⟩]
def state46 : List Endpoint := [⟨48, true, (143173/500000)⟩, ⟨46, true, (253751/1000000)⟩, ⟨178, true, (46559/250000)⟩, ⟨58, true, (538503/1000000)⟩, ⟨148, true, (31377/125000)⟩, ⟨468, true, (57499/500000)⟩, ⟨48, true, (69327/250000)⟩, ⟨457, true, (24349/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 105, [63, 103, 61, 104, 99, 43, 56], ⟨148, true, (255259/1000000)⟩⟩, ⟨.polynomial 24, [104, 43, 107, 42, 67, 101, 45], ⟨26, true, (223997/1000000)⟩⟩, ⟨.polynomial 24, [105, 44, 108, 43, 68, 102, 81], ⟨378, true, (49221/125000)⟩⟩, ⟨.polynomial 122, [1, 102, 106, 25, 109, 24, 96], ⟨456, true, (183751/1000000)⟩⟩, ⟨.polynomial 123, [31, 5, 39, 106, 63, 0, 50], ⟨35, true, (15663/25000)⟩⟩, ⟨.polynomial 62, [32, 109, 37, 107, 65, 1, 51], ⟨235, true, (384981/1000000)⟩⟩, ⟨.polynomial 63, [1, 104, 41, 35, 65, 13, 63], ⟨47, true, (64663/200000)⟩⟩, ⟨.polynomial 64, [116, 75, 38, 115, 73, 104, 96], ⟨257, true, (86993/500000)⟩⟩]
def state47 : List Endpoint := [⟨257, true, (86993/500000)⟩, ⟨47, true, (64663/200000)⟩, ⟨235, true, (384981/1000000)⟩, ⟨35, true, (15663/25000)⟩, ⟨456, true, (183751/1000000)⟩, ⟨378, true, (49221/125000)⟩, ⟨26, true, (223997/1000000)⟩, ⟨148, true, (255259/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 91, [44, 105, 38, 116, 67, 15, 73], ⟨357, true, (242343/1000000)⟩⟩, ⟨.polynomial 65, [8, 1, 40, 16, 42, 106, 73], ⟨578, true, (23777/125000)⟩⟩, ⟨.polynomial 107, [31, 23, 109, 53, 43, 62, 56], ⟨258, true, (73019/125000)⟩⟩, ⟨.polynomial 124, [36, 13, 0, 49, 77, 108, 102], ⟨127, true, (69069/250000)⟩⟩, ⟨.polynomial 108, [46, 63, 117, 112, 72, 65, 70], ⟨267, true, (262919/1000000)⟩⟩, ⟨.polynomial 92, [45, 119, 48, 116, 122, 22, 58], ⟨25, true, (164297/500000)⟩⟩, ⟨.polynomial 109, [112, 28, 51, 19, 43, 27, 72], ⟨678, true, (95717/500000)⟩⟩, ⟨.polynomial 125, [51, 17, 34, 12, 74, 63, 73], ⟨78, true, (230201/500000)⟩⟩]
def state48 : List Endpoint := [⟨78, true, (230201/500000)⟩, ⟨678, true, (95717/500000)⟩, ⟨25, true, (164297/500000)⟩, ⟨267, true, (262919/1000000)⟩, ⟨127, true, (69069/250000)⟩, ⟨258, true, (73019/125000)⟩, ⟨578, true, (23777/125000)⟩, ⟨357, true, (242343/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨78, true, (230201/500000)⟩, ⟨678, true, (95717/500000)⟩, ⟨25, true, (164297/500000)⟩, ⟨267, true, (262919/1000000)⟩, ⟨127, true, (69069/250000)⟩, ⟨258, true, (73019/125000)⟩, ⟨578, true, (23777/125000)⟩, ⟨357, true, (242343/1000000)⟩, ⟨257, true, (86993/500000)⟩, ⟨47, true, (64663/200000)⟩, ⟨235, true, (384981/1000000)⟩, ⟨35, true, (15663/25000)⟩, ⟨378, true, (49221/125000)⟩, ⟨26, true, (223997/1000000)⟩, ⟨148, true, (255259/1000000)⟩, ⟨48, true, (143173/500000)⟩, ⟨46, true, (253751/1000000)⟩, ⟨468, true, (57499/500000)⟩, ⟨457, true, (24349/200000)⟩, ⟨379, true, (186491/1000000)⟩, ⟨136, true, (176861/1000000)⟩, ⟨168, true, (55763/250000)⟩, ⟨368, true, (104717/1000000)⟩, ⟨149, true, (76173/500000)⟩, ⟨139, true, (178911/1000000)⟩, ⟨14, true, (429989/1000000)⟩, ⟨345, true, (50203/250000)⟩, ⟨245, true, (34609/100000)⟩, ⟨45, true, (347511/1000000)⟩, ⟨236, true, (121793/1000000)⟩, ⟨36, true, (1917/10000)⟩, ⟨347, true, (20491/50000)⟩, ⟨134, true, (151589/250000)⟩, ⟨15, true, (98401/250000)⟩, ⟨137, true, (285289/1000000)⟩, ⟨17, true, (51901/250000)⟩, ⟨578, false, (369109/1000000)⟩, ⟨347, false, (472589/1000000)⟩, ⟨237, true, (79009/250000)⟩, ⟨37, true, (461241/1000000)⟩, ⟨126, true, (68613/200000)⟩, ⟨478, true, (37161/250000)⟩, ⟨146, true, (86539/250000)⟩, ⟨135, false, (51523/62500)⟩, ⟨13, true, (48213/125000)⟩, ⟨28, true, (401543/1000000)⟩, ⟨79, true, (18937/100000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨16, false, (442861/1000000)⟩, ⟨36, false, (275427/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨349, false, (19071101681/25000000000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨28, false, (9288245233/20000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 23, 24, 26, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 45, 46, 51, 53, 54, 55, 56, 57, 58, 59, 64, 70, 73, 75, 82, 83, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [32, 63, 23, 12, 24, 41, 57], ⟨178, true, (93711/500000)⟩⟩, ⟨.polynomial 126, [3, 64, 6, 47, 46, 66, 61], ⟨279, true, (226951/1000000)⟩⟩, ⟨.polynomial 30, [13, 66, 35, 21, 46, 67, 45], ⟨79, true, (40647/200000)⟩⟩, ⟨.polynomial 32, [16, 77, 74], ⟨28, true, (409997/1000000)⟩⟩, ⟨.polynomial 69, [34, 20, 74], ⟨34, true, (538451/1000000)⟩⟩, ⟨.polynomial 127, [54, 53, 25], ⟨13, false, (541427/1000000)⟩⟩, ⟨.polynomial 70, [35, 78, 76], ⟨234, true, (307793/1000000)⟩⟩, ⟨.polynomial 72, [79, 78, 24], ⟨248, true, (150499/500000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (150499/500000)⟩, ⟨234, true, (307793/1000000)⟩, ⟨13, false, (541427/1000000)⟩, ⟨34, true, (538451/1000000)⟩, ⟨28, true, (409997/1000000)⟩, ⟨79, true, (40647/200000)⟩, ⟨279, true, (226951/1000000)⟩, ⟨178, true, (93711/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 35, [16, 12, 74], ⟨125, true, (271631/500000)⟩⟩, ⟨.polynomial 73, [49, 80, 30], ⟨128, true, (659117/1000000)⟩⟩, ⟨.polynomial 110, [13, 81, 11], ⟨278, true, (547353/1000000)⟩⟩, ⟨.polynomial 95, [81, 31, 53], ⟨134, true, (616017/1000000)⟩⟩, ⟨.polynomial 128, [19, 46, 78], ⟨135, true, (77579/125000)⟩⟩, ⟨.polynomial 77, [31, 80, 79], ⟨145, true, (61549/200000)⟩⟩, ⟨.polynomial 38, [80, 20, 13], ⟨158, true, (235319/500000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (307793/1000000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (307793/1000000)⟩, ⟨158, true, (235319/500000)⟩, ⟨145, true, (61549/200000)⟩, ⟨135, true, (77579/125000)⟩, ⟨134, true, (616017/1000000)⟩, ⟨278, true, (547353/1000000)⟩, ⟨128, true, (659117/1000000)⟩, ⟨125, true, (271631/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [49], ⟨13, true, (98401/250000)⟩⟩, ⟨.polynomial 40, [11], ⟨15, false, (541427/1000000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (138451/200000)⟩⟩, ⟨.polynomial 41, [7], ⟨145, false, (383983/1000000)⟩⟩, ⟨.polynomial 111, [46], ⟨135, false, (199797/250000)⟩⟩, ⟨.polynomial 111, [8], ⟨345, false, (47421/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [84, 93, 96, 35, 24, 81], ⟨256, false, (78093/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 94, 97, 36, 51, 50, 91], ⟨456, true, (24331/125000)⟩⟩]
def state51 : List Endpoint := [⟨456, true, (24331/125000)⟩, ⟨256, false, (78093/200000)⟩, ⟨345, false, (47421/125000)⟩, ⟨135, false, (199797/250000)⟩, ⟨145, false, (383983/1000000)⟩, ⟨134, false, (138451/200000)⟩, ⟨15, false, (541427/1000000)⟩, ⟨13, true, (98401/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [86, 95, 98, 37, 39, 16], ⟨468, true, (117617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [87, 96, 99, 38, 25, 14], ⟨678, true, (100903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [88, 97, 100, 39, 23, 24, 89], ⟨679, true, (141899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [88, 49, 101, 57, 52, 15, 41], ⟨146, true, (360963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [89, 50, 102, 58, 37, 59, 69], ⟨467, true, (117727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [90, 51, 103, 59, 62, 16, 14], ⟨156, true, (116689/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,7, false⟩, [91, 52, 104, 60, 106, 37, 36], ⟨567, true, (15931/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [13, 97, 66, 107, 14, 10], ⟨137, false, (457029/1000000)⟩⟩]
def state52 : List Endpoint := [⟨137, false, (457029/1000000)⟩, ⟨567, true, (15931/100000)⟩, ⟨156, true, (116689/250000)⟩, ⟨467, true, (117727/500000)⟩, ⟨146, true, (360963/1000000)⟩, ⟨679, true, (141899/1000000)⟩, ⟨678, true, (100903/500000)⟩, ⟨468, true, (117617/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨137, false, (457029/1000000)⟩, ⟨567, true, (15931/100000)⟩, ⟨156, true, (116689/250000)⟩, ⟨467, true, (117727/500000)⟩, ⟨146, true, (360963/1000000)⟩, ⟨679, true, (141899/1000000)⟩, ⟨678, true, (100903/500000)⟩, ⟨468, true, (117617/1000000)⟩, ⟨456, true, (24331/125000)⟩, ⟨256, false, (78093/200000)⟩, ⟨345, false, (47421/125000)⟩, ⟨135, false, (199797/250000)⟩, ⟨145, false, (383983/1000000)⟩, ⟨134, false, (138451/200000)⟩, ⟨13, true, (98401/250000)⟩, ⟨123, true, (307793/1000000)⟩, ⟨158, true, (235319/500000)⟩, ⟨145, true, (61549/200000)⟩, ⟨134, true, (616017/1000000)⟩, ⟨128, true, (659117/1000000)⟩, ⟨125, true, (271631/500000)⟩, ⟨234, true, (307793/1000000)⟩, ⟨34, true, (538451/1000000)⟩, ⟨28, true, (409997/1000000)⟩, ⟨127, true, (69069/250000)⟩, ⟨258, true, (73019/125000)⟩, ⟨578, true, (23777/125000)⟩, ⟨357, true, (242343/1000000)⟩, ⟨257, true, (86993/500000)⟩, ⟨235, true, (384981/1000000)⟩, ⟨35, true, (15663/25000)⟩, ⟨26, true, (223997/1000000)⟩, ⟨46, true, (253751/1000000)⟩, ⟨457, true, (24349/200000)⟩, ⟨168, true, (55763/250000)⟩, ⟨368, true, (104717/1000000)⟩, ⟨149, true, (76173/500000)⟩, ⟨139, true, (178911/1000000)⟩, ⟨14, true, (429989/1000000)⟩, ⟨15, true, (98401/250000)⟩, ⟨137, true, (285289/1000000)⟩, ⟨17, true, (51901/250000)⟩, ⟨578, false, (369109/1000000)⟩, ⟨347, false, (472589/1000000)⟩, ⟨237, true, (79009/250000)⟩, ⟨37, true, (461241/1000000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨579, false, (28109229873/125000000000)⟩, ⟨459, false, (168136606383/500000000000)⟩, ⟨138, false, (40539173331/62500000000)⟩, ⟨359, false, (174093/250000)⟩, ⟨358, false, (202819/500000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (1509427067/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 25, 27, 28, 36, 37, 38, 39, 40, 42, 43, 45, 48, 50, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70, 71, 79, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [43, 3, 64, 65, 22, 45], ⟨36, true, (196727/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 4, 65, 66, 15, 39, 42], ⟨16, true, (68807/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [45, 5, 66, 67, 23, 46], ⟨236, true, (61381/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [46, 6, 67, 68, 21, 43], ⟨136, true, (88683/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [47, 7, 68, 69, 17, 66], ⟨146, false, (401499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,8, false⟩, [48, 8, 69, 70, 58, 68, 47], ⟨568, false, (75081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [49, 9, 70, 71, 58, 56, 55], ⟨569, false, (133181/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [50, 10, 71, 72, 44, 43, 66], ⟨169, true, (147481/1000000)⟩⟩]
def state53 : List Endpoint := [⟨169, true, (147481/1000000)⟩, ⟨569, false, (133181/250000)⟩, ⟨568, false, (75081/250000)⟩, ⟨146, false, (401499/1000000)⟩, ⟨136, true, (88683/500000)⟩, ⟨236, true, (61381/500000)⟩, ⟨16, true, (68807/200000)⟩, ⟨36, true, (196727/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [19, 69, 48, 35, 61, 59], ⟨378, false, (486407/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [0, 15, 44, 73, 24, 33, 28], ⟨126, true, (7251/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 71, 72, 43, 32, 40, 24], ⟨37, true, (485097/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [23, 72, 73, 44, 32, 40, 26], ⟨237, true, (326487/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [24, 73, 74, 45, 80, 32], ⟨127, true, (277809/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 74, 75, 46, 23, 26], ⟨347, false, (112203/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [26, 75, 76, 47, 26], ⟨457, false, (197983/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [8, 20, 75, 16, 54, 13, 85], ⟨17, true, (108447/500000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (108447/500000)⟩, ⟨457, false, (197983/1000000)⟩, ⟨347, false, (112203/250000)⟩, ⟨127, true, (277809/1000000)⟩, ⟨237, true, (326487/1000000)⟩, ⟨37, true, (485097/1000000)⟩, ⟨126, true, (7251/20000)⟩, ⟨378, false, (486407/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨17, true, (108447/500000)⟩, ⟨457, false, (197983/1000000)⟩, ⟨347, false, (112203/250000)⟩, ⟨127, true, (277809/1000000)⟩, ⟨237, true, (326487/1000000)⟩, ⟨37, true, (485097/1000000)⟩, ⟨126, true, (7251/20000)⟩, ⟨169, true, (147481/1000000)⟩, ⟨568, false, (75081/250000)⟩, ⟨146, false, (401499/1000000)⟩, ⟨136, true, (88683/500000)⟩, ⟨236, true, (61381/500000)⟩, ⟨16, true, (68807/200000)⟩, ⟨36, true, (196727/1000000)⟩, ⟨137, false, (457029/1000000)⟩, ⟨156, true, (116689/250000)⟩, ⟨467, true, (117727/500000)⟩, ⟨146, true, (360963/1000000)⟩, ⟨468, true, (117617/1000000)⟩, ⟨456, true, (24331/125000)⟩, ⟨256, false, (78093/200000)⟩, ⟨135, false, (199797/250000)⟩, ⟨13, true, (98401/250000)⟩, ⟨158, true, (235319/500000)⟩, ⟨145, true, (61549/200000)⟩, ⟨28, true, (409997/1000000)⟩, ⟨258, true, (73019/125000)⟩, ⟨578, true, (23777/125000)⟩, ⟨357, true, (242343/1000000)⟩, ⟨257, true, (86993/500000)⟩, ⟨26, true, (223997/1000000)⟩, ⟨46, true, (253751/1000000)⟩, ⟨168, true, (55763/250000)⟩, ⟨14, true, (429989/1000000)⟩, ⟨126, false, (469649/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨589, false, (289934158299/500000000000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 27, 30, 32, 33, 39, 41, 42, 43, 44, 47, 48, 50, 54, 62, 63, 64, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [36, 41, 42, 27, 15, 32, 7], ⟨167, true, (105403/500000)⟩⟩, ⟨.polynomial 79, [14, 32, 48], ⟨34, true, (271739/500000)⟩⟩, ⟨.polynomial 1, [53, 2, 45], ⟨15, true, (201447/500000)⟩⟩, ⟨.polynomial 80, [14, 52, 50], ⟨234, true, (154381/500000)⟩⟩, ⟨.polynomial 81, [53, 52, 22], ⟨248, true, (303617/1000000)⟩⟩, ⟨.polynomial 43, [34, 8, 48], ⟨125, true, (108959/200000)⟩⟩, ⟨.polynomial 2, [12, 54, 38], ⟨128, true, (339301/500000)⟩⟩, ⟨.polynomial 98, [54, 17, 24], ⟨134, true, (631329/1000000)⟩⟩]
def state55 : List Endpoint := [⟨134, true, (631329/1000000)⟩, ⟨128, true, (339301/500000)⟩, ⟨125, true, (108959/200000)⟩, ⟨248, true, (303617/1000000)⟩, ⟨234, true, (154381/500000)⟩, ⟨15, true, (201447/500000)⟩, ⟨34, true, (271739/500000)⟩, ⟨167, true, (105403/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 45, [55, 54, 24], ⟨347, true, (210727/500000)⟩⟩, ⟨.polynomial 45, [11, 56, 55], ⟨467, false, (65703/250000)⟩⟩, ⟨.polynomial 113, [62, 36, 35, 4, 47], ⟨25, true, (21309/62500)⟩⟩, ⟨.polynomial 49, [9, 57, 16, 58, 13], ⟨36, true, (106567/500000)⟩⟩, ⟨.polynomial 50, [8, 58, 16, 59, 14], ⟨236, true, (8227/62500)⟩⟩, ⟨.polynomial 99, [46, 32, 44, 37, 22], ⟨45, true, (402957/1000000)⟩⟩, ⟨.polynomial 55, [36, 38, 11, 6, 35], ⟨14, true, (469837/1000000)⟩⟩, ⟨.polynomial 103, [3, 63, 65, 2, 50], ⟨368, true, (28791/250000)⟩⟩]
def state56 : List Endpoint := [⟨368, true, (28791/250000)⟩, ⟨14, true, (469837/1000000)⟩, ⟨45, true, (402957/1000000)⟩, ⟨236, true, (8227/62500)⟩, ⟨36, true, (106567/500000)⟩, ⟨25, true, (21309/62500)⟩, ⟨467, false, (65703/250000)⟩, ⟨347, true, (210727/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 58, [28, 64, 66, 22, 51], ⟨168, true, (29503/125000)⟩⟩, ⟨.polynomial 129, [66, 32, 23, 36, 26], ⟨256, true, (283881/1000000)⟩⟩, ⟨.polynomial 87, [67, 1, 66, 35, 52], ⟨468, true, (23643/200000)⟩⟩, ⟨.polynomial 130, [1, 2, 67, 34, 27], ⟨126, true, (367639/1000000)⟩⟩, ⟨.polynomial 117, [67, 19, 66, 37, 10], ⟨136, true, (202329/1000000)⟩⟩, ⟨.polynomial 88, [40, 4, 2, 36, 30], ⟨568, true, (125927/500000)⟩⟩, ⟨.polynomial 59, [13, 65, 50, 66, 23], ⟨137, true, (31181/100000)⟩⟩, ⟨.polynomial 59, [14, 66, 51, 67, 37], ⟨457, true, (67537/500000)⟩⟩]
def state57 : List Endpoint := [⟨457, true, (67537/500000)⟩, ⟨137, true, (31181/100000)⟩, ⟨568, true, (125927/500000)⟩, ⟨136, true, (202329/1000000)⟩, ⟨126, true, (367639/1000000)⟩, ⟨468, true, (23643/200000)⟩, ⟨256, true, (283881/1000000)⟩, ⟨168, true, (29503/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨457, true, (67537/500000)⟩, ⟨137, true, (31181/100000)⟩, ⟨568, true, (125927/500000)⟩, ⟨136, true, (202329/1000000)⟩, ⟨126, true, (367639/1000000)⟩, ⟨368, true, (28791/250000)⟩, ⟨14, true, (469837/1000000)⟩, ⟨45, true, (402957/1000000)⟩, ⟨36, true, (106567/500000)⟩, ⟨25, true, (21309/62500)⟩, ⟨128, true, (339301/500000)⟩, ⟨248, true, (303617/1000000)⟩, ⟨15, true, (201447/500000)⟩, ⟨17, true, (108447/500000)⟩, ⟨347, false, (112203/250000)⟩, ⟨237, true, (326487/1000000)⟩, ⟨37, true, (485097/1000000)⟩, ⟨467, true, (117727/500000)⟩, ⟨256, false, (78093/200000)⟩, ⟨13, true, (98401/250000)⟩, ⟨158, true, (235319/500000)⟩, ⟨145, true, (61549/200000)⟩, ⟨28, true, (409997/1000000)⟩, ⟨357, true, (242343/1000000)⟩, ⟨26, true, (223997/1000000)⟩, ⟨26, false, (278413/1000000)⟩, ⟨128, false, (101809201257/125000000000)⟩, ⟨258, false, (76108699291/100000000000)⟩, ⟨58, false, (393308236361/500000000000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 8, 9, 10, 12, 13, 17, 19, 21, 24, 26, 28, 29, 40, 44, 46, 47, 48, 49, 52, 54, 59, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 119, [11, 20, 10, 32, 27], ⟨148, true, (27067/100000)⟩⟩, ⟨.polynomial 131, [0, 10, 11, 8, 12, 13, 29], ⟨124, true, (12409/20000)⟩⟩, ⟨.polynomial 132, [36, 15, 19, 21, 35, 8, 16], ⟨16, true, (348791/1000000)⟩⟩, ⟨.polynomial 89, [1, 40, 2, 27, 14, 0, 29], ⟨46, true, (137653/500000)⟩⟩, ⟨.polynomial 105, [25, 39, 24, 40, 36, 8, 22], ⟨148, true, (68239/250000)⟩⟩, ⟨.polynomial 24, [40, 21, 42, 20, 27, 38, 30], ⟨378, true, (102013/250000)⟩⟩, ⟨.polynomial 133, [27, 0, 1, 29, 38, 7, 20], ⟨158, true, (245897/500000)⟩⟩, ⟨.polynomial 134, [13, 9, 4, 39, 3, 0, 35], ⟨146, true, (90947/250000)⟩⟩]
def state58 : List Endpoint := [⟨146, true, (90947/250000)⟩, ⟨158, true, (245897/500000)⟩, ⟨378, true, (102013/250000)⟩, ⟨148, true, (68239/250000)⟩, ⟨46, true, (137653/500000)⟩, ⟨16, true, (348791/1000000)⟩, ⟨124, true, (12409/20000)⟩, ⟨148, true, (27067/100000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨146, true, (90947/250000)⟩, ⟨148, true, (68239/250000)⟩, ⟨457, true, (67537/500000)⟩, ⟨136, true, (202329/1000000)⟩, ⟨368, true, (28791/250000)⟩, ⟨14, true, (469837/1000000)⟩, ⟨36, true, (106567/500000)⟩, ⟨38, false, (490497822573/1000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 3, 8, 11, 13, 14, 16, 37, 38, 39, 42, 45] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 95, [10, 3, 0], ⟨134, true, (659117/1000000)⟩⟩, ⟨.polynomial 77, [3, 10, 9], ⟨145, true, (160537/500000)⟩⟩, ⟨.polynomial 41, [0], ⟨134, false, (339463/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [10, 7, 14, 9, 8, 2, 4], ⟨146, true, (392399/1000000)⟩⟩]
def state59 : List Endpoint := [⟨146, true, (392399/1000000)⟩, ⟨134, false, (339463/500000)⟩, ⟨145, true, (160537/500000)⟩, ⟨134, true, (659117/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBPR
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hy0 := hstate59 (⟨134, false, (339463/500000)⟩) (by decide +kernel)
  change areaVars W (areaIndex (3,4,1)) ≤ (((339463/500000):ℚ):ℝ) at hy0
  rw [← signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)] at hy0
  have hy1 := hstate59 (⟨146, true, (392399/1000000)⟩) (by decide +kernel)
  change (((392399/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at hy1
  rw [← signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)] at hy1
  have hy2 := hstate59 (⟨136, true, (202329/1000000)⟩) (by decide +kernel)
  change (((202329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at hy2
  rw [← signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)] at hy2
  have hy3 := hstate59 (⟨346, true, (93/1000)⟩) (by decide +kernel)
  change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at hy3
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at hy3
  norm_num [sgArea,Bracket.eval,sarea] at hy0  hy1  hy2  hy3
  nlinarith only [hy0, hy1, hy2, hy3]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBPR
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmpmm
