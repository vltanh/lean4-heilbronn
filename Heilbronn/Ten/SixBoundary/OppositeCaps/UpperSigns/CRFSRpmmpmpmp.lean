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

/-! The scalar contradiction of the CR/FS route Rpmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmpmp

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,6,8) true] ++ base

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
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) true hBPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (2828278498219/5500000000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (10825938800473/62750000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (10825938800473/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-10825938800473/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,3,4,5,9⟩
def clause : Clause := [[(-1,[348, 589]), (1,[358, 489]), (-1,[389, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 6 8
def clause : Clause := [[(-1,[236, 48]), (-1,[368, 24]), (-1,[268, 34]), (1,[238, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (-1,[268, 347]), (1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 9 2 3 6 8
def clause : Clause := [[(-1,[236, 489]), (-1,[368, 249]), (-1,[268, 349]), (1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (1,[235, 68]), (-1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(1,[234, 168]), (-1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 8 2 3 4 9
def clause : Clause := [[(1,[234, 689]), (-1,[349, 268]), (-1,[249, 368]), (-1,[239, 468])]]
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
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 7 2 4 6 8
def clause : Clause := [[(1,[246, 378]), (-1,[468, 237]), (-1,[268, 347]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 1 2 3 7 8
def clause : Clause := [[(-1,[237, 148]), (-1,[378, 124]), (1,[278, 134]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(1,[234, 678]), (-1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.quad (4,5,9,8) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,2,4,6,7⟩
def clause : Clause := [[(-1,[234, 367]), (1,[236, 347]), (-1,[237, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,0,3,8,9⟩
def clause : Clause := [[(-1,[34, 489]), (1,[48, 349]), (-1,[49, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,1,6,8⟩
def clause : Clause := [[(-1,[124, 468]), (-1,[246, 148]), (1,[248, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(1,[146]), (1,[468]), (-1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (1,[678, 134]), (-1,[178, 346]), (-1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,3,8) 6
def clause : Clause := [[(1,[238]), (-1,[236]), (-1,[368]), (-1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 1 2 6 7 9
def clause : Clause := [[(-1,[267, 159]), (-1,[679, 125]), (1,[279, 156]), (-1,[269, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,3,6,8)
def clause : Clause := [[(-1,[236]), (-1,[268]), (1,[238]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 1 0 (by decide) (triangleTests_sound (a := 2) (b := 3) (c := 8) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 1) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (3,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    signed_clause hs C80.terms (by
      have h := p.upper_area.2
      norm_num [C80.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 67, 73, 71, 20], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 1, [77, 46, 72, 61, 19], ⟨235, true, (69513/250000)⟩⟩, ⟨.polynomial 2, [78, 45, 1, 62, 20], ⟨123, true, (50087/500000)⟩⟩, ⟨.polynomial 3, [79, 40, 71, 63, 21], ⟨239, true, (131681/1000000)⟩⟩, ⟨.polynomial 4, [75, 52, 73, 56, 23], ⟨358, true, (1583/15625)⟩⟩, ⟨.polynomial 5, [67, 37, 63, 54, 14], ⟨247, true, (22057/125000)⟩⟩, ⟨.polynomial 6, [57, 40, 54, 42, 16], ⟨148, true, (70607/500000)⟩⟩, ⟨.polynomial 7, [78, 43, 74, 59, 14], ⟨45, true, (41583/200000)⟩⟩]
def state0 : List Endpoint := [⟨45, true, (41583/200000)⟩, ⟨148, true, (70607/500000)⟩, ⟨247, true, (22057/125000)⟩, ⟨358, true, (1583/15625)⟩, ⟨239, true, (131681/1000000)⟩, ⟨123, true, (50087/500000)⟩, ⟨235, true, (69513/250000)⟩, ⟨13, true, (54497/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 36, 74, 54, 24], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 9, [80, 32, 74, 4, 14], ⟨58, true, (116897/500000)⟩⟩, ⟨.polynomial 10, [79, 44, 0, 58, 16], ⟨48, true, (25349/250000)⟩⟩, ⟨.polynomial 11, [59, 34, 48, 45, 17], ⟨489, true, (22067/200000)⟩⟩, ⟨.polynomial 12, [73, 1, 52, 87, 65, 84, 24], ⟨46, true, (14617/125000)⟩⟩, ⟨.polynomial 13, [73, 44, 50, 71, 9, 6, 22], ⟨289, true, (24709/125000)⟩⟩, ⟨.polynomial 14, [75, 43, 54, 8, 67, 63, 26], ⟨467, true, (117687/1000000)⟩⟩, ⟨.polynomial 15, [76, 3, 55, 72, 68, 62, 27], ⟨469, true, (150171/1000000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (150171/1000000)⟩, ⟨467, true, (117687/1000000)⟩, ⟨289, true, (24709/125000)⟩, ⟨46, true, (14617/125000)⟩, ⟨489, true, (22067/200000)⟩, ⟨48, true, (25349/250000)⟩, ⟨58, true, (116897/500000)⟩, ⟨357, true, (149273/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 43, 37, 62, 53, 44, 17], ⟨379, true, (763/6250)⟩⟩, ⟨.polynomial 17, [93, 43, 88, 70, 91, 57, 30], ⟨68, true, (49177/500000)⟩⟩, ⟨.polynomial 18, [69, 71, 76, 58, 15, 48, 32], ⟨168, true, (35111/250000)⟩⟩, ⟨.polynomial 19, [66, 72, 76, 59, 15, 49, 33], ⟨689, true, (101623/1000000)⟩⟩, ⟨.polynomial 20, [72, 1, 56, 60, 66, 50, 29], ⟨568, true, (105593/1000000)⟩⟩, ⟨.polynomial 21, [67, 42, 48, 59, 63, 46, 26], ⟨178, true, (111363/1000000)⟩⟩, ⟨.polynomial 22, [92, 9, 72], ⟨34, true, (37867/125000)⟩⟩, ⟨.polynomial 23, [73, 64, 8], ⟨347, true, (303687/1000000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (303687/1000000)⟩, ⟨34, true, (37867/125000)⟩, ⟨178, true, (111363/1000000)⟩, ⟨568, true, (105593/1000000)⟩, ⟨689, true, (101623/1000000)⟩, ⟨168, true, (35111/250000)⟩, ⟨68, true, (49177/500000)⟩, ⟨379, true, (763/6250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 63, 8], ⟨349, true, (336171/1000000)⟩⟩, ⟨.polynomial 25, [30, 8, 49], ⟨357, false, (537909/1000000)⟩⟩, ⟨.polynomial 26, [70, 66, 7], ⟨138, true, (81611/250000)⟩⟩, ⟨.polynomial 27, [67, 66, 7], ⟨389, true, (287623/1000000)⟩⟩, ⟨.polynomial 28, [56, 53, 6], ⟨158, true, (297363/1000000)⟩⟩, ⟨.polynomial 29, [67, 3], ⟨358, true, (132297/1000000)⟩⟩, ⟨.polynomial 30, [92], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 31, [98], ⟨13, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (132297/1000000)⟩, ⟨158, true, (297363/1000000)⟩, ⟨389, true, (287623/1000000)⟩, ⟨138, true, (81611/250000)⟩, ⟨357, false, (537909/1000000)⟩, ⟨349, true, (336171/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 33, [], ⟨348, false, (249/1000)⟩⟩, ⟨.polynomial 34, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 35, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [53, 65, 101, 103, 112, 96, 95], ⟨247, true, (203039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [54, 66, 102, 104, 27, 72, 31], ⟨478, true, (6311/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 6,8, false⟩, [55, 67, 103, 105, 21, 18, 20], ⟨678, true, (21061/200000)⟩⟩]
def state4 : List Endpoint := [⟨678, true, (21061/200000)⟩, ⟨478, true, (6311/62500)⟩, ⟨247, true, (203039/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨678, true, (21061/200000)⟩, ⟨478, true, (6311/62500)⟩, ⟨247, true, (203039/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (132297/1000000)⟩, ⟨158, true, (297363/1000000)⟩, ⟨389, true, (287623/1000000)⟩, ⟨138, true, (81611/250000)⟩, ⟨349, true, (336171/1000000)⟩, ⟨347, true, (303687/1000000)⟩, ⟨34, true, (37867/125000)⟩, ⟨168, true, (35111/250000)⟩, ⟨379, true, (763/6250)⟩, ⟨289, true, (24709/125000)⟩, ⟨489, true, (22067/200000)⟩, ⟨48, true, (25349/250000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨148, true, (70607/500000)⟩, ⟨235, true, (69513/250000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (2828278498219/5500000000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 23, 26, 28, 29, 31, 32, 33, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 67, 68, 70, 72, 73, 74, 75, 76, 79, 80, 81, 82, 84, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 106, 107, 110, 111, 114, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [37, 58, 67, 74, 82, 16, 21], ⟨46, true, (157361/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [38, 59, 68, 75, 73, 66, 25], ⟨146, true, (34123/125000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [39, 60, 69, 76, 4, 17, 3], ⟨467, true, (83187/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [40, 61, 70, 77, 74, 17, 23], ⟨469, true, (201747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [41, 62, 71, 78, 74, 66, 15], ⟨156, true, (354479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,7, false⟩, [42, 63, 72, 79, 74, 27, 53], ⟨567, true, (4203/40000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 8,9, false⟩, [43, 64, 73, 80, 25, 18], ⟨689, true, (52067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 54, 25, 29, 15, 85, 83], ⟨17, true, (9133/62500)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (9133/62500)⟩, ⟨689, true, (52067/500000)⟩, ⟨567, true, (4203/40000)⟩, ⟨156, true, (354479/1000000)⟩, ⟨469, true, (201747/1000000)⟩, ⟨467, true, (83187/500000)⟩, ⟨146, true, (34123/125000)⟩, ⟨46, true, (157361/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [39, 55, 26, 30, 17, 78, 76], ⟨127, true, (38649/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [37, 59, 61, 64, 25, 89, 17], ⟨37, true, (162107/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 60, 62, 65, 85, 35, 19], ⟨237, true, (69591/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [39, 61, 63, 66, 46, 18], ⟨347, false, (112203/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [40, 62, 64, 67, 16, 15], ⟨579, false, (208003/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 58, 60, 61, 75, 26, 73], ⟨137, true, (11387/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,8, true⟩, [40, 59, 61, 62, 46, 43], ⟨378, false, (568923/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 4,5, true⟩, [41, 60, 62, 63, 20, 19], ⟨457, false, (215859/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, false, (215859/1000000)⟩, ⟨378, false, (568923/1000000)⟩, ⟨137, true, (11387/62500)⟩, ⟨579, false, (208003/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨237, true, (69591/250000)⟩, ⟨37, true, (162107/500000)⟩, ⟨127, true, (38649/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 37, [25, 52], ⟨239, true, (201431/1000000)⟩⟩, ⟨.polynomial 38, [96, 16, 81], ⟨34, true, (343361/1000000)⟩⟩, ⟨.polynomial 39, [95, 10, 68], ⟨15, true, (10379/31250)⟩⟩, ⟨.polynomial 40, [88, 10, 69], ⟨125, true, (85149/250000)⟩⟩, ⟨.polynomial 41, [84, 81, 18], ⟨134, true, (57373/125000)⟩⟩, ⟨.polynomial 42, [85, 80, 18], ⟨347, true, (176187/500000)⟩⟩, ⟨.polynomial 43, [86, 79, 18], ⟨349, true, (387747/1000000)⟩⟩, ⟨.polynomial 44, [82, 81, 23], ⟨378, true, (58261/200000)⟩⟩]
def state7 : List Endpoint := [⟨378, true, (58261/200000)⟩, ⟨349, true, (387747/1000000)⟩, ⟨347, true, (176187/500000)⟩, ⟨134, true, (57373/125000)⟩, ⟨125, true, (85149/250000)⟩, ⟨15, true, (10379/31250)⟩, ⟨34, true, (343361/1000000)⟩, ⟨239, true, (201431/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [82, 81, 17], ⟨389, true, (145067/500000)⟩⟩, ⟨.polynomial 1, [108, 35, 105, 98, 68], ⟨235, true, (71137/250000)⟩⟩, ⟨.polynomial 46, [8, 85, 16, 90, 14], ⟨36, true, (13833/125000)⟩⟩, ⟨.polynomial 47, [6, 86, 91, 13, 15], ⟨136, true, (6643/62500)⟩⟩, ⟨.polynomial 48, [10, 82, 51, 91, 63], ⟨48, true, (21801/200000)⟩⟩, ⟨.polynomial 5, [104, 81, 101, 7, 36], ⟨247, true, (130731/500000)⟩⟩, ⟨.polynomial 49, [105, 54, 102, 93, 37], ⟨248, true, (14269/125000)⟩⟩, ⟨.polynomial 6, [10, 85, 94, 87, 66], ⟨148, true, (36481/250000)⟩⟩]
def state8 : List Endpoint := [⟨148, true, (36481/250000)⟩, ⟨248, true, (14269/125000)⟩, ⟨247, true, (130731/500000)⟩, ⟨48, true, (21801/200000)⟩, ⟨136, true, (6643/62500)⟩, ⟨36, true, (13833/125000)⟩, ⟨235, true, (71137/250000)⟩, ⟨389, true, (145067/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨148, true, (36481/250000)⟩, ⟨248, true, (14269/125000)⟩, ⟨247, true, (130731/500000)⟩, ⟨48, true, (21801/200000)⟩, ⟨136, true, (6643/62500)⟩, ⟨36, true, (13833/125000)⟩, ⟨235, true, (71137/250000)⟩, ⟨389, true, (145067/500000)⟩, ⟨378, true, (58261/200000)⟩, ⟨349, true, (387747/1000000)⟩, ⟨347, true, (176187/500000)⟩, ⟨134, true, (57373/125000)⟩, ⟨125, true, (85149/250000)⟩, ⟨15, true, (10379/31250)⟩, ⟨239, true, (201431/1000000)⟩, ⟨457, false, (215859/1000000)⟩, ⟨378, false, (568923/1000000)⟩, ⟨579, false, (208003/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨237, true, (69591/250000)⟩, ⟨37, true, (162107/500000)⟩, ⟨127, true, (38649/250000)⟩, ⟨567, true, (4203/40000)⟩, ⟨156, true, (354479/1000000)⟩, ⟨146, true, (34123/125000)⟩, ⟨46, true, (157361/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨158, true, (297363/1000000)⟩, ⟨168, true, (35111/250000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (195622911/630010000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 26, 27, 30, 31, 35, 36, 37, 38, 39, 40, 41, 43, 49, 54, 58, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 94, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 112, 113, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [31, 64, 13, 11, 42], ⟨14, true, (262731/1000000)⟩⟩, ⟨.polynomial 51, [11, 59, 36, 61, 16], ⟨137, true, (216127/1000000)⟩⟩, ⟨.polynomial 52, [25, 70, 36, 72, 35, 71, 32], ⟨568, true, (108137/1000000)⟩⟩, ⟨.polynomial 53, [62, 22, 74, 13, 4, 69, 19], ⟨246, true, (30441/250000)⟩⟩, ⟨.polynomial 54, [23, 4, 12, 79, 80, 64, 34], ⟨278, true, (69681/250000)⟩⟩, ⟨.polynomial 16, [13, 62, 58, 72, 12, 63, 42], ⟨379, true, (12471/100000)⟩⟩, ⟨.polynomial 17, [89, 3, 86, 77, 87, 71, 52], ⟨68, true, (100223/1000000)⟩⟩, ⟨.polynomial 18, [18, 78, 82, 72, 39, 66, 54], ⟨168, true, (168999/1000000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (168999/1000000)⟩, ⟨68, true, (100223/1000000)⟩, ⟨379, true, (12471/100000)⟩, ⟨278, true, (69681/250000)⟩, ⟨246, true, (30441/250000)⟩, ⟨568, true, (108137/1000000)⟩, ⟨137, true, (216127/1000000)⟩, ⟨14, true, (262731/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [18, 79, 10, 73, 27, 67, 55], ⟨678, true, (125721/1000000)⟩⟩, ⟨.polynomial 19, [18, 80, 83, 74, 23, 68, 56], ⟨689, true, (5071/40000)⟩⟩, ⟨.polynomial 20, [80, 2, 74, 75, 77, 69, 40], ⟨568, true, (133257/1000000)⟩⟩, ⟨.polynomial 56, [91, 65, 24, 5, 42, 66, 53], ⟨79, true, (133059/1000000)⟩⟩, ⟨.polynomial 22, [17, 37, 81], ⟨34, true, (14441/40000)⟩⟩, ⟨.polynomial 57, [90, 9, 82], ⟨234, true, (76941/250000)⟩⟩, ⟨.polynomial 58, [83, 18, 38], ⟨134, true, (29517/62500)⟩⟩, ⟨.polynomial 59, [81, 80, 6], ⟨378, true, (311721/1000000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (311721/1000000)⟩, ⟨134, true, (29517/62500)⟩, ⟨234, true, (76941/250000)⟩, ⟨34, true, (14441/40000)⟩, ⟨79, true, (133059/1000000)⟩, ⟨568, true, (133257/1000000)⟩, ⟨689, true, (5071/40000)⟩, ⟨678, true, (125721/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [43], ⟨349, true, (99/200)⟩⟩, ⟨.polynomial 61, [44], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 62, [45], ⟨489, true, (1/5)⟩⟩, ⟨.polynomial 30, [5], ⟨123, true, (76941/250000)⟩⟩, ⟨.polynomial 31, [33], ⟨13, true, (10379/31250)⟩⟩, ⟨.polynomial 32, [6], ⟨145, false, (32983/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [73, 87, 15, 27, 10, 16, 75], ⟨679, true, (105271/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [71, 78, 11, 102, 26, 85, 4], ⟨478, true, (27583/250000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (27583/250000)⟩, ⟨679, true, (105271/1000000)⟩, ⟨145, false, (32983/62500)⟩, ⟨13, true, (10379/31250)⟩, ⟨123, true, (76941/250000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [69, 89, 95, 101, 106, 11, 27], ⟨46, true, (174169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [70, 90, 96, 102, 100, 10, 25], ⟨146, true, (56727/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [71, 91, 97, 103, 28, 36, 2], ⟨467, true, (97349/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,8, true⟩, [72, 92, 98, 104, 22, 11], ⟨678, true, (126697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [46, 1, 94, 97, 15, 48], ⟨36, true, (14199/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [47, 2, 95, 98, 15, 48], ⟨236, true, (97163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [48, 3, 96, 99, 10, 105, 51], ⟨126, true, (258603/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 4, 97, 100, 16, 29], ⟨136, true, (28529/250000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (28529/250000)⟩, ⟨126, true, (258603/1000000)⟩, ⟨236, true, (97163/1000000)⟩, ⟨36, true, (14199/125000)⟩, ⟨678, true, (126697/1000000)⟩, ⟨467, true, (97349/500000)⟩, ⟨146, true, (56727/200000)⟩, ⟨46, true, (174169/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨136, true, (28529/250000)⟩, ⟨126, true, (258603/1000000)⟩, ⟨236, true, (97163/1000000)⟩, ⟨36, true, (14199/125000)⟩, ⟨678, true, (126697/1000000)⟩, ⟨467, true, (97349/500000)⟩, ⟨146, true, (56727/200000)⟩, ⟨46, true, (174169/1000000)⟩, ⟨679, true, (105271/1000000)⟩, ⟨145, false, (32983/62500)⟩, ⟨13, true, (10379/31250)⟩, ⟨123, true, (76941/250000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨234, true, (76941/250000)⟩, ⟨34, true, (14441/40000)⟩, ⟨568, true, (133257/1000000)⟩, ⟨689, true, (5071/40000)⟩, ⟨168, true, (168999/1000000)⟩, ⟨379, true, (12471/100000)⟩, ⟨246, true, (30441/250000)⟩, ⟨137, true, (216127/1000000)⟩, ⟨14, true, (262731/1000000)⟩, ⟨148, true, (36481/250000)⟩, ⟨235, true, (71137/250000)⟩, ⟨125, true, (85149/250000)⟩, ⟨15, true, (10379/31250)⟩, ⟨457, false, (215859/1000000)⟩, ⟨579, false, (208003/1000000)⟩, ⟨347, false, (112203/200000)⟩, ⟨567, true, (4203/40000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 24, 26, 28, 30, 31, 32, 38, 44, 45, 47, 49, 50, 54, 58, 59, 60, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 110, 111, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [30, 5, 68, 71, 14, 20], ⟨369, true, (102729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [31, 6, 69, 72, 37, 63], ⟨146, false, (233271/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [32, 7, 70, 73, 44, 35, 31], ⟨569, false, (579099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [47, 63, 25, 40, 46, 44], ⟨378, false, (281311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [46, 61, 24, 41, 14, 31, 81], ⟨17, true, (81069/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [47, 62, 25, 42, 75, 69, 17], ⟨478, true, (114211/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [47, 25, 73, 6, 78, 72, 70], ⟨456, true, (125541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 67, 69, 72, 23, 86, 17], ⟨37, true, (5813/15625)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (5813/15625)⟩, ⟨456, true, (125541/1000000)⟩, ⟨478, true, (114211/1000000)⟩, ⟨17, true, (81069/500000)⟩, ⟨378, false, (281311/500000)⟩, ⟨569, false, (579099/1000000)⟩, ⟨146, false, (233271/500000)⟩, ⟨369, true, (102729/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [17, 68, 70, 73, 23, 33, 19], ⟨237, true, (29273/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [18, 69, 71, 74, 55, 45], ⟨347, false, (274883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [19, 70, 72, 75, 43, 42], ⟨579, false, (641/3125)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 19, 68, 42, 37, 12, 85], ⟨127, true, (164603/1000000)⟩⟩, ⟨.polynomial 38, [15, 19, 83], ⟨34, true, (380761/1000000)⟩⟩, ⟨.polynomial 39, [91, 8, 73], ⟨15, true, (174069/500000)⟩⟩, ⟨.polynomial 63, [16, 35, 85], ⟨234, true, (311927/1000000)⟩⟩, ⟨.polynomial 40, [90, 3, 75], ⟨125, true, (350603/1000000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (350603/1000000)⟩, ⟨234, true, (311927/1000000)⟩, ⟨15, true, (174069/500000)⟩, ⟨34, true, (380761/1000000)⟩, ⟨127, true, (164603/1000000)⟩, ⟨579, false, (641/3125)⟩, ⟨347, false, (274883/500000)⟩, ⟨237, true, (29273/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [87, 16, 22], ⟨134, true, (490751/1000000)⟩⟩, ⟨.polynomial 42, [88, 85, 22], ⟨347, true, (190349/500000)⟩⟩, ⟨.polynomial 64, [18, 85, 37], ⟨138, true, (75223/200000)⟩⟩, ⟨.polynomial 44, [87, 86, 23], ⟨378, true, (312697/1000000)⟩⟩, ⟨.polynomial 45, [87, 19, 38], ⟨389, true, (40313/125000)⟩⟩, ⟨.polynomial 46, [8, 89, 13, 92, 11], ⟨36, true, (7959/62500)⟩⟩, ⟨.polynomial 65, [7, 90, 13, 93, 12], ⟨236, true, (20457/200000)⟩⟩, ⟨.polynomial 47, [6, 91, 94, 45, 13], ⟨136, true, (119577/1000000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (119577/1000000)⟩, ⟨236, true, (20457/200000)⟩, ⟨36, true, (7959/62500)⟩, ⟨389, true, (40313/125000)⟩, ⟨378, true, (312697/1000000)⟩, ⟨138, true, (75223/200000)⟩, ⟨347, true, (190349/500000)⟩, ⟨134, true, (490751/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 66, [11, 37, 47, 38, 60], ⟨49, true, (285997/1000000)⟩⟩, ⟨.polynomial 67, [12, 37, 0, 95, 70], ⟨48, true, (15543/125000)⟩⟩, ⟨.polynomial 5, [11, 88, 102, 8, 62], ⟨247, true, (283833/1000000)⟩⟩, ⟨.polynomial 68, [12, 40, 103, 41, 63], ⟨249, true, (403263/1000000)⟩⟩, ⟨.polynomial 69, [104, 89, 49, 52, 26], ⟨248, true, (130049/1000000)⟩⟩, ⟨.polynomial 6, [12, 93, 99, 95, 75], ⟨148, true, (30441/200000)⟩⟩, ⟨.polynomial 70, [40, 43, 107, 13, 82], ⟨139, true, (148827/1000000)⟩⟩, ⟨.polynomial 51, [13, 91, 68, 93, 59], ⟨137, true, (228331/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (228331/1000000)⟩, ⟨139, true, (148827/1000000)⟩, ⟨148, true, (30441/200000)⟩, ⟨248, true, (130049/1000000)⟩, ⟨249, true, (403263/1000000)⟩, ⟨247, true, (283833/1000000)⟩, ⟨48, true, (15543/125000)⟩, ⟨49, true, (285997/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [93, 23, 105, 14, 3, 100, 28], ⟨246, true, (33203/250000)⟩⟩, ⟨.polynomial 71, [102, 0, 17, 104, 44, 26, 31], ⟨235, true, (303487/1000000)⟩⟩, ⟨.polynomial 72, [113, 47, 20, 48, 44, 97, 78], ⟨49, true, (44089/125000)⟩⟩, ⟨.polynomial 16, [15, 94, 90, 104, 14, 95, 74], ⟨379, true, (26149/200000)⟩⟩, ⟨.polynomial 17, [118, 53, 115, 109, 116, 103, 84], ⟨68, true, (51663/500000)⟩⟩, ⟨.polynomial 18, [20, 110, 113, 104, 48, 98, 86], ⟨168, true, (177529/1000000)⟩⟩, ⟨.polynomial 20, [110, 0, 104, 105, 107, 99, 74], ⟨568, true, (67359/500000)⟩⟩, ⟨.polynomial 73, [101, 106, 7, 100, 21, 1, 75], ⟨678, true, (27037/200000)⟩⟩]
def state17 : List Endpoint := [⟨678, true, (27037/200000)⟩, ⟨568, true, (67359/500000)⟩, ⟨168, true, (177529/1000000)⟩, ⟨68, true, (51663/500000)⟩, ⟨379, true, (26149/200000)⟩, ⟨49, true, (44089/125000)⟩, ⟨235, true, (303487/1000000)⟩, ⟨246, true, (33203/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨678, true, (27037/200000)⟩, ⟨568, true, (67359/500000)⟩, ⟨168, true, (177529/1000000)⟩, ⟨68, true, (51663/500000)⟩, ⟨379, true, (26149/200000)⟩, ⟨49, true, (44089/125000)⟩, ⟨235, true, (303487/1000000)⟩, ⟨246, true, (33203/250000)⟩, ⟨137, true, (228331/1000000)⟩, ⟨139, true, (148827/1000000)⟩, ⟨148, true, (30441/200000)⟩, ⟨249, true, (403263/1000000)⟩, ⟨247, true, (283833/1000000)⟩, ⟨48, true, (15543/125000)⟩, ⟨136, true, (119577/1000000)⟩, ⟨236, true, (20457/200000)⟩, ⟨36, true, (7959/62500)⟩, ⟨138, true, (75223/200000)⟩, ⟨347, true, (190349/500000)⟩, ⟨125, true, (350603/1000000)⟩, ⟨15, true, (174069/500000)⟩, ⟨127, true, (164603/1000000)⟩, ⟨579, false, (641/3125)⟩, ⟨347, false, (274883/500000)⟩, ⟨237, true, (29273/100000)⟩, ⟨37, true, (5813/15625)⟩, ⟨478, true, (114211/1000000)⟩, ⟨146, true, (56727/200000)⟩, ⟨46, true, (174169/1000000)⟩, ⟨13, true, (10379/31250)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨349, true, (99/200)⟩, ⟨457, false, (215859/1000000)⟩, ⟨567, true, (4203/40000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 21, 22, 24, 26, 28, 29, 30, 31, 32, 34, 46, 47, 50, 52, 53, 54, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 74, [31, 70, 9, 64, 32, 2, 39], ⟨689, true, (41719/250000)⟩⟩, ⟨.polynomial 56, [83, 60, 21, 5, 30, 61, 48], ⟨79, true, (143371/1000000)⟩⟩, ⟨.polynomial 22, [18, 30, 76], ⟨34, true, (394513/1000000)⟩⟩, ⟨.polynomial 57, [18, 10, 77], ⟨234, true, (328097/1000000)⟩⟩, ⟨.polynomial 58, [78, 18, 31], ⟨134, true, (124053/250000)⟩⟩, ⟨.polynomial 75, [44, 43, 22], ⟨148, false, (118777/200000)⟩⟩, ⟨.polynomial 26, [20, 76, 8], ⟨138, true, (195053/500000)⟩⟩, ⟨.polynomial 59, [78, 77, 7], ⟨378, true, (64237/200000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (64237/200000)⟩, ⟨138, true, (195053/500000)⟩, ⟨148, false, (118777/200000)⟩, ⟨134, true, (124053/250000)⟩, ⟨234, true, (328097/1000000)⟩, ⟨34, true, (394513/1000000)⟩, ⟨79, true, (143371/1000000)⟩, ⟨689, true, (41719/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [4], ⟨123, true, (328097/1000000)⟩⟩, ⟨.polynomial 31, [29], ⟨13, true, (174069/500000)⟩⟩, ⟨.polynomial 32, [5], ⟨145, false, (125947/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [67, 81, 14, 27, 9, 15, 69], ⟨679, true, (108259/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [62, 82, 88, 27, 96, 9, 25], ⟨46, true, (190111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [63, 83, 89, 28, 92, 8, 23], ⟨146, true, (292357/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [64, 84, 90, 29, 26, 32, 40], ⟨467, true, (20779/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [65, 85, 91, 30, 26, 47, 45], ⟨469, true, (76729/250000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (76729/250000)⟩, ⟨467, true, (20779/100000)⟩, ⟨146, true, (292357/1000000)⟩, ⟨46, true, (190111/1000000)⟩, ⟨679, true, (108259/1000000)⟩, ⟨145, false, (125947/250000)⟩, ⟨13, true, (174069/500000)⟩, ⟨123, true, (328097/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [39, 1, 87, 90, 13, 41], ⟨36, true, (12967/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [40, 2, 88, 91, 13, 41], ⟨236, true, (5251/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [41, 3, 89, 92, 9, 97, 39], ⟨126, true, (55319/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [42, 4, 90, 93, 14, 27], ⟨136, true, (24513/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [43, 5, 91, 94, 52, 24], ⟨369, true, (26463/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [44, 6, 92, 95, 60, 86], ⟨146, false, (92267/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [45, 7, 93, 96, 67, 58, 44], ⟨569, false, (287527/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [70, 86, 31, 63, 69, 67], ⟨378, false, (559563/1000000)⟩⟩]
def state20 : List Endpoint := [⟨378, false, (559563/1000000)⟩, ⟨569, false, (287527/500000)⟩, ⟨146, false, (92267/200000)⟩, ⟨369, true, (26463/250000)⟩, ⟨136, true, (24513/200000)⟩, ⟨126, true, (55319/200000)⟩, ⟨236, true, (5251/50000)⟩, ⟨36, true, (12967/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [69, 84, 28, 64, 14, 44, 104], ⟨17, true, (42203/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [69, 27, 95, 5, 100, 94, 92], ⟨456, true, (62959/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 89, 91, 94, 23, 108, 16], ⟨37, true, (39021/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [16, 90, 92, 95, 23, 33, 18], ⟨237, true, (312573/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 91, 93, 96, 77, 67], ⟨347, false, (541629/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [18, 92, 94, 97, 66, 23], ⟨478, false, (420587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [19, 93, 95, 98, 66, 65], ⟨579, false, (40607/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 19, 91, 65, 50, 12, 108], ⟨127, true, (171187/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (171187/1000000)⟩, ⟨579, false, (40607/200000)⟩, ⟨478, false, (420587/1000000)⟩, ⟨347, false, (541629/1000000)⟩, ⟨237, true, (312573/1000000)⟩, ⟨37, true, (39021/100000)⟩, ⟨456, true, (62959/500000)⟩, ⟨17, true, (42203/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨127, true, (171187/1000000)⟩, ⟨579, false, (40607/200000)⟩, ⟨478, false, (420587/1000000)⟩, ⟨347, false, (541629/1000000)⟩, ⟨237, true, (312573/1000000)⟩, ⟨37, true, (39021/100000)⟩, ⟨456, true, (62959/500000)⟩, ⟨17, true, (42203/250000)⟩, ⟨378, false, (559563/1000000)⟩, ⟨146, false, (92267/200000)⟩, ⟨369, true, (26463/250000)⟩, ⟨136, true, (24513/200000)⟩, ⟨236, true, (5251/50000)⟩, ⟨36, true, (12967/100000)⟩, ⟨469, true, (76729/250000)⟩, ⟨467, true, (20779/100000)⟩, ⟨146, true, (292357/1000000)⟩, ⟨46, true, (190111/1000000)⟩, ⟨13, true, (174069/500000)⟩, ⟨123, true, (328097/1000000)⟩, ⟨378, true, (64237/200000)⟩, ⟨138, true, (195053/500000)⟩, ⟨689, true, (41719/250000)⟩, ⟨568, true, (67359/500000)⟩, ⟨168, true, (177529/1000000)⟩, ⟨379, true, (26149/200000)⟩, ⟨49, true, (44089/125000)⟩, ⟨246, true, (33203/250000)⟩, ⟨139, true, (148827/1000000)⟩, ⟨148, true, (30441/200000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 31, 33, 34, 36, 37, 39, 41, 42, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 56, 58, 59, 70, 21, 28], ⟨137, true, (231631/1000000)⟩⟩, ⟨.polynomial 38, [14, 18, 73], ⟨34, true, (412781/1000000)⟩⟩, ⟨.polynomial 39, [81, 9, 63], ⟨15, true, (88703/250000)⟩⟩, ⟨.polynomial 63, [15, 30, 75], ⟨234, true, (20677/62500)⟩⟩, ⟨.polynomial 40, [80, 4, 65], ⟨125, true, (357187/1000000)⟩⟩, ⟨.polynomial 41, [77, 16, 21], ⟨134, true, (253961/500000)⟩⟩, ⟨.polynomial 42, [78, 75, 21], ⟨347, true, (39379/100000)⟩⟩, ⟨.polynomial 43, [79, 17, 21], ⟨349, true, (63221/125000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (63221/125000)⟩, ⟨347, true, (39379/100000)⟩, ⟨134, true, (253961/500000)⟩, ⟨125, true, (357187/1000000)⟩, ⟨234, true, (20677/62500)⟩, ⟨15, true, (88703/250000)⟩, ⟨34, true, (412781/1000000)⟩, ⟨137, true, (231631/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [19, 76, 32], ⟨138, true, (196547/500000)⟩⟩, ⟨.polynomial 45, [77, 19, 31], ⟨389, true, (11429/31250)⟩⟩, ⟨.polynomial 46, [8, 79, 15, 82, 13], ⟨36, true, (34469/250000)⟩⟩, ⟨.polynomial 65, [7, 80, 15, 83, 14], ⟨236, true, (4419/40000)⟩⟩, ⟨.polynomial 47, [6, 81, 84, 11, 15], ⟨136, true, (15873/125000)⟩⟩, ⟨.polynomial 76, [85, 38, 5, 82, 16], ⟨369, true, (109291/1000000)⟩⟩, ⟨.polynomial 67, [12, 44, 40, 85, 60], ⟨48, true, (139603/1000000)⟩⟩, ⟨.polynomial 5, [11, 78, 92, 8, 52], ⟨247, true, (294649/1000000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (294649/1000000)⟩, ⟨48, true, (139603/1000000)⟩, ⟨369, true, (109291/1000000)⟩, ⟨136, true, (15873/125000)⟩, ⟨236, true, (4419/40000)⟩, ⟨36, true, (34469/250000)⟩, ⟨389, true, (11429/31250)⟩, ⟨138, true, (196547/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [12, 47, 93, 8, 53], ⟨249, true, (415397/1000000)⟩⟩, ⟨.polynomial 69, [94, 79, 44, 46, 26], ⟨248, true, (6841/50000)⟩⟩, ⟨.polynomial 6, [12, 83, 89, 85, 65], ⟨148, true, (155601/1000000)⟩⟩, ⟨.polynomial 70, [37, 50, 97, 13, 72], ⟨139, true, (97/625)⟩⟩, ⟨.polynomial 51, [13, 81, 58, 83, 52], ⟨137, true, (233971/1000000)⟩⟩, ⟨.polynomial 53, [83, 25, 95, 14, 3, 90, 29], ⟨246, true, (140137/1000000)⟩⟩, ⟨.polynomial 71, [92, 0, 17, 94, 41, 28, 31], ⟨235, true, (322451/1000000)⟩⟩, ⟨.polynomial 72, [103, 54, 20, 15, 41, 87, 68], ⟨49, true, (362539/1000000)⟩⟩]
def state24 : List Endpoint := [⟨49, true, (362539/1000000)⟩, ⟨235, true, (322451/1000000)⟩, ⟨246, true, (140137/1000000)⟩, ⟨137, true, (233971/1000000)⟩, ⟨139, true, (97/625)⟩, ⟨148, true, (155601/1000000)⟩, ⟨248, true, (6841/50000)⟩, ⟨249, true, (415397/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 16, [44, 84, 80, 94, 14, 85, 64], ⟨379, true, (136549/1000000)⟩⟩, ⟨.polynomial 77, [23, 86, 19, 104, 43, 91, 78], ⟨357, true, (156711/1000000)⟩⟩, ⟨.polynomial 78, [7, 0, 17, 92, 97, 87, 63], ⟨578, true, (2413/25000)⟩⟩, ⟨.polynomial 17, [110, 50, 107, 101, 108, 95, 76], ⟨68, true, (51753/500000)⟩⟩, ⟨.polynomial 18, [22, 102, 105, 96, 47, 90, 78], ⟨168, true, (182813/1000000)⟩⟩, ⟨.polynomial 20, [102, 0, 96, 97, 99, 91, 66], ⟨568, true, (135623/1000000)⟩⟩, ⟨.polynomial 73, [93, 98, 9, 92, 23, 1, 67], ⟨678, true, (71011/500000)⟩⟩, ⟨.polynomial 74, [62, 99, 11, 93, 23, 2, 68], ⟨689, true, (21757/125000)⟩⟩]
def state25 : List Endpoint := [⟨689, true, (21757/125000)⟩, ⟨678, true, (71011/500000)⟩, ⟨568, true, (135623/1000000)⟩, ⟨168, true, (182813/1000000)⟩, ⟨68, true, (51753/500000)⟩, ⟨578, true, (2413/25000)⟩, ⟨357, true, (156711/1000000)⟩, ⟨379, true, (136549/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 56, [112, 89, 29, 7, 50, 90, 77], ⟨79, true, (29683/200000)⟩⟩, ⟨.polynomial 22, [22, 50, 105], ⟨34, true, (420987/1000000)⟩⟩, ⟨.polynomial 57, [22, 12, 106], ⟨234, true, (85903/250000)⟩⟩, ⟨.polynomial 58, [107, 22, 51], ⟨134, true, (512341/1000000)⟩⟩, ⟨.polynomial 75, [73, 72, 27], ⟨148, false, (288453/500000)⟩⟩, ⟨.polynomial 24, [109, 23, 51], ⟨349, true, (509207/1000000)⟩⟩, ⟨.polynomial 26, [25, 106, 9], ⟨138, true, (402797/1000000)⟩⟩, ⟨.polynomial 59, [108, 107, 8], ⟨378, true, (164011/500000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (164011/500000)⟩, ⟨138, true, (402797/1000000)⟩, ⟨349, true, (509207/1000000)⟩, ⟨148, false, (288453/500000)⟩, ⟨134, true, (512341/1000000)⟩, ⟨234, true, (85903/250000)⟩, ⟨34, true, (420987/1000000)⟩, ⟨79, true, (29683/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨378, true, (164011/500000)⟩, ⟨138, true, (402797/1000000)⟩, ⟨349, true, (509207/1000000)⟩, ⟨148, false, (288453/500000)⟩, ⟨134, true, (512341/1000000)⟩, ⟨234, true, (85903/250000)⟩, ⟨34, true, (420987/1000000)⟩, ⟨79, true, (29683/200000)⟩, ⟨689, true, (21757/125000)⟩, ⟨568, true, (135623/1000000)⟩, ⟨168, true, (182813/1000000)⟩, ⟨68, true, (51753/500000)⟩, ⟨578, true, (2413/25000)⟩, ⟨357, true, (156711/1000000)⟩, ⟨379, true, (136549/1000000)⟩, ⟨49, true, (362539/1000000)⟩, ⟨235, true, (322451/1000000)⟩, ⟨246, true, (140137/1000000)⟩, ⟨137, true, (233971/1000000)⟩, ⟨139, true, (97/625)⟩, ⟨148, true, (155601/1000000)⟩, ⟨249, true, (415397/1000000)⟩, ⟨247, true, (294649/1000000)⟩, ⟨48, true, (139603/1000000)⟩, ⟨236, true, (4419/40000)⟩, ⟨36, true, (34469/250000)⟩, ⟨347, true, (39379/100000)⟩, ⟨125, true, (357187/1000000)⟩, ⟨15, true, (88703/250000)⟩, ⟨127, true, (171187/1000000)⟩, ⟨579, false, (40607/200000)⟩, ⟨478, false, (420587/1000000)⟩, ⟨347, false, (541629/1000000)⟩, ⟨237, true, (312573/1000000)⟩, ⟨37, true, (39021/100000)⟩, ⟨46, true, (190111/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 33, 35, 37, 40, 41, 42, 43, 44, 45, 57, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 30, [5], ⟨123, true, (85903/250000)⟩⟩, ⟨.polynomial 31, [29], ⟨13, true, (88703/250000)⟩⟩, ⟨.polynomial 32, [6], ⟨145, false, (487659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 79, 38, 28, 86, 16, 73], ⟨567, true, (107657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [63, 76, 15, 29, 11, 18, 65], ⟨679, true, (27543/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [61, 68, 12, 88, 28, 74, 41], ⟨478, true, (28661/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [59, 78, 84, 30, 92, 12, 29], ⟨46, true, (102251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [60, 79, 85, 31, 88, 11, 27], ⟨146, true, (297757/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (297757/1000000)⟩, ⟨46, true, (102251/500000)⟩, ⟨478, true, (28661/250000)⟩, ⟨679, true, (27543/250000)⟩, ⟨567, true, (107657/1000000)⟩, ⟨145, false, (487659/1000000)⟩, ⟨13, true, (88703/250000)⟩, ⟨123, true, (85903/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [61, 80, 86, 32, 30, 34, 2], ⟨467, true, (13323/62500)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [62, 81, 87, 33, 30, 11, 45], ⟨469, true, (312569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [42, 1, 83, 86, 16, 44], ⟨36, true, (27857/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [43, 2, 84, 87, 16, 44], ⟨236, true, (112669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [44, 3, 85, 88, 11, 93, 41], ⟨126, true, (28887/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [45, 4, 86, 89, 17, 31], ⟨136, true, (8009/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [46, 5, 87, 90, 16, 28], ⟨369, true, (110879/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [47, 6, 88, 91, 58, 82], ⟨146, false, (228717/500000)⟩⟩]
def state28 : List Endpoint := [⟨146, false, (228717/500000)⟩, ⟨369, true, (110879/1000000)⟩, ⟨136, true, (8009/62500)⟩, ⟨126, true, (28887/100000)⟩, ⟨236, true, (112669/1000000)⟩, ⟨36, true, (27857/200000)⟩, ⟨469, true, (312569/1000000)⟩, ⟨467, true, (13323/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [48, 7, 89, 92, 58, 47], ⟨468, false, (7021/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [49, 8, 90, 93, 65, 57, 47], ⟨569, false, (286011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [68, 83, 36, 31, 67, 65], ⟨378, false, (558149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [67, 82, 33, 32, 17, 47, 101], ⟨17, true, (172813/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [67, 30, 92, 6, 97, 91, 89], ⟨456, true, (15769/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 86, 88, 91, 27, 105, 19], ⟨37, true, (200389/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [19, 87, 89, 92, 27, 38, 21], ⟨237, true, (165261/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 88, 90, 93, 75, 66], ⟨347, false, (33481/62500)⟩⟩]
def state29 : List Endpoint := [⟨347, false, (33481/62500)⟩, ⟨237, true, (165261/500000)⟩, ⟨37, true, (200389/500000)⟩, ⟨456, true, (15769/125000)⟩, ⟨17, true, (172813/1000000)⟩, ⟨378, false, (558149/1000000)⟩, ⟨569, false, (286011/500000)⟩, ⟨468, false, (7021/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [21, 89, 91, 94, 65, 27], ⟨478, false, (6318/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [22, 90, 92, 95, 65, 64], ⟨579, false, (100757/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 21, 89, 22, 53, 13, 105], ⟨127, true, (175727/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 88, 90, 39, 101, 28, 46], ⟨137, true, (237997/1000000)⟩⟩, ⟨.polynomial 38, [17, 21, 104], ⟨34, true, (436787/1000000)⟩⟩, ⟨.polynomial 39, [112, 9, 94], ⟨15, true, (358813/1000000)⟩⟩, ⟨.polynomial 63, [18, 47, 106], ⟨234, true, (172903/500000)⟩⟩, ⟨.polynomial 40, [111, 4, 96], ⟨125, true, (361727/1000000)⟩⟩]
def state30 : List Endpoint := [⟨125, true, (361727/1000000)⟩, ⟨234, true, (172903/500000)⟩, ⟨15, true, (358813/1000000)⟩, ⟨34, true, (436787/1000000)⟩, ⟨137, true, (237997/1000000)⟩, ⟨127, true, (175727/1000000)⟩, ⟨579, false, (100757/500000)⟩, ⟨478, false, (6318/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨125, true, (361727/1000000)⟩, ⟨234, true, (172903/500000)⟩, ⟨15, true, (358813/1000000)⟩, ⟨34, true, (436787/1000000)⟩, ⟨137, true, (237997/1000000)⟩, ⟨127, true, (175727/1000000)⟩, ⟨579, false, (100757/500000)⟩, ⟨478, false, (6318/15625)⟩, ⟨347, false, (33481/62500)⟩, ⟨237, true, (165261/500000)⟩, ⟨37, true, (200389/500000)⟩, ⟨456, true, (15769/125000)⟩, ⟨378, false, (558149/1000000)⟩, ⟨468, false, (7021/25000)⟩, ⟨146, false, (228717/500000)⟩, ⟨369, true, (110879/1000000)⟩, ⟨136, true, (8009/62500)⟩, ⟨469, true, (312569/1000000)⟩, ⟨467, true, (13323/62500)⟩, ⟨146, true, (297757/1000000)⟩, ⟨46, true, (102251/500000)⟩, ⟨13, true, (88703/250000)⟩, ⟨123, true, (85903/250000)⟩, ⟨378, true, (164011/500000)⟩, ⟨148, false, (288453/500000)⟩, ⟨689, true, (21757/125000)⟩, ⟨568, true, (135623/1000000)⟩, ⟨168, true, (182813/1000000)⟩, ⟨357, true, (156711/1000000)⟩, ⟨379, true, (136549/1000000)⟩, ⟨49, true, (362539/1000000)⟩, ⟨246, true, (140137/1000000)⟩, ⟨148, true, (155601/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 22, 23, 24, 25, 30, 31, 32, 35, 40, 41, 42, 45, 46, 47, 49, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 41, [73, 16, 19], ⟨134, true, (518901/1000000)⟩⟩, ⟨.polynomial 42, [74, 71, 19], ⟨347, true, (6237/15625)⟩⟩, ⟨.polynomial 43, [75, 17, 19], ⟨349, true, (16139/31250)⟩⟩, ⟨.polynomial 64, [19, 72, 30], ⟨138, true, (403957/1000000)⟩⟩, ⟨.polynomial 45, [73, 19, 29], ⟨389, true, (75587/200000)⟩⟩, ⟨.polynomial 46, [8, 75, 15, 78, 13], ⟨36, true, (72703/500000)⟩⟩, ⟨.polynomial 65, [7, 76, 15, 79, 14], ⟨236, true, (58707/500000)⟩⟩, ⟨.polynomial 47, [6, 77, 80, 11, 15], ⟨136, true, (131401/1000000)⟩⟩]
def state31 : List Endpoint := [⟨136, true, (131401/1000000)⟩, ⟨236, true, (58707/500000)⟩, ⟨36, true, (72703/500000)⟩, ⟨389, true, (75587/200000)⟩, ⟨138, true, (403957/1000000)⟩, ⟨349, true, (16139/31250)⟩, ⟨347, true, (6237/15625)⟩, ⟨134, true, (518901/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 76, [81, 37, 5, 78, 16], ⟨369, true, (28341/250000)⟩⟩, ⟨.polynomial 67, [12, 42, 39, 81, 57], ⟨48, true, (146519/1000000)⟩⟩, ⟨.polynomial 5, [11, 74, 87, 8, 50], ⟨247, true, (300021/1000000)⟩⟩, ⟨.polynomial 68, [12, 45, 88, 8, 51], ⟨249, true, (85277/200000)⟩⟩, ⟨.polynomial 69, [89, 75, 43, 44, 26], ⟨248, true, (17683/125000)⟩⟩, ⟨.polynomial 6, [12, 79, 85, 81, 37], ⟨345, true, (1029/8000)⟩⟩, ⟨.polynomial 6, [13, 80, 86, 82, 63], ⟨148, true, (39443/250000)⟩⟩, ⟨.polynomial 70, [36, 49, 93, 14, 70], ⟨139, true, (158329/1000000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (158329/1000000)⟩, ⟨148, true, (39443/250000)⟩, ⟨345, true, (1029/8000)⟩, ⟨248, true, (17683/125000)⟩, ⟨249, true, (85277/200000)⟩, ⟨247, true, (300021/1000000)⟩, ⟨48, true, (146519/1000000)⟩, ⟨369, true, (28341/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 51, [14, 78, 44, 80, 51], ⟨137, true, (239493/1000000)⟩⟩, ⟨.polynomial 53, [80, 26, 91, 15, 4, 87, 29], ⟨246, true, (145153/1000000)⟩⟩, ⟨.polynomial 71, [89, 0, 18, 91, 40, 29, 32], ⟨235, true, (336379/1000000)⟩⟩, ⟨.polynomial 72, [99, 53, 21, 16, 40, 84, 66], ⟨49, true, (46241/125000)⟩⟩, ⟨.polynomial 16, [43, 81, 78, 91, 15, 82, 62], ⟨379, true, (69343/500000)⟩⟩, ⟨.polynomial 77, [24, 83, 20, 100, 42, 88, 76], ⟨357, true, (161857/1000000)⟩⟩, ⟨.polynomial 78, [7, 0, 18, 89, 94, 84, 62], ⟨578, true, (99519/1000000)⟩⟩, ⟨.polynomial 17, [106, 49, 103, 97, 104, 92, 74], ⟨68, true, (51809/500000)⟩⟩]
def state33 : List Endpoint := [⟨68, true, (51809/500000)⟩, ⟨578, true, (99519/1000000)⟩, ⟨357, true, (161857/1000000)⟩, ⟨379, true, (69343/500000)⟩, ⟨49, true, (46241/125000)⟩, ⟨235, true, (336379/1000000)⟩, ⟨246, true, (145153/1000000)⟩, ⟨137, true, (239493/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 18, [23, 98, 101, 93, 46, 87, 76], ⟨168, true, (186547/1000000)⟩⟩, ⟨.polynomial 73, [89, 94, 8, 88, 23, 0, 65], ⟨678, true, (29233/200000)⟩⟩, ⟨.polynomial 74, [60, 95, 10, 89, 23, 1, 66], ⟨689, true, (89921/500000)⟩⟩, ⟨.polynomial 56, [107, 86, 29, 6, 48, 87, 74], ⟨79, true, (150621/1000000)⟩⟩, ⟨.polynomial 22, [22, 48, 101], ⟨34, true, (110727/250000)⟩⟩, ⟨.polynomial 57, [22, 11, 102], ⟨234, true, (355567/1000000)⟩⟩, ⟨.polynomial 58, [103, 22, 49], ⟨134, true, (261079/500000)⟩⟩, ⟨.polynomial 24, [104, 22, 48], ⟨349, true, (518933/1000000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (518933/1000000)⟩, ⟨134, true, (261079/500000)⟩, ⟨234, true, (355567/1000000)⟩, ⟨34, true, (110727/250000)⟩, ⟨79, true, (150621/1000000)⟩, ⟨689, true, (89921/500000)⟩, ⟨678, true, (29233/200000)⟩, ⟨168, true, (186547/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 26, [24, 101, 7], ⟨138, true, (102737/250000)⟩⟩, ⟨.polynomial 59, [103, 102, 7], ⟨378, true, (66433/200000)⟩⟩, ⟨.polynomial 79, [48, 47, 9], ⟨148, false, (551727/1000000)⟩⟩, ⟨.polynomial 30, [5], ⟨123, true, (355567/1000000)⟩⟩, ⟨.polynomial 31, [38], ⟨13, true, (358813/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨145, false, (238921/500000)⟩⟩, ⟨.polynomial 80, [24], ⟨135, false, (6971/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [96, 112, 59, 33, 118, 17, 106], ⟨567, true, (2751/25000)⟩⟩]
def state35 : List Endpoint := [⟨567, true, (2751/25000)⟩, ⟨135, false, (6971/8000)⟩, ⟨145, false, (238921/500000)⟩, ⟨13, true, (358813/1000000)⟩, ⟨123, true, (355567/1000000)⟩, ⟨148, false, (551727/1000000)⟩, ⟨378, true, (66433/200000)⟩, ⟨138, true, (102737/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨567, true, (2751/25000)⟩, ⟨135, false, (6971/8000)⟩, ⟨145, false, (238921/500000)⟩, ⟨13, true, (358813/1000000)⟩, ⟨123, true, (355567/1000000)⟩, ⟨148, false, (551727/1000000)⟩, ⟨378, true, (66433/200000)⟩, ⟨138, true, (102737/250000)⟩, ⟨349, true, (518933/1000000)⟩, ⟨134, true, (261079/500000)⟩, ⟨234, true, (355567/1000000)⟩, ⟨34, true, (110727/250000)⟩, ⟨79, true, (150621/1000000)⟩, ⟨689, true, (89921/500000)⟩, ⟨168, true, (186547/1000000)⟩, ⟨68, true, (51809/500000)⟩, ⟨578, true, (99519/1000000)⟩, ⟨357, true, (161857/1000000)⟩, ⟨379, true, (69343/500000)⟩, ⟨49, true, (46241/125000)⟩, ⟨235, true, (336379/1000000)⟩, ⟨246, true, (145153/1000000)⟩, ⟨137, true, (239493/1000000)⟩, ⟨139, true, (158329/1000000)⟩, ⟨148, true, (39443/250000)⟩, ⟨345, true, (1029/8000)⟩, ⟨249, true, (85277/200000)⟩, ⟨247, true, (300021/1000000)⟩, ⟨48, true, (146519/1000000)⟩, ⟨236, true, (58707/500000)⟩, ⟨36, true, (72703/500000)⟩, ⟨347, true, (6237/15625)⟩, ⟨125, true, (361727/1000000)⟩, ⟨15, true, (358813/1000000)⟩, ⟨127, true, (175727/1000000)⟩, ⟨579, false, (100757/500000)⟩, ⟨478, false, (6318/15625)⟩, ⟨347, false, (33481/62500)⟩, ⟨237, true, (165261/500000)⟩, ⟨37, true, (200389/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (141208199/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 34, 38, 40, 42, 45, 46, 47, 48, 49, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [62, 74, 15, 30, 12, 18, 64], ⟨679, true, (110939/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [60, 67, 13, 85, 29, 72, 41], ⟨478, true, (57809/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [58, 76, 81, 31, 89, 13, 30], ⟨46, true, (106577/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [59, 77, 82, 32, 85, 12, 27], ⟨146, true, (150551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [60, 78, 83, 33, 31, 35, 2], ⟨467, true, (216031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [61, 79, 84, 34, 31, 13, 45], ⟨469, true, (317013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [43, 1, 81, 84, 17, 45], ⟨36, true, (36617/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [44, 2, 82, 85, 17, 45], ⟨236, true, (119109/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (119109/1000000)⟩, ⟨36, true, (36617/250000)⟩, ⟨469, true, (317013/1000000)⟩, ⟨467, true, (216031/1000000)⟩, ⟨146, true, (150551/500000)⟩, ⟨46, true, (106577/500000)⟩, ⟨478, true, (57809/500000)⟩, ⟨679, true, (110939/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [45, 3, 83, 86, 12, 90, 42], ⟨126, true, (297837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [46, 4, 84, 87, 18, 31], ⟨136, true, (132227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [47, 5, 85, 88, 18, 28], ⟨369, true, (57083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [48, 6, 86, 89, 58, 81], ⟨146, false, (90903/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [49, 7, 87, 90, 58, 48], ⟨468, false, (135753/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [50, 8, 88, 91, 65, 57, 48], ⟨569, false, (284877/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [15, 82, 36, 31, 67, 65], ⟨378, false, (555983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [67, 81, 33, 32, 18, 48, 98], ⟨17, true, (174787/1000000)⟩⟩]
def state37 : List Endpoint := [⟨17, true, (174787/1000000)⟩, ⟨378, false, (555983/1000000)⟩, ⟨569, false, (284877/500000)⟩, ⟨468, false, (135753/500000)⟩, ⟨146, false, (90903/200000)⟩, ⟨369, true, (57083/500000)⟩, ⟨136, true, (132227/1000000)⟩, ⟨126, true, (297837/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [67, 30, 90, 6, 41, 89, 87], ⟨456, true, (127701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 85, 87, 89, 28, 102, 20], ⟨37, true, (408433/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [20, 86, 88, 90, 28, 38, 22], ⟨237, true, (343847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [21, 87, 89, 91, 74, 66], ⟨347, false, (531889/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [22, 88, 90, 92, 65, 25], ⟨478, false, (385429/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [23, 89, 91, 93, 65, 64], ⟨579, false, (200539/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 21, 88, 22, 54, 13, 102], ⟨127, true, (4469/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [71, 87, 89, 39, 99, 30, 46], ⟨137, true, (120689/500000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (120689/500000)⟩, ⟨127, true, (4469/25000)⟩, ⟨579, false, (200539/1000000)⟩, ⟨478, false, (385429/1000000)⟩, ⟨347, false, (531889/1000000)⟩, ⟨237, true, (343847/1000000)⟩, ⟨37, true, (408433/1000000)⟩, ⟨456, true, (127701/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨137, true, (120689/500000)⟩, ⟨127, true, (4469/25000)⟩, ⟨579, false, (200539/1000000)⟩, ⟨478, false, (385429/1000000)⟩, ⟨347, false, (531889/1000000)⟩, ⟨237, true, (343847/1000000)⟩, ⟨37, true, (408433/1000000)⟩, ⟨456, true, (127701/1000000)⟩, ⟨17, true, (174787/1000000)⟩, ⟨378, false, (555983/1000000)⟩, ⟨468, false, (135753/500000)⟩, ⟨146, false, (90903/200000)⟩, ⟨369, true, (57083/500000)⟩, ⟨136, true, (132227/1000000)⟩, ⟨236, true, (119109/1000000)⟩, ⟨36, true, (36617/250000)⟩, ⟨469, true, (317013/1000000)⟩, ⟨467, true, (216031/1000000)⟩, ⟨146, true, (150551/500000)⟩, ⟨46, true, (106577/500000)⟩, ⟨135, false, (6971/8000)⟩, ⟨13, true, (358813/1000000)⟩, ⟨123, true, (355567/1000000)⟩, ⟨148, false, (551727/1000000)⟩, ⟨378, true, (66433/200000)⟩, ⟨689, true, (89921/500000)⟩, ⟨168, true, (186547/1000000)⟩, ⟨357, true, (161857/1000000)⟩, ⟨379, true, (69343/500000)⟩, ⟨49, true, (46241/125000)⟩, ⟨246, true, (145153/1000000)⟩, ⟨139, true, (158329/1000000)⟩, ⟨148, true, (39443/250000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 25, 27, 28, 29, 30, 37, 38, 41, 42, 43, 45, 47, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [15, 19, 70], ⟨34, true, (226311/500000)⟩⟩, ⟨.polynomial 39, [77, 9, 61], ⟨15, true, (360787/1000000)⟩⟩, ⟨.polynomial 63, [16, 32, 72], ⟨234, true, (178631/500000)⟩⟩, ⟨.polynomial 40, [76, 4, 63], ⟨125, true, (9119/25000)⟩⟩, ⟨.polynomial 41, [74, 17, 22], ⟨134, true, (526329/1000000)⟩⟩, ⟨.polynomial 42, [75, 72, 22], ⟨347, true, (402031/1000000)⟩⟩, ⟨.polynomial 43, [76, 18, 22], ⟨349, true, (524179/1000000)⟩⟩, ⟨.polynomial 64, [20, 73, 33], ⟨138, true, (205887/500000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (205887/500000)⟩, ⟨349, true, (524179/1000000)⟩, ⟨347, true, (402031/1000000)⟩, ⟨134, true, (526329/1000000)⟩, ⟨125, true, (9119/25000)⟩, ⟨234, true, (178631/500000)⟩, ⟨15, true, (360787/1000000)⟩, ⟨34, true, (226311/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [74, 20, 33], ⟨389, true, (6047/15625)⟩⟩, ⟨.polynomial 81, [8, 40, 30, 2, 49], ⟨39, true, (360257/1000000)⟩⟩, ⟨.polynomial 46, [9, 77, 16, 80, 14], ⟨36, true, (75277/500000)⟩⟩, ⟨.polynomial 65, [8, 78, 16, 81, 15], ⟨236, true, (122587/1000000)⟩⟩, ⟨.polynomial 47, [7, 79, 82, 12, 16], ⟨136, true, (16779/125000)⟩⟩, ⟨.polynomial 76, [83, 41, 6, 80, 17], ⟨369, true, (1159/10000)⟩⟩, ⟨.polynomial 67, [13, 47, 43, 83, 61], ⟨48, true, (151183/1000000)⟩⟩, ⟨.polynomial 5, [12, 77, 89, 9, 55], ⟨247, true, (303331/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (303331/1000000)⟩, ⟨48, true, (151183/1000000)⟩, ⟨369, true, (1159/10000)⟩, ⟨136, true, (16779/125000)⟩, ⟨236, true, (122587/1000000)⟩, ⟨36, true, (75277/500000)⟩, ⟨39, true, (360257/1000000)⟩, ⟨389, true, (6047/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [13, 50, 90, 9, 56], ⟨249, true, (43451/100000)⟩⟩, ⟨.polynomial 69, [91, 78, 47, 49, 28], ⟨248, true, (9049/62500)⟩⟩, ⟨.polynomial 6, [13, 81, 87, 83, 41], ⟨345, true, (135747/1000000)⟩⟩, ⟨.polynomial 6, [14, 82, 88, 84, 67], ⟨148, true, (3981/25000)⟩⟩, ⟨.polynomial 50, [41, 85, 18, 15, 40], ⟨14, true, (332809/1000000)⟩⟩, ⟨.polynomial 70, [42, 55, 96, 16, 75], ⟨139, true, (160309/1000000)⟩⟩, ⟨.polynomial 51, [16, 82, 49, 84, 57], ⟨137, true, (242943/1000000)⟩⟩, ⟨.polynomial 53, [84, 28, 94, 17, 5, 90, 32], ⟨246, true, (74491/500000)⟩⟩]
def state41 : List Endpoint := [⟨246, true, (74491/500000)⟩, ⟨137, true, (242943/1000000)⟩, ⟨139, true, (160309/1000000)⟩, ⟨14, true, (332809/1000000)⟩, ⟨148, true, (3981/25000)⟩, ⟨345, true, (135747/1000000)⟩, ⟨248, true, (9049/62500)⟩, ⟨249, true, (43451/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 71, [92, 0, 20, 94, 46, 31, 35], ⟨235, true, (43519/125000)⟩⟩, ⟨.polynomial 82, [24, 84, 18, 23, 15, 90, 45], ⟨49, true, (23793/62500)⟩⟩, ⟨.polynomial 16, [50, 85, 82, 94, 17, 86, 68], ⟨379, true, (14017/100000)⟩⟩, ⟨.polynomial 77, [26, 87, 22, 103, 48, 91, 81], ⟨357, true, (20653/125000)⟩⟩, ⟨.polynomial 78, [8, 0, 20, 92, 97, 88, 68], ⟨578, true, (127/1250)⟩⟩, ⟨.polynomial 18, [24, 100, 103, 95, 51, 90, 80], ⟨168, true, (94639/500000)⟩⟩, ⟨.polynomial 73, [92, 96, 7, 91, 24, 0, 70], ⟨678, true, (74437/500000)⟩⟩, ⟨.polynomial 74, [65, 97, 9, 92, 24, 1, 71], ⟨689, true, (184083/1000000)⟩⟩]
def state42 : List Endpoint := [⟨689, true, (184083/1000000)⟩, ⟨678, true, (74437/500000)⟩, ⟨168, true, (94639/500000)⟩, ⟨578, true, (127/1250)⟩, ⟨357, true, (20653/125000)⟩, ⟨379, true, (14017/100000)⟩, ⟨49, true, (23793/62500)⟩, ⟨235, true, (43519/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 56, [109, 89, 30, 5, 53, 90, 52], ⟨79, true, (76431/500000)⟩⟩, ⟨.polynomial 83, [8, 90, 29, 6, 55, 91, 53], ⟨279, true, (133781/1000000)⟩⟩, ⟨.polynomial 22, [23, 53, 104], ⟨34, true, (114177/250000)⟩⟩, ⟨.polynomial 57, [23, 11, 105], ⟨234, true, (364569/1000000)⟩⟩, ⟨.polynomial 58, [106, 23, 54], ⟨134, true, (264167/500000)⟩⟩, ⟨.polynomial 24, [107, 23, 53], ⟨349, true, (525913/1000000)⟩⟩, ⟨.polynomial 26, [25, 104, 8], ⟨138, true, (41651/100000)⟩⟩, ⟨.polynomial 59, [106, 105, 8], ⟨378, true, (167437/500000)⟩⟩]
def state43 : List Endpoint := [⟨378, true, (167437/500000)⟩, ⟨138, true, (41651/100000)⟩, ⟨349, true, (525913/1000000)⟩, ⟨134, true, (264167/500000)⟩, ⟨234, true, (364569/1000000)⟩, ⟨34, true, (114177/250000)⟩, ⟨279, true, (133781/1000000)⟩, ⟨79, true, (76431/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨378, true, (167437/500000)⟩, ⟨138, true, (41651/100000)⟩, ⟨349, true, (525913/1000000)⟩, ⟨134, true, (264167/500000)⟩, ⟨234, true, (364569/1000000)⟩, ⟨34, true, (114177/250000)⟩, ⟨279, true, (133781/1000000)⟩, ⟨79, true, (76431/500000)⟩, ⟨689, true, (184083/1000000)⟩, ⟨168, true, (94639/500000)⟩, ⟨578, true, (127/1250)⟩, ⟨357, true, (20653/125000)⟩, ⟨379, true, (14017/100000)⟩, ⟨49, true, (23793/62500)⟩, ⟨235, true, (43519/125000)⟩, ⟨246, true, (74491/500000)⟩, ⟨137, true, (242943/1000000)⟩, ⟨139, true, (160309/1000000)⟩, ⟨14, true, (332809/1000000)⟩, ⟨148, true, (3981/25000)⟩, ⟨345, true, (135747/1000000)⟩, ⟨249, true, (43451/100000)⟩, ⟨247, true, (303331/1000000)⟩, ⟨48, true, (151183/1000000)⟩, ⟨236, true, (122587/1000000)⟩, ⟨36, true, (75277/500000)⟩, ⟨347, true, (402031/1000000)⟩, ⟨125, true, (9119/25000)⟩, ⟨15, true, (360787/1000000)⟩, ⟨127, true, (4469/25000)⟩, ⟨579, false, (200539/1000000)⟩, ⟨478, false, (385429/1000000)⟩, ⟨347, false, (531889/1000000)⟩, ⟨237, true, (343847/1000000)⟩, ⟨37, true, (408433/1000000)⟩, ⟨17, true, (174787/1000000)⟩, ⟨468, false, (135753/500000)⟩, ⟨146, false, (90903/200000)⟩, ⟨46, true, (106577/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (44020269439/63001000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 34, 36, 38, 41, 42, 43, 44, 45, 46, 48, 50, 51, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [37, 36, 9], ⟨148, false, (536743/1000000)⟩⟩, ⟨.polynomial 30, [5], ⟨123, true, (364569/1000000)⟩⟩, ⟨.polynomial 31, [30], ⟨13, true, (360787/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨145, false, (235833/500000)⟩⟩, ⟨.polynomial 80, [24], ⟨135, false, (864253/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 81, 43, 30, 87, 16, 75], ⟨567, true, (11163/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [64, 70, 13, 88, 29, 75, 45], ⟨478, true, (29069/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [62, 79, 84, 31, 92, 12, 30], ⟨46, true, (109389/500000)⟩⟩]
def state44 : List Endpoint := [⟨46, true, (109389/500000)⟩, ⟨478, true, (29069/250000)⟩, ⟨567, true, (11163/100000)⟩, ⟨135, false, (864253/1000000)⟩, ⟨145, false, (235833/500000)⟩, ⟨13, true, (360787/1000000)⟩, ⟨123, true, (364569/1000000)⟩, ⟨148, false, (536743/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [63, 80, 85, 32, 88, 11, 27], ⟨146, true, (151633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [64, 81, 86, 33, 31, 35, 2], ⟨467, true, (217731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [65, 82, 87, 34, 31, 12, 49], ⟨469, true, (64051/200000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [66, 83, 88, 35, 17, 23, 73], ⟨679, true, (1748/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [44, 2, 85, 88, 17, 46], ⟨36, true, (37817/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [45, 3, 86, 89, 10, 31, 48], ⟨16, true, (69639/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [46, 4, 87, 90, 18, 47], ⟨236, true, (24773/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [47, 5, 88, 91, 13, 95, 44], ⟨126, true, (304231/1000000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (304231/1000000)⟩, ⟨236, true, (24773/200000)⟩, ⟨16, true, (69639/250000)⟩, ⟨36, true, (37817/250000)⟩, ⟨679, true, (1748/15625)⟩, ⟨469, true, (64051/200000)⟩, ⟨467, true, (217731/1000000)⟩, ⟨146, true, (151633/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [48, 6, 89, 92, 19, 32], ⟨136, true, (16857/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [49, 7, 90, 93, 19, 29], ⟨369, true, (116463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [50, 8, 91, 94, 64, 86], ⟨146, false, (7072/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [51, 9, 92, 95, 64, 50], ⟨468, false, (26219/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [52, 10, 93, 96, 71, 63, 50], ⟨569, false, (35517/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 87, 37, 32, 73, 71], ⟨378, false, (277001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [73, 86, 34, 33, 97, 91, 61], ⟨478, true, (58239/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 4,5, false⟩, [73, 32, 95, 6, 43, 94, 92], ⟨456, true, (25959/200000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (25959/200000)⟩, ⟨478, true, (58239/500000)⟩, ⟨378, false, (277001/500000)⟩, ⟨569, false, (35517/62500)⟩, ⟨468, false, (26219/100000)⟩, ⟨146, false, (7072/15625)⟩, ⟨369, true, (116463/1000000)⟩, ⟨136, true, (16857/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 90, 92, 94, 29, 107, 21], ⟨37, true, (412999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [21, 91, 93, 95, 29, 39, 23], ⟨237, true, (2837/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [22, 92, 94, 96, 80, 72], ⟨347, false, (529413/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [23, 93, 95, 97, 71, 26], ⟨478, false, (374177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [24, 94, 96, 98, 71, 70], ⟨579, false, (6247/31250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [8, 17, 93, 23, 57, 15, 110], ⟨17, true, (44021/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [9, 18, 94, 24, 57, 14, 108], ⟨127, true, (45267/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 93, 95, 41, 105, 32, 48], ⟨137, true, (243571/1000000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (243571/1000000)⟩, ⟨127, true, (45267/250000)⟩, ⟨17, true, (44021/250000)⟩, ⟨579, false, (6247/31250)⟩, ⟨478, false, (374177/1000000)⟩, ⟨347, false, (529413/1000000)⟩, ⟨237, true, (2837/8000)⟩, ⟨37, true, (412999/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨137, true, (243571/1000000)⟩, ⟨127, true, (45267/250000)⟩, ⟨17, true, (44021/250000)⟩, ⟨579, false, (6247/31250)⟩, ⟨478, false, (374177/1000000)⟩, ⟨347, false, (529413/1000000)⟩, ⟨237, true, (2837/8000)⟩, ⟨37, true, (412999/1000000)⟩, ⟨456, true, (25959/200000)⟩, ⟨478, true, (58239/500000)⟩, ⟨378, false, (277001/500000)⟩, ⟨468, false, (26219/100000)⟩, ⟨146, false, (7072/15625)⟩, ⟨369, true, (116463/1000000)⟩, ⟨136, true, (16857/125000)⟩, ⟨236, true, (24773/200000)⟩, ⟨36, true, (37817/250000)⟩, ⟨469, true, (64051/200000)⟩, ⟨467, true, (217731/1000000)⟩, ⟨146, true, (151633/500000)⟩, ⟨46, true, (109389/500000)⟩, ⟨135, false, (864253/1000000)⟩, ⟨13, true, (360787/1000000)⟩, ⟨123, true, (364569/1000000)⟩, ⟨148, false, (536743/1000000)⟩, ⟨378, true, (167437/500000)⟩, ⟨689, true, (184083/1000000)⟩, ⟨357, true, (20653/125000)⟩, ⟨379, true, (14017/100000)⟩, ⟨49, true, (23793/62500)⟩, ⟨246, true, (74491/500000)⟩, ⟨139, true, (160309/1000000)⟩, ⟨148, true, (3981/25000)⟩, ⟨345, true, (135747/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 27, 29, 30, 31, 32, 40, 43, 44, 45, 47, 49, 51, 52, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [16, 20, 69], ⟨34, true, (231523/500000)⟩⟩, ⟨.polynomial 39, [76, 3, 60], ⟨15, true, (90521/250000)⟩⟩, ⟨.polynomial 63, [17, 32, 71], ⟨234, true, (365847/1000000)⟩⟩, ⟨.polynomial 40, [75, 4, 62], ⟨125, true, (91767/250000)⟩⟩, ⟨.polynomial 41, [73, 18, 23], ⟨134, true, (265561/500000)⟩⟩, ⟨.polynomial 42, [74, 71, 23], ⟨347, true, (403731/1000000)⟩⟩, ⟨.polynomial 43, [75, 19, 23], ⟨349, true, (264859/500000)⟩⟩, ⟨.polynomial 45, [72, 20, 33], ⟨389, true, (196773/500000)⟩⟩]
def state48 : List Endpoint := [⟨389, true, (196773/500000)⟩, ⟨349, true, (264859/500000)⟩, ⟨347, true, (403731/1000000)⟩, ⟨134, true, (265561/500000)⟩, ⟨125, true, (91767/250000)⟩, ⟨234, true, (365847/1000000)⟩, ⟨15, true, (90521/250000)⟩, ⟨34, true, (231523/500000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 81, [7, 39, 30, 1, 48], ⟨39, true, (46003/125000)⟩⟩, ⟨.polynomial 46, [8, 75, 16, 78, 14], ⟨36, true, (153891/1000000)⟩⟩, ⟨.polynomial 65, [7, 76, 16, 79, 15], ⟨236, true, (63281/500000)⟩⟩, ⟨.polynomial 47, [6, 77, 80, 11, 16], ⟨136, true, (136087/1000000)⟩⟩, ⟨.polynomial 76, [81, 40, 5, 78, 17], ⟨369, true, (29419/250000)⟩⟩, ⟨.polynomial 67, [12, 47, 42, 81, 59], ⟨48, true, (154917/1000000)⟩⟩, ⟨.polynomial 84, [11, 78, 87, 47, 54], ⟨245, true, (22843/100000)⟩⟩, ⟨.polynomial 5, [12, 76, 88, 9, 55], ⟨247, true, (152763/500000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (152763/500000)⟩, ⟨245, true, (22843/100000)⟩, ⟨48, true, (154917/1000000)⟩, ⟨369, true, (29419/250000)⟩, ⟨136, true, (136087/1000000)⟩, ⟨236, true, (63281/500000)⟩, ⟨36, true, (153891/1000000)⟩, ⟨39, true, (46003/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 68, [13, 51, 89, 9, 56], ⟨249, true, (88087/200000)⟩⟩, ⟨.polynomial 69, [90, 77, 47, 49, 29], ⟨248, true, (36803/250000)⟩⟩, ⟨.polynomial 6, [13, 80, 86, 82, 42], ⟨345, true, (140367/1000000)⟩⟩, ⟨.polynomial 6, [14, 81, 87, 83, 66], ⟨148, true, (40047/250000)⟩⟩, ⟨.polynomial 50, [42, 84, 18, 15, 41], ⟨14, true, (169493/500000)⟩⟩, ⟨.polynomial 70, [43, 56, 95, 16, 74], ⟨139, true, (6457/40000)⟩⟩, ⟨.polynomial 51, [16, 81, 49, 83, 58], ⟨137, true, (122563/500000)⟩⟩, ⟨.polynomial 53, [83, 29, 93, 17, 5, 89, 33], ⟨246, true, (152017/1000000)⟩⟩]
def state50 : List Endpoint := [⟨246, true, (152017/1000000)⟩, ⟨137, true, (122563/500000)⟩, ⟨139, true, (6457/40000)⟩, ⟨14, true, (169493/500000)⟩, ⟨148, true, (40047/250000)⟩, ⟨345, true, (140367/1000000)⟩, ⟨248, true, (36803/250000)⟩, ⟨249, true, (88087/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 71, [91, 0, 20, 93, 47, 32, 36], ⟨235, true, (357871/1000000)⟩⟩, ⟨.polynomial 82, [24, 83, 18, 23, 16, 89, 46], ⟨49, true, (195281/500000)⟩⟩, ⟨.polynomial 16, [51, 84, 81, 93, 18, 85, 67], ⟨379, true, (141207/1000000)⟩⟩, ⟨.polynomial 77, [26, 86, 22, 102, 49, 90, 80], ⟨357, true, (167347/1000000)⟩⟩, ⟨.polynomial 18, [23, 98, 101, 93, 51, 88, 78], ⟨168, true, (95611/500000)⟩⟩, ⟨.polynomial 73, [90, 94, 6, 89, 23, 0, 69], ⟨678, true, (15069/100000)⟩⟩, ⟨.polynomial 74, [65, 95, 8, 90, 23, 1, 70], ⟨689, true, (187109/1000000)⟩⟩, ⟨.polynomial 85, [26, 86, 66, 56, 9, 40, 77], ⟨178, true, (8179/50000)⟩⟩]
def state51 : List Endpoint := [⟨178, true, (8179/50000)⟩, ⟨689, true, (187109/1000000)⟩, ⟨678, true, (15069/100000)⟩, ⟨168, true, (95611/500000)⟩, ⟨357, true, (167347/1000000)⟩, ⟨379, true, (141207/1000000)⟩, ⟨49, true, (195281/500000)⟩, ⟨235, true, (357871/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 56, [108, 88, 30, 5, 54, 89, 53], ⟨79, true, (154979/1000000)⟩⟩, ⟨.polynomial 83, [8, 89, 29, 6, 56, 90, 54], ⟨279, true, (137713/1000000)⟩⟩, ⟨.polynomial 22, [24, 54, 103], ⟨34, true, (465669/1000000)⟩⟩, ⟨.polynomial 57, [24, 11, 104], ⟨234, true, (371579/1000000)⟩⟩, ⟨.polynomial 58, [105, 24, 55], ⟨134, true, (532353/1000000)⟩⟩, ⟨.polynomial 24, [106, 24, 54], ⟨349, true, (530931/1000000)⟩⟩, ⟨.polynomial 59, [104, 103, 8], ⟨378, true, (33669/100000)⟩⟩, ⟨.polynomial 79, [51, 50, 10], ⟨148, false, (65447/125000)⟩⟩]
def state52 : List Endpoint := [⟨148, false, (65447/125000)⟩, ⟨378, true, (33669/100000)⟩, ⟨349, true, (530931/1000000)⟩, ⟨134, true, (532353/1000000)⟩, ⟨234, true, (371579/1000000)⟩, ⟨34, true, (465669/1000000)⟩, ⟨279, true, (137713/1000000)⟩, ⟨79, true, (154979/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨148, false, (65447/125000)⟩, ⟨378, true, (33669/100000)⟩, ⟨349, true, (530931/1000000)⟩, ⟨134, true, (532353/1000000)⟩, ⟨234, true, (371579/1000000)⟩, ⟨34, true, (465669/1000000)⟩, ⟨279, true, (137713/1000000)⟩, ⟨79, true, (154979/1000000)⟩, ⟨178, true, (8179/50000)⟩, ⟨689, true, (187109/1000000)⟩, ⟨168, true, (95611/500000)⟩, ⟨357, true, (167347/1000000)⟩, ⟨379, true, (141207/1000000)⟩, ⟨49, true, (195281/500000)⟩, ⟨235, true, (357871/1000000)⟩, ⟨246, true, (152017/1000000)⟩, ⟨137, true, (122563/500000)⟩, ⟨139, true, (6457/40000)⟩, ⟨14, true, (169493/500000)⟩, ⟨148, true, (40047/250000)⟩, ⟨345, true, (140367/1000000)⟩, ⟨249, true, (88087/200000)⟩, ⟨247, true, (152763/500000)⟩, ⟨245, true, (22843/100000)⟩, ⟨48, true, (154917/1000000)⟩, ⟨236, true, (63281/500000)⟩, ⟨36, true, (153891/1000000)⟩, ⟨347, true, (403731/1000000)⟩, ⟨125, true, (91767/250000)⟩, ⟨15, true, (90521/250000)⟩, ⟨127, true, (45267/250000)⟩, ⟨17, true, (44021/250000)⟩, ⟨579, false, (6247/31250)⟩, ⟨478, false, (374177/1000000)⟩, ⟨347, false, (529413/1000000)⟩, ⟨237, true, (2837/8000)⟩, ⟨37, true, (412999/1000000)⟩, ⟨46, true, (109389/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 34, 36, 38, 41, 42, 43, 44, 45, 46, 47, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 30, [4], ⟨123, true, (371579/1000000)⟩⟩, ⟨.polynomial 31, [30], ⟨13, true, (90521/250000)⟩⟩, ⟨.polynomial 32, [5], ⟨145, false, (467647/1000000)⟩⟩, ⟨.polynomial 80, [23], ⟨135, false, (859633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [62, 77, 41, 30, 83, 15, 71], ⟨567, true, (28171/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [61, 68, 36, 84, 3, 1], ⟨137, false, (141587/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [61, 67, 13, 85, 30, 72, 44], ⟨478, true, (58401/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [59, 76, 81, 32, 89, 12, 31], ⟨46, true, (13927/62500)⟩⟩]
def state53 : List Endpoint := [⟨46, true, (13927/62500)⟩, ⟨478, true, (58401/500000)⟩, ⟨137, false, (141587/250000)⟩, ⟨567, true, (28171/250000)⟩, ⟨135, false, (859633/1000000)⟩, ⟨145, false, (467647/1000000)⟩, ⟨13, true, (90521/250000)⟩, ⟨123, true, (371579/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 4,5, false⟩, [60, 77, 82, 33, 31, 28, 74], ⟨456, true, (2066/15625)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [61, 78, 83, 34, 86, 12, 28], ⟨146, true, (304669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [62, 79, 84, 35, 32, 37, 3], ⟨467, true, (218867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [63, 80, 85, 36, 32, 13, 49], ⟨469, true, (322603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [64, 81, 86, 37, 42, 28, 20], ⟨167, true, (18483/100000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [65, 82, 87, 38, 19, 25, 72], ⟨679, true, (56469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [48, 3, 84, 87, 19, 50], ⟨36, true, (9647/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 4, 85, 88, 13, 33, 46], ⟨16, true, (56319/200000)⟩⟩]
def state54 : List Endpoint := [⟨16, true, (56319/200000)⟩, ⟨36, true, (9647/62500)⟩, ⟨679, true, (56469/500000)⟩, ⟨167, true, (18483/100000)⟩, ⟨469, true, (322603/1000000)⟩, ⟨467, true, (218867/1000000)⟩, ⟨146, true, (304669/1000000)⟩, ⟨456, true, (2066/15625)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [50, 5, 86, 89, 20, 51], ⟨236, true, (127569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [51, 6, 87, 90, 16, 94, 47], ⟨126, true, (309063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [52, 7, 88, 91, 21, 34], ⟨136, true, (2134/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [53, 8, 89, 92, 21, 31], ⟨369, true, (118071/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [54, 9, 90, 93, 71, 60], ⟨456, false, (343007/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [55, 10, 91, 94, 65, 86], ⟨146, false, (451353/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,8, false⟩, [56, 11, 92, 95, 65, 55], ⟨468, false, (256697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [57, 12, 93, 96, 71, 65, 55], ⟨569, false, (567297/1000000)⟩⟩]
def state55 : List Endpoint := [⟨569, false, (567297/1000000)⟩, ⟨468, false, (256697/1000000)⟩, ⟨146, false, (451353/1000000)⟩, ⟨456, false, (343007/1000000)⟩, ⟨369, true, (118071/1000000)⟩, ⟨136, true, (2134/15625)⟩, ⟨126, true, (309063/1000000)⟩, ⟨236, true, (127569/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [58, 13, 94, 97, 41, 63, 84], ⟨169, true, (35021/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [21, 88, 41, 36, 74, 72], ⟨378, false, (552713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 89, 91, 93, 31, 106, 24], ⟨37, true, (416011/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [24, 90, 92, 94, 31, 41, 26], ⟨237, true, (363323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 91, 93, 95, 79, 72], ⟨347, false, (263883/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, false⟩, [26, 92, 94, 96, 8, 7], ⟨467, false, (340047/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [27, 93, 95, 97, 72, 71], ⟨579, false, (99741/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 17, 92, 26, 60, 15, 109], ⟨17, true, (88743/500000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (88743/500000)⟩, ⟨579, false, (99741/500000)⟩, ⟨467, false, (340047/1000000)⟩, ⟨347, false, (263883/500000)⟩, ⟨237, true, (363323/1000000)⟩, ⟨37, true, (416011/1000000)⟩, ⟨378, false, (552713/1000000)⟩, ⟨169, true, (35021/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 18, 93, 27, 60, 14, 107], ⟨127, true, (91491/500000)⟩⟩, ⟨.polynomial 38, [18, 25, 106], ⟨34, true, (58773/125000)⟩⟩, ⟨.polynomial 39, [113, 2, 97], ⟨15, true, (181743/500000)⟩⟩, ⟨.polynomial 63, [18, 50, 108], ⟨234, true, (186293/500000)⟩⟩, ⟨.polynomial 40, [112, 3, 99], ⟨125, true, (184491/500000)⟩⟩, ⟨.polynomial 41, [110, 18, 27], ⟨134, true, (106849/200000)⟩⟩, ⟨.polynomial 42, [111, 108, 27], ⟨347, true, (404867/1000000)⟩⟩, ⟨.polynomial 43, [112, 19, 27], ⟨349, true, (266837/500000)⟩⟩]
def state57 : List Endpoint := [⟨349, true, (266837/500000)⟩, ⟨347, true, (404867/1000000)⟩, ⟨134, true, (106849/200000)⟩, ⟨125, true, (184491/500000)⟩, ⟨234, true, (186293/500000)⟩, ⟨15, true, (181743/500000)⟩, ⟨34, true, (58773/125000)⟩, ⟨127, true, (91491/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨349, true, (266837/500000)⟩, ⟨347, true, (404867/1000000)⟩, ⟨134, true, (106849/200000)⟩, ⟨125, true, (184491/500000)⟩, ⟨234, true, (186293/500000)⟩, ⟨15, true, (181743/500000)⟩, ⟨34, true, (58773/125000)⟩, ⟨127, true, (91491/500000)⟩, ⟨17, true, (88743/500000)⟩, ⟨579, false, (99741/500000)⟩, ⟨467, false, (340047/1000000)⟩, ⟨347, false, (263883/500000)⟩, ⟨237, true, (363323/1000000)⟩, ⟨37, true, (416011/1000000)⟩, ⟨378, false, (552713/1000000)⟩, ⟨169, true, (35021/250000)⟩, ⟨468, false, (256697/1000000)⟩, ⟨146, false, (451353/1000000)⟩, ⟨369, true, (118071/1000000)⟩, ⟨136, true, (2134/15625)⟩, ⟨679, true, (56469/500000)⟩, ⟨167, true, (18483/100000)⟩, ⟨469, true, (322603/1000000)⟩, ⟨467, true, (218867/1000000)⟩, ⟨146, true, (304669/1000000)⟩, ⟨456, true, (2066/15625)⟩, ⟨46, true, (13927/62500)⟩, ⟨478, true, (58401/500000)⟩, ⟨137, false, (141587/250000)⟩, ⟨135, false, (859633/1000000)⟩, ⟨13, true, (90521/250000)⟩, ⟨123, true, (371579/1000000)⟩, ⟨148, false, (65447/125000)⟩, ⟨378, true, (33669/100000)⟩, ⟨178, true, (8179/50000)⟩, ⟨689, true, (187109/1000000)⟩, ⟨168, true, (95611/500000)⟩, ⟨357, true, (167347/1000000)⟩, ⟨49, true, (195281/500000)⟩, ⟨246, true, (152017/1000000)⟩, ⟨137, true, (122563/500000)⟩, ⟨139, true, (6457/40000)⟩, ⟨148, true, (40047/250000)⟩, ⟨345, true, (140367/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 48, 49, 50, 51, 53, 55, 56, 57, 59, 60, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 64, [19, 73, 36], ⟨138, true, (210399/500000)⟩⟩, ⟨.polynomial 45, [74, 19, 36], ⟨389, true, (19909/50000)⟩⟩, ⟨.polynomial 81, [8, 43, 32, 2, 51], ⟨39, true, (373279/1000000)⟩⟩, ⟨.polynomial 46, [9, 77, 16, 80, 14], ⟨36, true, (488/3125)⟩⟩, ⟨.polynomial 65, [8, 78, 16, 81, 15], ⟨236, true, (129677/1000000)⟩⟩, ⟨.polynomial 47, [7, 79, 82, 45, 16], ⟨136, true, (17167/125000)⟩⟩, ⟨.polynomial 67, [12, 50, 44, 82, 61], ⟨48, true, (39439/250000)⟩⟩, ⟨.polynomial 84, [11, 79, 88, 50, 56], ⟨245, true, (233993/1000000)⟩⟩]
def state58 : List Endpoint := [⟨245, true, (233993/1000000)⟩, ⟨48, true, (39439/250000)⟩, ⟨136, true, (17167/125000)⟩, ⟨236, true, (129677/1000000)⟩, ⟨36, true, (488/3125)⟩, ⟨39, true, (373279/1000000)⟩, ⟨389, true, (19909/50000)⟩, ⟨138, true, (210399/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 5, [12, 78, 89, 9, 57], ⟨247, true, (153561/500000)⟩⟩, ⟨.polynomial 68, [13, 54, 90, 9, 58], ⟨249, true, (111209/250000)⟩⟩, ⟨.polynomial 69, [91, 79, 49, 52, 27], ⟨248, true, (149011/1000000)⟩⟩, ⟨.polynomial 6, [13, 82, 87, 83, 43], ⟨345, true, (36113/250000)⟩⟩, ⟨.polynomial 6, [14, 83, 88, 84, 68], ⟨148, true, (80403/500000)⟩⟩, ⟨.polynomial 50, [43, 85, 18, 15, 42], ⟨14, true, (42927/125000)⟩⟩, ⟨.polynomial 70, [44, 59, 96, 16, 76], ⟨139, true, (40539/250000)⟩⟩, ⟨.polynomial 86, [14, 60, 0, 2, 64], ⟨189, true, (38223/250000)⟩⟩]
def state59 : List Endpoint := [⟨189, true, (38223/250000)⟩, ⟨139, true, (40539/250000)⟩, ⟨14, true, (42927/125000)⟩, ⟨148, true, (80403/500000)⟩, ⟨345, true, (36113/250000)⟩, ⟨248, true, (149011/1000000)⟩, ⟨249, true, (111209/250000)⟩, ⟨247, true, (153561/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 87, [93, 36, 90, 38, 26], ⟨369, true, (29779/250000)⟩⟩, ⟨.polynomial 51, [18, 85, 54, 87, 63], ⟨137, true, (24653/100000)⟩⟩, ⟨.polynomial 51, [19, 86, 55, 88, 46], ⟨457, true, (93963/1000000)⟩⟩, ⟨.polynomial 88, [40, 95, 53, 96, 55, 20, 68], ⟨678, true, (76159/500000)⟩⟩, ⟨.polynomial 53, [89, 32, 98, 21, 9, 94, 34], ⟨246, true, (154329/1000000)⟩⟩, ⟨.polynomial 71, [96, 0, 24, 98, 52, 46, 38], ⟨235, true, (365989/1000000)⟩⟩, ⟨.polynomial 82, [28, 89, 22, 27, 19, 94, 51], ⟨49, true, (15907/40000)⟩⟩, ⟨.polynomial 16, [56, 90, 87, 98, 21, 91, 73], ⟨379, true, (141931/1000000)⟩⟩]
def state60 : List Endpoint := [⟨379, true, (141931/1000000)⟩, ⟨49, true, (15907/40000)⟩, ⟨235, true, (365989/1000000)⟩, ⟨246, true, (154329/1000000)⟩, ⟨678, true, (76159/500000)⟩, ⟨457, true, (93963/1000000)⟩, ⟨137, true, (24653/100000)⟩, ⟨369, true, (29779/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [30, 92, 26, 107, 54, 5, 86], ⟨357, true, (84619/500000)⟩⟩, ⟨.polynomial 89, [29, 46, 106, 99, 56, 48, 74], ⟨267, true, (133909/500000)⟩⟩, ⟨.polynomial 18, [28, 104, 107, 99, 57, 95, 85], ⟨168, true, (3853/20000)⟩⟩, ⟨.polynomial 74, [72, 100, 12, 96, 27, 0, 76], ⟨689, true, (18931/100000)⟩⟩, ⟨.polynomial 90, [32, 43, 109, 11, 59, 50, 77], ⟨269, true, (78717/250000)⟩⟩, ⟨.polynomial 85, [31, 93, 74, 62, 14, 56, 84], ⟨178, true, (82269/500000)⟩⟩, ⟨.polynomial 56, [114, 95, 35, 6, 60, 96, 59], ⟨79, true, (156489/1000000)⟩⟩, ⟨.polynomial 83, [9, 96, 34, 7, 62, 97, 60], ⟨279, true, (28143/200000)⟩⟩]
def state61 : List Endpoint := [⟨279, true, (28143/200000)⟩, ⟨79, true, (156489/1000000)⟩, ⟨178, true, (82269/500000)⟩, ⟨269, true, (78717/250000)⟩, ⟨689, true, (18931/100000)⟩, ⟨168, true, (3853/20000)⟩, ⟨267, true, (133909/500000)⟩, ⟨357, true, (84619/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨279, true, (28143/200000)⟩, ⟨79, true, (156489/1000000)⟩, ⟨178, true, (82269/500000)⟩, ⟨269, true, (78717/250000)⟩, ⟨689, true, (18931/100000)⟩, ⟨168, true, (3853/20000)⟩, ⟨267, true, (133909/500000)⟩, ⟨357, true, (84619/500000)⟩, ⟨379, true, (141931/1000000)⟩, ⟨49, true, (15907/40000)⟩, ⟨235, true, (365989/1000000)⟩, ⟨246, true, (154329/1000000)⟩, ⟨678, true, (76159/500000)⟩, ⟨457, true, (93963/1000000)⟩, ⟨137, true, (24653/100000)⟩, ⟨369, true, (29779/250000)⟩, ⟨189, true, (38223/250000)⟩, ⟨139, true, (40539/250000)⟩, ⟨14, true, (42927/125000)⟩, ⟨148, true, (80403/500000)⟩, ⟨345, true, (36113/250000)⟩, ⟨249, true, (111209/250000)⟩, ⟨247, true, (153561/500000)⟩, ⟨245, true, (233993/1000000)⟩, ⟨48, true, (39439/250000)⟩, ⟨136, true, (17167/125000)⟩, ⟨236, true, (129677/1000000)⟩, ⟨36, true, (488/3125)⟩, ⟨389, true, (19909/50000)⟩, ⟨347, true, (404867/1000000)⟩, ⟨125, true, (184491/500000)⟩, ⟨234, true, (186293/500000)⟩, ⟨15, true, (181743/500000)⟩, ⟨127, true, (91491/500000)⟩, ⟨17, true, (88743/500000)⟩, ⟨579, false, (99741/500000)⟩, ⟨347, false, (263883/500000)⟩, ⟨237, true, (363323/1000000)⟩, ⟨37, true, (416011/1000000)⟩, ⟨468, false, (256697/1000000)⟩, ⟨146, false, (451353/1000000)⟩, ⟨469, true, (322603/1000000)⟩, ⟨146, true, (304669/1000000)⟩, ⟨46, true, (13927/62500)⟩, ⟨123, true, (371579/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 33, 35, 36, 37, 39, 40, 41, 43, 44, 45, 48, 49, 54, 56, 58, 63, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 91, [31, 16, 81, 28, 44, 45, 50], ⟨289, true, (218433/500000)⟩⟩, ⟨.polynomial 22, [28, 44, 78], ⟨34, true, (58999/125000)⟩⟩, ⟨.polynomial 57, [28, 13, 79], ⟨234, true, (188503/500000)⟩⟩, ⟨.polynomial 58, [80, 28, 45], ⟨134, true, (107001/200000)⟩⟩, ⟨.polynomial 24, [81, 19, 45], ⟨349, true, (534719/1000000)⟩⟩, ⟨.polynomial 59, [79, 78, 17], ⟨378, true, (169159/500000)⟩⟩, ⟨.polynomial 92, [19, 77, 75], ⟨145, true, (279963/1000000)⟩⟩, ⟨.polynomial 79, [47, 46, 12], ⟨148, false, (2577/5000)⟩⟩]
def state62 : List Endpoint := [⟨148, false, (2577/5000)⟩, ⟨145, true, (279963/1000000)⟩, ⟨378, true, (169159/500000)⟩, ⟨349, true, (534719/1000000)⟩, ⟨134, true, (107001/200000)⟩, ⟨234, true, (188503/500000)⟩, ⟨34, true, (58999/125000)⟩, ⟨289, true, (218433/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 30, [5], ⟨123, true, (188503/500000)⟩⟩, ⟨.polynomial 31, [41], ⟨13, true, (181743/500000)⟩⟩, ⟨.polynomial 32, [3], ⟨134, false, (720037/1000000)⟩⟩, ⟨.polynomial 32, [7], ⟨145, false, (92999/200000)⟩⟩, ⟨.polynomial 80, [32], ⟨135, false, (213887/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [77, 90, 56, 40, 96, 20, 26], ⟨567, true, (5687/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [76, 83, 48, 97, 4, 1], ⟨137, false, (35201/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [76, 82, 16, 98, 39, 87, 60], ⟨478, true, (58601/500000)⟩⟩]
def state63 : List Endpoint := [⟨478, true, (58601/500000)⟩, ⟨137, false, (35201/62500)⟩, ⟨567, true, (5687/50000)⟩, ⟨135, false, (213887/250000)⟩, ⟨145, false, (92999/200000)⟩, ⟨134, false, (720037/1000000)⟩, ⟨13, true, (181743/500000)⟩, ⟨123, true, (188503/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [74, 89, 94, 42, 102, 14, 40], ⟨46, true, (225809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,5, false⟩, [75, 90, 95, 43, 40, 37, 89], ⟨456, true, (67147/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [76, 91, 96, 44, 99, 14, 37], ⟨146, true, (305591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [77, 92, 97, 45, 41, 48, 3], ⟨467, true, (219681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [78, 93, 98, 46, 41, 15, 65], ⟨469, true, (8109/25000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [79, 94, 99, 47, 54, 35, 23], ⟨167, true, (186089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [80, 95, 100, 48, 22, 30, 87], ⟨679, true, (56869/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [12, 4, 48, 100, 10, 11], ⟨156, false, (335277/500000)⟩⟩]
def state64 : List Endpoint := [⟨156, false, (335277/500000)⟩, ⟨679, true, (56869/500000)⟩, ⟨167, true, (186089/1000000)⟩, ⟨469, true, (8109/25000)⟩, ⟨467, true, (219681/1000000)⟩, ⟨146, true, (305591/1000000)⟩, ⟨456, true, (67147/500000)⟩, ⟨46, true, (225809/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [60, 4, 98, 101, 22, 62], ⟨36, true, (78239/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [61, 5, 99, 102, 15, 43, 59], ⟨16, true, (284147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [62, 6, 100, 103, 23, 63], ⟨236, true, (16307/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [63, 7, 101, 104, 18, 108, 60], ⟨126, true, (78199/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [64, 8, 102, 105, 24, 42], ⟨136, true, (137717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [65, 9, 103, 106, 24, 37], ⟨369, true, (23847/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [66, 10, 104, 107, 87, 77], ⟨456, false, (342609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [67, 11, 105, 108, 20, 102], ⟨146, false, (14059/31250)⟩⟩]
def state65 : List Endpoint := [⟨146, false, (14059/31250)⟩, ⟨456, false, (342609/1000000)⟩, ⟨369, true, (23847/200000)⟩, ⟨136, true, (137717/1000000)⟩, ⟨126, true, (78199/250000)⟩, ⟨236, true, (16307/125000)⟩, ⟨16, true, (284147/1000000)⟩, ⟨36, true, (78239/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [68, 12, 106, 109, 86, 81, 67], ⟨569, false, (566643/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [69, 13, 107, 110, 50, 79, 99], ⟨169, true, (879/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [21, 103, 48, 41, 89, 87], ⟨378, false, (551697/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 104, 106, 48, 33, 119, 25], ⟨37, true, (52303/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [24, 105, 107, 49, 33, 46, 27], ⟨237, true, (185209/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [25, 106, 108, 50, 94, 26], ⟨347, false, (263043/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, false⟩, [26, 107, 109, 51, 7, 6], ⟨467, false, (169227/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [27, 108, 110, 52, 88, 87], ⟨579, false, (249/1250)⟩⟩]
def state66 : List Endpoint := [⟨579, false, (249/1250)⟩, ⟨467, false, (169227/500000)⟩, ⟨347, false, (263043/500000)⟩, ⟨237, true, (185209/500000)⟩, ⟨37, true, (52303/125000)⟩, ⟨378, false, (551697/1000000)⟩, ⟨169, true, (879/6250)⟩, ⟨569, false, (566643/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨579, false, (249/1250)⟩, ⟨467, false, (169227/500000)⟩, ⟨347, false, (263043/500000)⟩, ⟨237, true, (185209/500000)⟩, ⟨37, true, (52303/125000)⟩, ⟨378, false, (551697/1000000)⟩, ⟨169, true, (879/6250)⟩, ⟨569, false, (566643/1000000)⟩, ⟨146, false, (14059/31250)⟩, ⟨369, true, (23847/200000)⟩, ⟨136, true, (137717/1000000)⟩, ⟨126, true, (78199/250000)⟩, ⟨236, true, (16307/125000)⟩, ⟨16, true, (284147/1000000)⟩, ⟨36, true, (78239/500000)⟩, ⟨156, false, (335277/500000)⟩, ⟨679, true, (56869/500000)⟩, ⟨167, true, (186089/1000000)⟩, ⟨469, true, (8109/25000)⟩, ⟨467, true, (219681/1000000)⟩, ⟨146, true, (305591/1000000)⟩, ⟨456, true, (67147/500000)⟩, ⟨46, true, (225809/1000000)⟩, ⟨478, true, (58601/500000)⟩, ⟨137, false, (35201/62500)⟩, ⟨567, true, (5687/50000)⟩, ⟨135, false, (213887/250000)⟩, ⟨134, false, (720037/1000000)⟩, ⟨13, true, (181743/500000)⟩, ⟨123, true, (188503/500000)⟩, ⟨148, false, (2577/5000)⟩, ⟨145, true, (279963/1000000)⟩, ⟨378, true, (169159/500000)⟩, ⟨289, true, (218433/500000)⟩, ⟨178, true, (82269/500000)⟩, ⟨269, true, (78717/250000)⟩, ⟨689, true, (18931/100000)⟩, ⟨168, true, (3853/20000)⟩, ⟨267, true, (133909/500000)⟩, ⟨357, true, (84619/500000)⟩, ⟨49, true, (15907/40000)⟩, ⟨246, true, (154329/1000000)⟩, ⟨137, true, (24653/100000)⟩, ⟨139, true, (40539/250000)⟩, ⟨345, true, (36113/250000)⟩, ⟨125, true, (184491/500000)⟩, ⟨15, true, (181743/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 39, 42, 43, 44, 45, 46, 47, 49, 51, 54, 57, 60, 70, 72, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 16, 68, 25, 46, 13, 83], ⟨17, true, (22333/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 17, 69, 26, 46, 12, 81], ⟨127, true, (184469/1000000)⟩⟩, ⟨.polynomial 38, [16, 24, 80], ⟨34, true, (475287/1000000)⟩⟩, ⟨.polynomial 39, [87, 2, 73], ⟨15, true, (45583/125000)⟩⟩, ⟨.polynomial 63, [16, 45, 82], ⟨234, true, (75557/200000)⟩⟩, ⟨.polynomial 93, [17, 84, 79], ⟨238, true, (39557/125000)⟩⟩, ⟨.polynomial 40, [87, 4, 76], ⟨125, true, (370469/1000000)⟩⟩, ⟨.polynomial 41, [85, 17, 27], ⟨134, true, (134077/250000)⟩⟩]
def state67 : List Endpoint := [⟨134, true, (134077/250000)⟩, ⟨125, true, (370469/1000000)⟩, ⟨238, true, (39557/125000)⟩, ⟨234, true, (75557/200000)⟩, ⟨15, true, (45583/125000)⟩, ⟨34, true, (475287/1000000)⟩, ⟨127, true, (184469/1000000)⟩, ⟨17, true, (22333/125000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 42, [86, 83, 27], ⟨347, true, (405681/1000000)⟩⟩, ⟨.polynomial 43, [87, 18, 27], ⟨349, true, (107319/200000)⟩⟩, ⟨.polynomial 64, [20, 84, 47], ⟨138, true, (423367/1000000)⟩⟩, ⟨.polynomial 45, [85, 20, 47], ⟨389, true, (80309/200000)⟩⟩, ⟨.polynomial 81, [9, 55, 40, 2, 39], ⟨39, true, (188959/500000)⟩⟩, ⟨.polynomial 46, [10, 88, 17, 91, 15], ⟨36, true, (157987/1000000)⟩⟩, ⟨.polynomial 65, [9, 89, 17, 92, 16], ⟨236, true, (26453/200000)⟩⟩, ⟨.polynomial 47, [7, 90, 93, 57, 17], ⟨136, true, (138387/1000000)⟩⟩]
def state68 : List Endpoint := [⟨136, true, (138387/1000000)⟩, ⟨236, true, (26453/200000)⟩, ⟨36, true, (157987/1000000)⟩, ⟨39, true, (188959/500000)⟩, ⟨389, true, (80309/200000)⟩, ⟨138, true, (423367/1000000)⟩, ⟨349, true, (107319/200000)⟩, ⟨347, true, (405681/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [13, 63, 56, 93, 73], ⟨48, true, (9987/62500)⟩⟩, ⟨.polynomial 84, [12, 48, 99, 61, 44], ⟨245, true, (59861/250000)⟩⟩, ⟨.polynomial 5, [13, 90, 100, 9, 45], ⟨247, true, (154363/500000)⟩⟩, ⟨.polynomial 68, [14, 67, 101, 9, 46], ⟨249, true, (448747/1000000)⟩⟩, ⟨.polynomial 6, [12, 93, 97, 51, 50], ⟨345, true, (147289/1000000)⟩⟩, ⟨.polynomial 6, [13, 94, 98, 52, 79], ⟨148, true, (40351/250000)⟩⟩, ⟨.polynomial 50, [50, 53, 18, 14, 48], ⟨14, true, (347537/1000000)⟩⟩, ⟨.polynomial 70, [51, 71, 106, 15, 87], ⟨139, true, (162783/1000000)⟩⟩]
def state69 : List Endpoint := [⟨139, true, (162783/1000000)⟩, ⟨14, true, (347537/1000000)⟩, ⟨148, true, (40351/250000)⟩, ⟨345, true, (147289/1000000)⟩, ⟨249, true, (448747/1000000)⟩, ⟨247, true, (154363/500000)⟩, ⟨245, true, (59861/250000)⟩, ⟨48, true, (9987/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 86, [13, 72, 0, 2, 51], ⟨189, true, (30817/200000)⟩⟩, ⟨.polynomial 87, [103, 41, 100, 43, 26], ⟨369, true, (6019/50000)⟩⟩, ⟨.polynomial 51, [17, 96, 65, 98, 75], ⟨137, true, (15481/62500)⟩⟩, ⟨.polynomial 51, [18, 97, 66, 99, 51], ⟨457, true, (23733/250000)⟩⟩, ⟨.polynomial 94, [22, 75, 61, 105, 81], ⟨248, true, (9413/62500)⟩⟩, ⟨.polynomial 88, [46, 106, 63, 107, 66, 20, 56], ⟨678, true, (153829/1000000)⟩⟩, ⟨.polynomial 53, [101, 33, 109, 21, 1, 105, 35], ⟨246, true, (31243/200000)⟩⟩, ⟨.polynomial 71, [107, 0, 24, 109, 60, 52, 39], ⟨235, true, (373039/1000000)⟩⟩]
def state70 : List Endpoint := [⟨235, true, (373039/1000000)⟩, ⟨246, true, (31243/200000)⟩, ⟨678, true, (153829/1000000)⟩, ⟨248, true, (9413/62500)⟩, ⟨457, true, (23733/250000)⟩, ⟨137, true, (15481/62500)⟩, ⟨369, true, (6019/50000)⟩, ⟨189, true, (30817/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 82, [29, 101, 22, 28, 19, 63, 58], ⟨49, true, (404047/1000000)⟩⟩, ⟨.polynomial 95, [71, 102, 49, 26, 68, 103, 48], ⟨279, true, (143651/1000000)⟩⟩, ⟨.polynomial 16, [66, 103, 100, 110, 22, 104, 86], ⟨379, true, (35623/250000)⟩⟩, ⟨.polynomial 77, [32, 105, 27, 119, 63, 7, 99], ⟨357, true, (85383/500000)⟩⟩, ⟨.polynomial 89, [31, 53, 118, 111, 65, 55, 63], ⟨267, true, (272247/1000000)⟩⟩, ⟨.polynomial 18, [29, 116, 119, 111, 66, 108, 98], ⟨168, true, (38741/200000)⟩⟩, ⟨.polynomial 20, [17, 0, 69, 112, 114, 109, 65], ⟨568, true, (36049/250000)⟩⟩, ⟨.polynomial 74, [87, 113, 15, 110, 29, 1, 66], ⟨689, true, (47803/250000)⟩⟩]
def state71 : List Endpoint := [⟨689, true, (47803/250000)⟩, ⟨568, true, (36049/250000)⟩, ⟨168, true, (38741/200000)⟩, ⟨267, true, (272247/1000000)⟩, ⟨357, true, (85383/500000)⟩, ⟨379, true, (35623/250000)⟩, ⟨279, true, (143651/1000000)⟩, ⟨49, true, (404047/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨689, true, (47803/250000)⟩, ⟨568, true, (36049/250000)⟩, ⟨168, true, (38741/200000)⟩, ⟨267, true, (272247/1000000)⟩, ⟨357, true, (85383/500000)⟩, ⟨379, true, (35623/250000)⟩, ⟨279, true, (143651/1000000)⟩, ⟨49, true, (404047/1000000)⟩, ⟨235, true, (373039/1000000)⟩, ⟨246, true, (31243/200000)⟩, ⟨678, true, (153829/1000000)⟩, ⟨457, true, (23733/250000)⟩, ⟨137, true, (15481/62500)⟩, ⟨369, true, (6019/50000)⟩, ⟨189, true, (30817/200000)⟩, ⟨139, true, (162783/1000000)⟩, ⟨14, true, (347537/1000000)⟩, ⟨148, true, (40351/250000)⟩, ⟨345, true, (147289/1000000)⟩, ⟨249, true, (448747/1000000)⟩, ⟨247, true, (154363/500000)⟩, ⟨245, true, (59861/250000)⟩, ⟨48, true, (9987/62500)⟩, ⟨136, true, (138387/1000000)⟩, ⟨236, true, (26453/200000)⟩, ⟨36, true, (157987/1000000)⟩, ⟨389, true, (80309/200000)⟩, ⟨347, true, (405681/1000000)⟩, ⟨134, true, (134077/250000)⟩, ⟨125, true, (370469/1000000)⟩, ⟨234, true, (75557/200000)⟩, ⟨15, true, (45583/125000)⟩, ⟨127, true, (184469/1000000)⟩, ⟨17, true, (22333/125000)⟩, ⟨579, false, (249/1250)⟩, ⟨347, false, (263043/500000)⟩, ⟨237, true, (185209/500000)⟩, ⟨37, true, (52303/125000)⟩, ⟨169, true, (879/6250)⟩, ⟨469, true, (8109/25000)⟩, ⟨146, true, (305591/1000000)⟩, ⟨46, true, (225809/1000000)⟩, ⟨478, true, (58601/500000)⟩, ⟨135, false, (213887/250000)⟩, ⟨134, false, (720037/1000000)⟩, ⟨13, true, (181743/500000)⟩, ⟨123, true, (188503/500000)⟩, ⟨378, true, (169159/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 35, 36, 38, 39, 40, 42, 43, 44, 46, 58, 60, 62, 63, 66, 67, 68, 69, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 90, [30, 38, 82, 13, 46, 39, 44], ⟨269, true, (320753/1000000)⟩⟩, ⟨.polynomial 85, [29, 67, 50, 48, 16, 43, 59], ⟨178, true, (165331/1000000)⟩⟩, ⟨.polynomial 56, [87, 69, 33, 7, 47, 70, 45], ⟨79, true, (157823/1000000)⟩⟩, ⟨.polynomial 91, [33, 17, 85, 29, 49, 51, 47], ⟨289, true, (110711/250000)⟩⟩, ⟨.polynomial 22, [29, 45, 82], ⟨34, true, (119199/250000)⟩⟩, ⟨.polynomial 57, [29, 14, 83], ⟨234, true, (9537/25000)⟩⟩, ⟨.polynomial 58, [84, 29, 46], ⟨134, true, (268489/500000)⟩⟩, ⟨.polynomial 24, [85, 20, 46], ⟨349, true, (26887/50000)⟩⟩]
def state72 : List Endpoint := [⟨349, true, (26887/50000)⟩, ⟨134, true, (268489/500000)⟩, ⟨234, true, (9537/25000)⟩, ⟨34, true, (119199/250000)⟩, ⟨289, true, (110711/250000)⟩, ⟨79, true, (157823/1000000)⟩, ⟨178, true, (165331/1000000)⟩, ⟨269, true, (320753/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 59, [83, 82, 18], ⟨378, true, (339829/1000000)⟩⟩, ⟨.polynomial 27, [83, 22, 9], ⟨389, true, (25287/62500)⟩⟩, ⟨.polynomial 92, [21, 82, 80], ⟨145, true, (70233/250000)⟩⟩, ⟨.polynomial 30, [5], ⟨123, true, (9537/25000)⟩⟩, ⟨.polynomial 31, [43], ⟨13, true, (45583/125000)⟩⟩, ⟨.polynomial 32, [2], ⟨134, false, (179767/250000)⟩⟩, ⟨.polynomial 32, [7], ⟨145, false, (231511/500000)⟩⟩, ⟨.polynomial 80, [33], ⟨135, false, (852711/1000000)⟩⟩]
def state73 : List Endpoint := [⟨135, false, (852711/1000000)⟩, ⟨145, false, (231511/500000)⟩, ⟨134, false, (179767/250000)⟩, ⟨13, true, (45583/125000)⟩, ⟨123, true, (9537/25000)⟩, ⟨145, true, (70233/250000)⟩, ⟨389, true, (25287/62500)⟩, ⟨378, true, (339829/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 94, 57, 41, 100, 20, 27], ⟨567, true, (5731/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [80, 87, 50, 101, 4, 1], ⟨137, false, (561013/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [80, 86, 15, 102, 40, 91, 66], ⟨478, true, (117489/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [79, 93, 98, 43, 106, 14, 41], ⟨46, true, (114001/500000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,5, false⟩, [80, 94, 99, 44, 41, 38, 93], ⟨456, true, (136073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,1, false⟩, [81, 95, 100, 45, 103, 14, 38], ⟨146, true, (76589/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [82, 96, 101, 46, 42, 49, 3], ⟨467, true, (55091/250000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,9, false⟩, [83, 97, 102, 47, 42, 15, 71], ⟨469, true, (325847/1000000)⟩⟩]
def state74 : List Endpoint := [⟨469, true, (325847/1000000)⟩, ⟨467, true, (55091/250000)⟩, ⟨146, true, (76589/250000)⟩, ⟨456, true, (136073/1000000)⟩, ⟨46, true, (114001/500000)⟩, ⟨478, true, (117489/1000000)⟩, ⟨137, false, (561013/1000000)⟩, ⟨567, true, (5731/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 1,7, true⟩, [84, 98, 103, 48, 56, 36, 22], ⟨167, true, (187111/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [85, 99, 104, 49, 31, 30, 91], ⟨679, true, (14311/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [12, 4, 49, 104, 10, 11], ⟨156, false, (66743/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [62, 4, 102, 105, 22, 64], ⟨36, true, (79127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [63, 5, 103, 106, 15, 44, 61], ⟨16, true, (286427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [64, 6, 104, 107, 23, 65], ⟨236, true, (66459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [65, 7, 105, 108, 18, 112, 62], ⟨126, true, (315937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [66, 8, 106, 109, 24, 43], ⟨136, true, (17339/125000)⟩⟩]
def state75 : List Endpoint := [⟨136, true, (17339/125000)⟩, ⟨126, true, (315937/1000000)⟩, ⟨236, true, (66459/500000)⟩, ⟨16, true, (286427/1000000)⟩, ⟨36, true, (79127/500000)⟩, ⟨156, false, (66743/100000)⟩, ⟨679, true, (14311/125000)⟩, ⟨167, true, (187111/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨136, true, (17339/125000)⟩, ⟨126, true, (315937/1000000)⟩, ⟨236, true, (66459/500000)⟩, ⟨16, true, (286427/1000000)⟩, ⟨36, true, (79127/500000)⟩, ⟨156, false, (66743/100000)⟩, ⟨679, true, (14311/125000)⟩, ⟨167, true, (187111/1000000)⟩, ⟨469, true, (325847/1000000)⟩, ⟨467, true, (55091/250000)⟩, ⟨146, true, (76589/250000)⟩, ⟨456, true, (136073/1000000)⟩, ⟨46, true, (114001/500000)⟩, ⟨478, true, (117489/1000000)⟩, ⟨137, false, (561013/1000000)⟩, ⟨567, true, (5731/50000)⟩, ⟨135, false, (852711/1000000)⟩, ⟨145, false, (231511/500000)⟩, ⟨134, false, (179767/250000)⟩, ⟨13, true, (45583/125000)⟩, ⟨123, true, (9537/25000)⟩, ⟨145, true, (70233/250000)⟩, ⟨389, true, (25287/62500)⟩, ⟨378, true, (339829/1000000)⟩, ⟨234, true, (9537/25000)⟩, ⟨34, true, (119199/250000)⟩, ⟨289, true, (110711/250000)⟩, ⟨178, true, (165331/1000000)⟩, ⟨269, true, (320753/1000000)⟩, ⟨568, true, (36049/250000)⟩, ⟨168, true, (38741/200000)⟩, ⟨267, true, (272247/1000000)⟩, ⟨357, true, (85383/500000)⟩, ⟨49, true, (404047/1000000)⟩, ⟨235, true, (373039/1000000)⟩, ⟨246, true, (31243/200000)⟩, ⟨457, true, (23733/250000)⟩, ⟨137, true, (15481/62500)⟩, ⟨125, true, (370469/1000000)⟩, ⟨15, true, (45583/125000)⟩, ⟨579, false, (249/1250)⟩, ⟨347, false, (263043/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨457, false, (215859/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 30, 31, 33, 34, 35, 36, 39, 40, 41, 43, 44, 61, 63, 66, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [41, 9, 68, 71, 53, 44], ⟨456, false, (171101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [42, 10, 69, 72, 19, 66], ⟨146, false, (448399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [43, 11, 70, 73, 52, 48, 42], ⟨569, false, (282999/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [19, 66, 40, 35, 54, 52], ⟨378, false, (68867/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [21, 67, 69, 40, 29, 82, 23], ⟨37, true, (52541/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 68, 70, 41, 29, 39, 25], ⟨237, true, (75293/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [23, 69, 71, 42, 59, 24], ⟨347, false, (13117/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, false⟩, [24, 70, 72, 43, 6, 5], ⟨467, false, (168503/500000)⟩⟩]
def state76 : List Endpoint := [⟨467, false, (168503/500000)⟩, ⟨347, false, (13117/25000)⟩, ⟨237, true, (75293/200000)⟩, ⟨37, true, (52541/125000)⟩, ⟨378, false, (68867/125000)⟩, ⟨569, false, (282999/500000)⟩, ⟨146, false, (448399/1000000)⟩, ⟨456, false, (171101/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 5,9, true⟩, [25, 71, 73, 44, 54, 53], ⟨579, false, (49747/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [6, 15, 70, 24, 48, 12, 85], ⟨17, true, (179733/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [7, 16, 71, 25, 48, 11, 83], ⟨127, true, (46439/250000)⟩⟩, ⟨.polynomial 38, [15, 23, 82], ⟨34, true, (59907/125000)⟩⟩, ⟨.polynomial 39, [89, 2, 75], ⟨15, true, (365733/1000000)⟩⟩, ⟨.polynomial 63, [15, 48, 84], ⟨234, true, (382133/1000000)⟩⟩, ⟨.polynomial 93, [16, 86, 81], ⟨238, true, (159459/500000)⟩⟩, ⟨.polynomial 40, [89, 4, 78], ⟨125, true, (92939/250000)⟩⟩]
def state77 : List Endpoint := [⟨125, true, (92939/250000)⟩, ⟨238, true, (159459/500000)⟩, ⟨234, true, (382133/1000000)⟩, ⟨15, true, (365733/1000000)⟩, ⟨34, true, (59907/125000)⟩, ⟨127, true, (46439/250000)⟩, ⟨17, true, (179733/1000000)⟩, ⟨579, false, (49747/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 41, [87, 16, 26], ⟨134, true, (134517/250000)⟩⟩, ⟨.polynomial 42, [88, 85, 26], ⟨347, true, (101591/250000)⟩⟩, ⟨.polynomial 64, [18, 85, 48], ⟨138, true, (425417/1000000)⟩⟩, ⟨.polynomial 46, [7, 87, 14, 90, 12], ⟨36, true, (39863/250000)⟩⟩, ⟨.polynomial 65, [6, 88, 14, 91, 13], ⟨236, true, (67231/500000)⟩⟩, ⟨.polynomial 47, [4, 89, 92, 58, 14], ⟨136, true, (139277/1000000)⟩⟩, ⟨.polynomial 67, [10, 64, 55, 92, 74], ⟨48, true, (16147/100000)⟩⟩, ⟨.polynomial 5, [9, 88, 98, 5, 41], ⟨247, true, (310143/1000000)⟩⟩]
def state78 : List Endpoint := [⟨247, true, (310143/1000000)⟩, ⟨48, true, (16147/100000)⟩, ⟨136, true, (139277/1000000)⟩, ⟨236, true, (67231/500000)⟩, ⟨36, true, (39863/250000)⟩, ⟨138, true, (425417/1000000)⟩, ⟨347, true, (101591/250000)⟩, ⟨134, true, (134517/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 6, [7, 90, 94, 45, 77], ⟨148, true, (20243/125000)⟩⟩, ⟨.polynomial 50, [44, 46, 12, 8, 41], ⟨14, true, (350921/1000000)⟩⟩, ⟨.polynomial 70, [45, 69, 102, 9, 83], ⟨139, true, (163313/1000000)⟩⟩, ⟨.polynomial 87, [98, 33, 95, 35, 19], ⟨369, true, (60757/500000)⟩⟩, ⟨.polynomial 51, [10, 91, 60, 93, 42], ⟨457, true, (95671/1000000)⟩⟩, ⟨.polynomial 94, [14, 71, 55, 99, 77], ⟨248, true, (152127/1000000)⟩⟩, ⟨.polynomial 88, [37, 100, 57, 101, 60, 12, 48], ⟨678, true, (3101/20000)⟩⟩, ⟨.polynomial 53, [95, 25, 103, 13, 1, 99, 27], ⟨246, true, (157823/1000000)⟩⟩]
def state79 : List Endpoint := [⟨246, true, (157823/1000000)⟩, ⟨678, true, (3101/20000)⟩, ⟨248, true, (152127/1000000)⟩, ⟨457, true, (95671/1000000)⟩, ⟨369, true, (60757/500000)⟩, ⟨139, true, (163313/1000000)⟩, ⟨14, true, (350921/1000000)⟩, ⟨148, true, (20243/125000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨246, true, (157823/1000000)⟩, ⟨678, true, (3101/20000)⟩, ⟨248, true, (152127/1000000)⟩, ⟨457, true, (95671/1000000)⟩, ⟨369, true, (60757/500000)⟩, ⟨139, true, (163313/1000000)⟩, ⟨14, true, (350921/1000000)⟩, ⟨148, true, (20243/125000)⟩, ⟨247, true, (310143/1000000)⟩, ⟨48, true, (16147/100000)⟩, ⟨136, true, (139277/1000000)⟩, ⟨236, true, (67231/500000)⟩, ⟨36, true, (39863/250000)⟩, ⟨138, true, (425417/1000000)⟩, ⟨347, true, (101591/250000)⟩, ⟨134, true, (134517/250000)⟩, ⟨125, true, (92939/250000)⟩, ⟨234, true, (382133/1000000)⟩, ⟨15, true, (365733/1000000)⟩, ⟨34, true, (59907/125000)⟩, ⟨17, true, (179733/1000000)⟩, ⟨579, false, (49747/250000)⟩, ⟨347, false, (13117/25000)⟩, ⟨237, true, (75293/200000)⟩, ⟨146, false, (448399/1000000)⟩, ⟨156, false, (66743/100000)⟩, ⟨679, true, (14311/125000)⟩, ⟨167, true, (187111/1000000)⟩, ⟨469, true, (325847/1000000)⟩, ⟨467, true, (55091/250000)⟩, ⟨146, true, (76589/250000)⟩, ⟨456, true, (136073/1000000)⟩, ⟨46, true, (114001/500000)⟩, ⟨478, true, (117489/1000000)⟩, ⟨135, false, (852711/1000000)⟩, ⟨134, false, (179767/250000)⟩, ⟨13, true, (45583/125000)⟩, ⟨123, true, (9537/25000)⟩, ⟨389, true, (25287/62500)⟩, ⟨378, true, (339829/1000000)⟩, ⟨269, true, (320753/1000000)⟩, ⟨568, true, (36049/250000)⟩, ⟨267, true, (272247/1000000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 25, 26, 30, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 50, 51, 52, 54, 55, 60, 61, 63, 74, 75, 78, 79, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 71, [64, 0, 16, 66, 37, 31, 24], ⟨235, true, (379297/1000000)⟩⟩, ⟨.polynomial 95, [43, 58, 27, 17, 41, 59, 26], ⟨279, true, (73199/500000)⟩⟩, ⟨.polynomial 16, [41, 59, 56, 66, 40, 60, 48], ⟨379, true, (143003/1000000)⟩⟩, ⟨.polynomial 77, [22, 61, 18, 74, 39, 6, 55], ⟨357, true, (8599/50000)⟩⟩, ⟨.polynomial 78, [11, 0, 17, 7, 69, 62, 39], ⟨578, true, (107361/1000000)⟩⟩, ⟨.polynomial 89, [22, 32, 74, 68, 42, 34, 40], ⟨267, true, (276011/1000000)⟩⟩, ⟨.polynomial 17, [81, 47, 78, 73, 79, 68, 56], ⟨68, true, (104677/1000000)⟩⟩, ⟨.polynomial 85, [22, 61, 51, 46, 12, 40, 55], ⟨178, true, (166027/1000000)⟩⟩]
def state80 : List Endpoint := [⟨178, true, (166027/1000000)⟩, ⟨68, true, (104677/1000000)⟩, ⟨267, true, (276011/1000000)⟩, ⟨578, true, (107361/1000000)⟩, ⟨357, true, (8599/50000)⟩, ⟨379, true, (143003/1000000)⟩, ⟨279, true, (73199/500000)⟩, ⟨235, true, (379297/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 56, [80, 63, 26, 5, 44, 64, 42], ⟨79, true, (79437/500000)⟩⟩, ⟨.polynomial 22, [21, 41, 75], ⟨34, true, (240227/500000)⟩⟩, ⟨.polynomial 96, [22, 3, 72], ⟨38, true, (357129/1000000)⟩⟩, ⟨.polynomial 57, [22, 11, 77], ⟨234, true, (77057/200000)⟩⟩, ⟨.polynomial 97, [23, 79, 74], ⟨238, true, (160231/500000)⟩⟩, ⟨.polynomial 97, [24, 62, 80], ⟨368, false, (41189/200000)⟩⟩, ⟨.polynomial 98, [82, 12, 70], ⟨259, true, (166199/500000)⟩⟩, ⟨.polynomial 58, [81, 25, 45], ⟨134, true, (538633/1000000)⟩⟩]
def state81 : List Endpoint := [⟨134, true, (538633/1000000)⟩, ⟨259, true, (166199/500000)⟩, ⟨368, false, (41189/200000)⟩, ⟨238, true, (160231/500000)⟩, ⟨234, true, (77057/200000)⟩, ⟨38, true, (357129/1000000)⟩, ⟨34, true, (240227/500000)⟩, ⟨79, true, (79437/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨134, true, (538633/1000000)⟩, ⟨259, true, (166199/500000)⟩, ⟨368, false, (41189/200000)⟩, ⟨238, true, (160231/500000)⟩, ⟨234, true, (77057/200000)⟩, ⟨38, true, (357129/1000000)⟩, ⟨34, true, (240227/500000)⟩, ⟨79, true, (79437/500000)⟩, ⟨178, true, (166027/1000000)⟩, ⟨68, true, (104677/1000000)⟩, ⟨267, true, (276011/1000000)⟩, ⟨578, true, (107361/1000000)⟩, ⟨357, true, (8599/50000)⟩, ⟨379, true, (143003/1000000)⟩, ⟨279, true, (73199/500000)⟩, ⟨235, true, (379297/1000000)⟩, ⟨246, true, (157823/1000000)⟩, ⟨678, true, (3101/20000)⟩, ⟨248, true, (152127/1000000)⟩, ⟨457, true, (95671/1000000)⟩, ⟨369, true, (60757/500000)⟩, ⟨14, true, (350921/1000000)⟩, ⟨247, true, (310143/1000000)⟩, ⟨48, true, (16147/100000)⟩, ⟨236, true, (67231/500000)⟩, ⟨36, true, (39863/250000)⟩, ⟨347, true, (101591/250000)⟩, ⟨125, true, (92939/250000)⟩, ⟨15, true, (365733/1000000)⟩, ⟨17, true, (179733/1000000)⟩, ⟨579, false, (49747/250000)⟩, ⟨347, false, (13117/25000)⟩, ⟨237, true, (75293/200000)⟩, ⟨469, true, (325847/1000000)⟩, ⟨46, true, (114001/500000)⟩, ⟨489, true, (1/5)⟩, ⟨149, true, (1/5)⟩, ⟨459, false, (249/1000)⟩, ⟨359, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨59, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 30, 32, 34, 36, 37, 38, 39, 44, 48, 59, 60, 61, 63, 65, 67, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 90] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 24, [52, 20, 33], ⟨349, true, (540361/1000000)⟩⟩, ⟨.polynomial 25, [13, 14, 44], ⟨359, true, (407983/1000000)⟩⟩, ⟨.polynomial 59, [51, 50, 19], ⟨378, true, (6821/20000)⟩⟩, ⟨.polynomial 92, [22, 49, 47], ⟨145, true, (281671/1000000)⟩⟩, ⟨.polynomial 28, [48, 15, 12], ⟨158, true, (91597/250000)⟩⟩, ⟨.polynomial 99, [16, 48, 47], ⟨589, true, (293361/1000000)⟩⟩, ⟨.polynomial 30, [10], ⟨123, true, (77057/200000)⟩⟩, ⟨.polynomial 31, [35], ⟨13, true, (365733/1000000)⟩⟩]
def state82 : List Endpoint := [⟨13, true, (365733/1000000)⟩, ⟨123, true, (77057/200000)⟩, ⟨589, true, (293361/1000000)⟩, ⟨158, true, (91597/250000)⟩, ⟨145, true, (281671/1000000)⟩, ⟨378, true, (6821/20000)⟩, ⟨359, true, (407983/1000000)⟩, ⟨349, true, (540361/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 32, [4], ⟨134, false, (718329/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨145, false, (461367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [51, 62, 44, 35, 65, 22, 29], ⟨567, true, (115307/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [51, 54, 18, 66, 34, 58, 46], ⟨478, true, (4709/40000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 0,4, true⟩, [51, 60, 65, 36, 68, 18, 35], ⟨46, true, (229537/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 4,7, false⟩, [52, 61, 66, 37, 35, 39, 1], ⟨467, true, (220949/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,1, false⟩, [53, 62, 67, 38, 41, 64, 9], ⟨156, true, (402577/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,8), 6, 5,9, false⟩, [54, 63, 68, 39, 16, 13, 9], ⟨569, true, (326333/1000000)⟩⟩]
def state83 : List Endpoint := [⟨569, true, (326333/1000000)⟩, ⟨156, true, (402577/1000000)⟩, ⟨467, true, (220949/1000000)⟩, ⟨46, true, (229537/1000000)⟩, ⟨478, true, (4709/40000)⟩, ⟨567, true, (115307/1000000)⟩, ⟨145, false, (461367/1000000)⟩, ⟨134, false, (718329/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,3,8), 6, 7,9, false⟩, [55, 64, 69, 40, 30, 29, 58], ⟨679, true, (115187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [48, 3, 66, 69, 9, 38, 46], ⟨16, true, (288403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,3, false⟩, [49, 4, 67, 70, 22, 50], ⟨236, true, (6751/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 5,9, true⟩, [50, 5, 68, 71, 57, 56, 49], ⟨569, false, (565459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [10, 64, 66, 39, 24, 35, 13], ⟨237, true, (76349/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [1, 4, 64, 10, 49, 3, 75], ⟨17, true, (90347/500000)⟩⟩]
def state84 : List Endpoint := [⟨17, true, (90347/500000)⟩, ⟨237, true, (76349/200000)⟩, ⟨569, false, (565459/1000000)⟩, ⟨236, true, (6751/50000)⟩, ⟨16, true, (288403/1000000)⟩, ⟨679, true, (115187/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-357129/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-240227/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-365733/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-160231/500000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-77057/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-152127/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-540361/1000000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((718329/1000000),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-293361/1000000),[])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((718329/1000000),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-6751/50000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7]), ((41189/200000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-326333/1000000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-288403/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-402577/1000000),[])]
def factor19 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-76349/200000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-6821/20000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-90347/500000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-101591/250000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-276011/1000000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-115187/1000000),[])]
def factor28 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-229537/1000000),[])]
def factor31 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-104677/1000000),[])]
def factor32 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-157823/1000000),[])]
def factor33 : Polynomial := [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5]),(-1,[3])]
def factor36 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (357129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((357129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (240227/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((240227/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (365733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((365733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (160231/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((160231/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (77057/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((77057/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (152127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((152127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (540361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((540361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (718329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((718329/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (293361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((293361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (281671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((281671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (6751/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((6751/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, false, (41189/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,6,8)) ≤ (((41189/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (326333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((326333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (288403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((288403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (402577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((402577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (76349/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((76349/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (6821/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((6821/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (90347/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((90347/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (101591/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((101591/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (276011/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((276011/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (115187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((115187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (229537/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((229537/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (104677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((104677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (157823/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((157823/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((27751/200000),(85501/250000)), ((31721/200000),(319733/1000000)), ((680267/1000000),(344757/500000)), ((358227/500000),(725117/1000000)), ((529671/1000000),(344757/500000)), ((358227/500000),(725117/1000000)), ((285707/500000),(188197/250000)), ((201449/1000000),(164527/500000)), ((6007/20000),(128539/250000)), ((178821/250000),(408671/500000)), ((941619/1000000),1), ((425587/1000000),(1737/4000)), ((31721/200000),(344813/1000000)), ((762471/1000000),(957797/1000000))]

def box0 : Box := [((31/251),(229613/500000)), ((31/251),(319733/1000000)), ((680267/1000000),(220/251)), ((255837/500000),(220/251)), ((529671/1000000),(220/251)), ((270387/500000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((702049/1000000),1), ((425587/1000000),(31657/55000)), ((31/251),(227813/500000)), ((686381/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(256611/1000000)⟩, ⟨1,3,true,(12047/25000)⟩, ⟨2,0,false,(229613/500000)⟩, ⟨2,5,true,(270387/500000)⟩, ⟨3,1,false,(319733/1000000)⟩, ⟨3,2,true,(680267/1000000)⟩, ⟨3,11,true,(425587/1000000)⟩, ⟨4,3,true,(255837/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(229613/500000)), ((31/251),(319733/1000000)), ((680267/1000000),(127/160)), ((358227/500000),(400891/500000)), ((529671/1000000),(220/251)), ((270387/500000),(145109/200000)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((941619/1000000),1), ((425587/1000000),(31657/55000)), ((31/251),(428551/1000000)), ((686381/1000000),1)]
def cutGroup1 : List Cut := [⟨5,3,true,(11983/20000)⟩, ⟨5,10,true,(22583/31250)⟩, ⟨6,2,false,(127/160)⟩, ⟨6,3,true,(358227/500000)⟩, ⟨6,10,true,(941619/1000000)⟩, ⟨7,12,false,(428551/1000000)⟩, ⟨8,3,false,(400891/500000)⟩, ⟨8,5,false,(145109/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(229613/500000)), ((31/251),(319733/1000000)), ((680267/1000000),(127/160)), ((358227/500000),(400891/500000)), ((529671/1000000),(783549/1000000)), ((270387/500000),(725117/1000000)), ((80017/250000),(188197/250000)), ((201449/1000000),(505589/1000000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((941619/1000000),1), ((425587/1000000),(31657/55000)), ((31/251),(391013/1000000)), ((762471/1000000),1)]
def cutGroup2 : List Cut := [⟨9,4,false,(783549/1000000)⟩, ⟨10,12,false,(391013/1000000)⟩, ⟨11,5,false,(725117/1000000)⟩, ⟨12,13,true,(762471/1000000)⟩, ⟨13,7,true,(201449/1000000)⟩, ⟨14,6,true,(80017/250000)⟩, ⟨15,6,false,(188197/250000)⟩, ⟨16,7,false,(505589/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(85501/250000)), ((31/251),(319733/1000000)), ((680267/1000000),(127/160)), ((358227/500000),(400891/500000)), ((529671/1000000),(783549/1000000)), ((270387/500000),(725117/1000000)), ((59923/125000),(188197/250000)), ((201449/1000000),(237711/500000)), ((6007/20000),(4597/8000)), ((569561/1000000),(859101/1000000)), ((941619/1000000),1), ((425587/1000000),(31657/55000)), ((31/251),(374893/1000000)), ((762471/1000000),1)]
def cutGroup3 : List Cut := [⟨16,12,false,(374893/1000000)⟩, ⟨17,0,false,(85501/250000)⟩, ⟨17,6,true,(59923/125000)⟩, ⟨18,7,false,(237711/500000)⟩, ⟨19,9,true,(569561/1000000)⟩, ⟨20,8,false,(4597/8000)⟩, ⟨21,9,false,(859101/1000000)⟩, ⟨22,8,true,(6007/20000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(85501/250000)), ((31/251),(319733/1000000)), ((680267/1000000),(127/160)), ((358227/500000),(400891/500000)), ((529671/1000000),(783549/1000000)), ((270387/500000),(725117/1000000)), ((526427/1000000),(188197/250000)), ((201449/1000000),(458583/1000000)), ((6007/20000),(128539/250000)), ((686539/1000000),(408671/500000)), ((941619/1000000),1), ((425587/1000000),(31657/55000)), ((31/251),(350101/1000000)), ((762471/1000000),1)]
def cutGroup4 : List Cut := [⟨23,8,false,(8063/15625)⟩, ⟨24,9,false,(408671/500000)⟩, ⟨25,6,true,(100957/200000)⟩, ⟨26,6,true,(526427/1000000)⟩, ⟨27,12,false,(350101/1000000)⟩, ⟨28,9,true,(686539/1000000)⟩, ⟨29,8,false,(128539/250000)⟩, ⟨30,7,false,(458583/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(85501/250000)), ((31/251),(319733/1000000)), ((680267/1000000),(127/160)), ((358227/500000),(400891/500000)), ((529671/1000000),(783549/1000000)), ((270387/500000),(725117/1000000)), ((285707/500000),(188197/250000)), ((201449/1000000),(164527/500000)), ((6007/20000),(128539/250000)), ((178821/250000),(408671/500000)), ((941619/1000000),1), ((425587/1000000),(31657/55000)), ((31/251),(344813/1000000)), ((762471/1000000),(957797/1000000))]
def cutGroup5 : List Cut := [⟨31,7,false,(208787/500000)⟩, ⟨32,6,true,(270283/500000)⟩, ⟨32,7,false,(395581/1000000)⟩, ⟨33,6,true,(285707/500000)⟩, ⟨33,7,false,(164527/500000)⟩, ⟨34,9,true,(178821/250000)⟩, ⟨34,12,false,(344813/1000000)⟩, ⟨34,13,false,(957797/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨35,3,false,(725117/1000000)⟩, ⟨35,5,true,(358227/500000)⟩, ⟨36,0,true,(27751/200000)⟩, ⟨37,2,false,(344757/500000)⟩, ⟨37,11,false,(1737/4000)⟩, ⟨38,4,false,(344757/500000)⟩, ⟨39,12,true,(31721/200000)⟩, ⟨40,1,true,(31721/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor41.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor41 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBPR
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  exact coordinate_false p hbox hs hstate84


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBPR : OrientHolds true (Bracket.eval W (2,6,8))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmpmp
