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

/-! The scalar contradiction of the CR/FS route Rpmmpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmmp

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,2,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb19 := (Bracket.fact (8,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (8,9,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨159, false, (92339163/251000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (10825938800473/62750000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (6911673167/50000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (92339163/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((92339163/251000000))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (279116055909/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-279116055909/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (6911673167/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6911673167/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (1,[36, 357]), (-1,[37, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(-1,[356, 379]), (1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(1,[135, 579]), (-1,[357, 159]), (-1,[359, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(-1,[359, 679]), (-1,[369, 579]), (1,[379, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [[(-1,[45, 369]), (-1,[456, 39]), (1,[56, 349]), (-1,[46, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(1,[345, 159]), (1,[135, 459]), (-1,[359, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 8 3 4 5 9
def clause : Clause := [[(-1,[345, 689]), (-1,[459, 368]), (-1,[359, 468]), (1,[349, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨7,3,5,1,9⟩
def clause : Clause := [[(-1,[357, 179]), (1,[137, 579]), (-1,[379, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,5,7,8⟩
def clause : Clause := [[(-1,[345, 378]), (1,[347, 358]), (-1,[348, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 40, 27], ⟨137, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [4, 42, 37], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [5, 36, 27], ⟨357, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [6, 43, 28], ⟨379, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [76, 67, 73, 71, 23], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 4, [77, 47, 0, 62, 22], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 5, [73, 44, 72, 47, 3], ⟨36, true, (6847/62500)⟩⟩, ⟨.polynomial 6, [48, 41, 46, 45, 4], ⟨369, true, (129087/1000000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (129087/1000000)⟩, ⟨36, true, (6847/62500)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨379, false, (380989/1000000)⟩, ⟨357, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨137, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [75, 40, 71, 55, 12], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 8, [49, 35, 48, 36, 13], ⟨579, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [79, 52, 73, 4, 19], ⟨13, true, (56453/500000)⟩⟩, ⟨.polynomial 10, [57, 38, 53, 40, 13], ⟨137, true, (46479/250000)⟩⟩, ⟨.polynomial 11, [56, 39, 52, 41, 11], ⟨457, true, (102863/1000000)⟩⟩, ⟨.polynomial 12, [53, 35, 51, 3, 9], ⟨567, true, (18661/200000)⟩⟩, ⟨.polynomial 13, [78, 40, 74, 53, 27], ⟨139, true, (122103/1000000)⟩⟩, ⟨.polynomial 14, [54, 37, 7, 5, 13], ⟨379, true, (137337/1000000)⟩⟩]
def state1 : List Endpoint := [⟨379, true, (137337/1000000)⟩, ⟨139, true, (122103/1000000)⟩, ⟨567, true, (18661/200000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨137, true, (46479/250000)⟩, ⟨13, true, (56453/500000)⟩, ⟨579, true, (103239/1000000)⟩, ⟨45, true, (41583/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [56, 76, 6, 5, 0, 79, 19], ⟨17, true, (4033/40000)⟩⟩, ⟨.polynomial 16, [64, 85, 8, 73, 84, 70, 35], ⟨256, true, (6057/62500)⟩⟩, ⟨.polynomial 17, [60, 86, 81, 74, 7, 0, 35], ⟨126, true, (115723/1000000)⟩⟩, ⟨.polynomial 18, [66, 0, 51, 75, 61, 72, 25], ⟨256, true, (59773/500000)⟩⟩, ⟨.polynomial 19, [91, 61, 73, 87, 88, 67, 30], ⟨46, true, (25129/250000)⟩⟩, ⟨.polynomial 20, [12, 13, 52, 85, 0, 60, 26], ⟨56, true, (34079/250000)⟩⟩, ⟨.polynomial 21, [57, 48, 42, 64, 55, 49, 23], ⟨379, true, (35131/250000)⟩⟩, ⟨.polynomial 22, [90, 45, 84, 61, 87, 9, 26], ⟨67, true, (24251/200000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (24251/200000)⟩, ⟨379, true, (35131/250000)⟩, ⟨56, true, (34079/250000)⟩, ⟨46, true, (25129/250000)⟩, ⟨256, true, (59773/500000)⟩, ⟨126, true, (115723/1000000)⟩, ⟨256, true, (6057/62500)⟩, ⟨17, true, (4033/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [17, 3, 69], ⟨34, true, (75767/250000)⟩⟩, ⟨.polynomial 24, [4, 84, 53], ⟨48, true, (71629/250000)⟩⟩, ⟨.polynomial 25, [88, 9, 53], ⟨15, true, (11473/40000)⟩⟩, ⟨.polynomial 26, [83, 7, 68], ⟨235, true, (152773/500000)⟩⟩, ⟨.polynomial 27, [69, 66, 14], ⟨357, true, (55861/200000)⟩⟩, ⟨.polynomial 28, [32, 6, 19], ⟨357, false, (254613/500000)⟩⟩, ⟨.polynomial 29, [17, 59, 57], ⟨145, true, (288863/1000000)⟩⟩, ⟨.polynomial 30, [17, 21, 53], ⟨569, true, (36193/125000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (36193/125000)⟩, ⟨145, true, (288863/1000000)⟩, ⟨357, false, (254613/500000)⟩, ⟨357, true, (55861/200000)⟩, ⟨235, true, (152773/500000)⟩, ⟨15, true, (11473/40000)⟩, ⟨48, true, (71629/250000)⟩, ⟨34, true, (75767/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨569, true, (36193/125000)⟩, ⟨145, true, (288863/1000000)⟩, ⟨357, false, (254613/500000)⟩, ⟨357, true, (55861/200000)⟩, ⟨235, true, (152773/500000)⟩, ⟨15, true, (11473/40000)⟩, ⟨48, true, (71629/250000)⟩, ⟨34, true, (75767/250000)⟩, ⟨67, true, (24251/200000)⟩, ⟨379, true, (35131/250000)⟩, ⟨56, true, (34079/250000)⟩, ⟨46, true, (25129/250000)⟩, ⟨256, true, (59773/500000)⟩, ⟨17, true, (4033/40000)⟩, ⟨139, true, (122103/1000000)⟩, ⟨457, true, (102863/1000000)⟩, ⟨137, true, (46479/250000)⟩, ⟨45, true, (41583/200000)⟩, ⟨36, true, (6847/62500)⟩, ⟨159, false, (92339163/251000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 20, 23, 25, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 58, 59, 61, 62, 67, 69, 70, 71, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 94, 97, 99, 101, 102, 103, 104] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [44, 2], ⟨358, true, (3503/25000)⟩⟩, ⟨.polynomial 32, [62], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 33, [7], ⟨13, true, (11473/40000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (711137/1000000)⟩⟩, ⟨.polynomial 35, [53], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [39, 53, 15, 23, 11, 55, 48], ⟨468, true, (28383/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [39, 0, 68, 17, 76, 67, 66], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [39, 48, 20, 71, 38, 36], ⟨78, false, (735583/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, false, (735583/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨468, true, (28383/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (711137/1000000)⟩, ⟨13, true, (11473/40000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (3503/25000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [0, 46, 70, 16, 25, 23, 51], ⟨456, true, (4351/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 60, 67, 2, 77, 75, 26], ⟨56, true, (229851/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [38, 61, 68, 3, 65, 13, 25], ⟨567, true, (24197/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [38, 59, 23, 4, 68, 61, 54], ⟨468, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [35, 53, 28, 15, 82, 80, 79], ⟨27, true, (110111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [36, 54, 29, 16, 78, 44, 42], ⟨78, false, (73427/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [37, 55, 30, 17, 66, 15], ⟨457, true, (52577/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [38, 56, 31, 18, 62, 55], ⟨579, true, (12909/125000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (12909/125000)⟩, ⟨457, true, (52577/500000)⟩, ⟨78, false, (73427/100000)⟩, ⟨27, true, (110111/1000000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (24197/200000)⟩, ⟨56, true, (229851/1000000)⟩, ⟨456, true, (4351/40000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [18, 5, 62, 64, 86, 84, 3], ⟨26, true, (110857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [19, 6, 63, 65, 66, 33], ⟨136, true, (160699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [20, 7, 64, 66, 65, 27], ⟨369, true, (152409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [41, 19, 0, 67, 17, 75, 73], ⟨126, true, (212741/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [42, 20, 1, 68, 42], ⟨569, false, (25379/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 5, 30, 24, 18, 26, 84], ⟨17, true, (77877/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [44, 6, 31, 25, 20, 78, 76], ⟨127, true, (162969/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 64, 65, 8, 92, 91, 90], ⟨27, true, (7339/62500)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (7339/62500)⟩, ⟨127, true, (162969/1000000)⟩, ⟨17, true, (77877/500000)⟩, ⟨569, false, (25379/50000)⟩, ⟨126, true, (212741/1000000)⟩, ⟨369, true, (152409/1000000)⟩, ⟨136, true, (160699/1000000)⟩, ⟨26, true, (110857/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [45, 65, 66, 9, 31, 90, 21], ⟨37, true, (329483/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [46, 66, 67, 10, 86, 29, 23], ⟨237, true, (28337/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [47, 67, 68, 11, 21, 22], ⟨347, false, (527343/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [6, 64, 11, 16, 76, 9, 41], ⟨137, true, (11737/50000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [7, 65, 12, 17, 75, 9], ⟨379, true, (31633/200000)⟩⟩, ⟨.polynomial 36, [93, 7, 70], ⟨15, true, (170877/500000)⟩⟩, ⟨.polynomial 37, [23, 88, 81], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 38, [89, 84, 19], ⟨248, true, (75493/250000)⟩⟩]
def state7 : List Endpoint := [⟨248, true, (75493/250000)⟩, ⟨234, true, (75493/250000)⟩, ⟨15, true, (170877/500000)⟩, ⟨379, true, (31633/200000)⟩, ⟨137, true, (11737/50000)⟩, ⟨347, false, (527343/1000000)⟩, ⟨237, true, (28337/100000)⟩, ⟨37, true, (329483/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨248, true, (75493/250000)⟩, ⟨234, true, (75493/250000)⟩, ⟨15, true, (170877/500000)⟩, ⟨379, true, (31633/200000)⟩, ⟨137, true, (11737/50000)⟩, ⟨347, false, (527343/1000000)⟩, ⟨237, true, (28337/100000)⟩, ⟨37, true, (329483/1000000)⟩, ⟨27, true, (7339/62500)⟩, ⟨127, true, (162969/1000000)⟩, ⟨17, true, (77877/500000)⟩, ⟨569, false, (25379/50000)⟩, ⟨126, true, (212741/1000000)⟩, ⟨26, true, (110857/1000000)⟩, ⟨579, true, (12909/125000)⟩, ⟨457, true, (52577/500000)⟩, ⟨78, false, (73427/100000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (24197/200000)⟩, ⟨56, true, (229851/1000000)⟩, ⟨456, true, (4351/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (711137/1000000)⟩, ⟨13, true, (11473/40000)⟩, ⟨123, true, (279/1000)⟩, ⟨358, true, (3503/25000)⟩, ⟨139, true, (122103/1000000)⟩, ⟨159, false, (92339163/251000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 29, 30, 31, 46, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 102] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [53, 51, 18], ⟨357, true, (61397/200000)⟩⟩, ⟨.polynomial 2, [30, 4, 15], ⟨357, false, (15361/31250)⟩⟩, ⟨.polynomial 40, [17, 49, 48], ⟨145, true, (145577/500000)⟩⟩, ⟨.polynomial 41, [69, 29, 26, 55, 33], ⟨39, true, (300893/1000000)⟩⟩, ⟨.polynomial 5, [70, 55, 11, 57, 2], ⟨36, true, (162549/1000000)⟩⟩, ⟨.polynomial 42, [6, 59, 29, 62, 27], ⟨235, true, (6863/20000)⟩⟩, ⟨.polynomial 43, [0, 57, 12, 59, 4], ⟨236, true, (23707/200000)⟩⟩, ⟨.polynomial 44, [61, 58, 60, 11, 5], ⟨136, true, (87857/500000)⟩⟩]
def state8 : List Endpoint := [⟨136, true, (87857/500000)⟩, ⟨236, true, (23707/200000)⟩, ⟨235, true, (6863/20000)⟩, ⟨36, true, (162549/1000000)⟩, ⟨39, true, (300893/1000000)⟩, ⟨145, true, (145577/500000)⟩, ⟨357, false, (15361/31250)⟩, ⟨357, true, (61397/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 6, [61, 11, 60, 59, 6], ⟨369, true, (80613/500000)⟩⟩, ⟨.polynomial 45, [10, 6, 70, 66, 31], ⟨245, true, (203757/1000000)⟩⟩, ⟨.polynomial 46, [78, 9, 75, 4, 49], ⟨257, true, (24309/250000)⟩⟩, ⟨.polynomial 7, [77, 8, 13, 68, 41], ⟨45, true, (112051/500000)⟩⟩, ⟨.polynomial 47, [78, 57, 14, 64, 42], ⟨59, true, (163399/500000)⟩⟩, ⟨.polynomial 48, [70, 59, 12, 10, 43], ⟨457, true, (57539/500000)⟩⟩, ⟨.polynomial 49, [68, 62, 39, 11, 42], ⟨345, true, (12713/100000)⟩⟩, ⟨.polynomial 50, [67, 12, 36, 42, 45], ⟨459, true, (102097/1000000)⟩⟩]
def state9 : List Endpoint := [⟨459, true, (102097/1000000)⟩, ⟨345, true, (12713/100000)⟩, ⟨457, true, (57539/500000)⟩, ⟨59, true, (163399/500000)⟩, ⟨45, true, (112051/500000)⟩, ⟨257, true, (24309/250000)⟩, ⟨245, true, (203757/1000000)⟩, ⟨369, true, (80613/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [15, 61, 68, 62, 46], ⟨579, true, (106209/1000000)⟩⟩, ⟨.polynomial 13, [13, 62, 81, 69, 53], ⟨139, true, (140191/1000000)⟩⟩, ⟨.polynomial 14, [70, 60, 9, 1, 29], ⟨379, true, (40223/250000)⟩⟩, ⟨.polynomial 19, [88, 72, 79, 85, 32, 4, 53], ⟨46, true, (103979/1000000)⟩⟩, ⟨.polynomial 51, [81, 73, 32, 5, 80, 74, 54], ⟨146, true, (44653/250000)⟩⟩, ⟨.polynomial 52, [11, 13, 41, 45, 81, 75, 43], ⟨256, true, (9189/50000)⟩⟩, ⟨.polynomial 53, [75, 69, 73, 19, 21, 1, 44], ⟨567, true, (127341/1000000)⟩⟩, ⟨.polynomial 22, [89, 65, 10, 74, 19, 0, 52], ⟨67, true, (78333/500000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (78333/500000)⟩, ⟨567, true, (127341/1000000)⟩, ⟨256, true, (9189/50000)⟩, ⟨146, true, (44653/250000)⟩, ⟨46, true, (103979/1000000)⟩, ⟨379, true, (40223/250000)⟩, ⟨139, true, (140191/1000000)⟩, ⟨579, true, (106209/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [9, 65, 8, 74, 76, 41, 55], ⟨568, true, (61599/500000)⟩⟩, ⟨.polynomial 23, [20, 5, 81], ⟨34, true, (44941/125000)⟩⟩, ⟨.polynomial 55, [19, 86, 82], ⟨234, true, (60907/200000)⟩⟩, ⟨.polynomial 26, [20, 5, 80], ⟨235, true, (79063/200000)⟩⟩, ⟨.polynomial 56, [17, 37, 74], ⟨125, true, (70641/200000)⟩⟩, ⟨.polynomial 57, [85, 21, 8], ⟨134, true, (223663/500000)⟩⟩, ⟨.polynomial 27, [83, 81, 7], ⟨357, true, (313341/1000000)⟩⟩, ⟨.polynomial 28, [60, 12, 14], ⟨357, false, (7592/15625)⟩⟩]
def state11 : List Endpoint := [⟨357, false, (7592/15625)⟩, ⟨357, true, (313341/1000000)⟩, ⟨134, true, (223663/500000)⟩, ⟨125, true, (70641/200000)⟩, ⟨235, true, (79063/200000)⟩, ⟨234, true, (60907/200000)⟩, ⟨34, true, (44941/125000)⟩, ⟨568, true, (61599/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [18, 79, 78], ⟨145, true, (150539/500000)⟩⟩, ⟨.polynomial 30, [10, 16, 75], ⟨569, true, (6531/20000)⟩⟩, ⟨.polynomial 31, [83, 2], ⟨358, true, (29297/200000)⟩⟩, ⟨.polynomial 32, [8], ⟨123, true, (60907/200000)⟩⟩, ⟨.polynomial 33, [38], ⟨13, true, (170877/500000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (349461/500000)⟩⟩, ⟨.polynomial 34, [8], ⟨145, false, (276337/500000)⟩⟩, ⟨.polynomial 35, [24], ⟨135, false, (87287/100000)⟩⟩]
def state12 : List Endpoint := [⟨135, false, (87287/100000)⟩, ⟨145, false, (276337/500000)⟩, ⟨134, false, (349461/500000)⟩, ⟨13, true, (170877/500000)⟩, ⟨123, true, (60907/200000)⟩, ⟨358, true, (29297/200000)⟩, ⟨569, true, (6531/20000)⟩, ⟨145, true, (150539/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨135, false, (87287/100000)⟩, ⟨145, false, (276337/500000)⟩, ⟨134, false, (349461/500000)⟩, ⟨13, true, (170877/500000)⟩, ⟨123, true, (60907/200000)⟩, ⟨358, true, (29297/200000)⟩, ⟨569, true, (6531/20000)⟩, ⟨145, true, (150539/500000)⟩, ⟨357, false, (7592/15625)⟩, ⟨357, true, (313341/1000000)⟩, ⟨125, true, (70641/200000)⟩, ⟨235, true, (79063/200000)⟩, ⟨234, true, (60907/200000)⟩, ⟨34, true, (44941/125000)⟩, ⟨568, true, (61599/500000)⟩, ⟨67, true, (78333/500000)⟩, ⟨256, true, (9189/50000)⟩, ⟨146, true, (44653/250000)⟩, ⟨46, true, (103979/1000000)⟩, ⟨379, true, (40223/250000)⟩, ⟨139, true, (140191/1000000)⟩, ⟨345, true, (12713/100000)⟩, ⟨457, true, (57539/500000)⟩, ⟨45, true, (112051/500000)⟩, ⟨257, true, (24309/250000)⟩, ⟨248, true, (75493/250000)⟩, ⟨15, true, (170877/500000)⟩, ⟨137, true, (11737/50000)⟩, ⟨347, false, (527343/1000000)⟩, ⟨237, true, (28337/100000)⟩, ⟨27, true, (7339/62500)⟩, ⟨127, true, (162969/1000000)⟩, ⟨17, true, (77877/500000)⟩, ⟨78, false, (73427/100000)⟩, ⟨56, true, (229851/1000000)⟩, ⟨456, true, (4351/40000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 25, 26, 28, 29, 40, 42, 44, 45, 46, 48, 49, 50, 56, 59, 60, 61, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [45, 53, 32, 71, 18, 35, 17], ⟨467, true, (115627/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 15, 70, 35, 77, 12, 69], ⟨236, true, (31269/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [35, 52, 71, 17, 25, 24, 57], ⟨456, true, (112401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 66, 69, 1, 27, 12, 25], ⟨567, true, (32767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [45, 64, 20, 2, 29, 66, 59], ⟨468, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [33, 4, 63, 68, 9, 72, 36], ⟨126, true, (24663/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [6, 59, 33, 15, 27, 13], ⟨457, true, (973/8000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [7, 60, 34, 16, 66, 59], ⟨579, true, (107327/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (107327/1000000)⟩, ⟨457, true, (973/8000)⟩, ⟨126, true, (24663/100000)⟩, ⟨468, true, (118809/1000000)⟩, ⟨567, true, (32767/250000)⟩, ⟨456, true, (112401/1000000)⟩, ⟨236, true, (31269/250000)⟩, ⟨467, true, (115627/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [16, 4, 66, 68, 84, 82, 38], ⟨26, true, (22623/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [17, 5, 67, 69, 20, 38], ⟨236, true, (129901/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 6, 68, 70, 71, 37], ⟨136, true, (88881/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [19, 7, 69, 71, 70, 30], ⟨369, true, (40907/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [50, 18, 0, 72, 50], ⟨569, false, (496361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 5, 32, 22, 16, 39, 83], ⟨17, true, (181607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [52, 6, 33, 23, 18, 24, 79], ⟨127, true, (178749/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [16, 68, 69, 8, 90, 89, 88], ⟨27, true, (117961/1000000)⟩⟩]
def state14 : List Endpoint := [⟨27, true, (117961/1000000)⟩, ⟨127, true, (178749/1000000)⟩, ⟨17, true, (181607/1000000)⟩, ⟨569, false, (496361/1000000)⟩, ⟨369, true, (40907/250000)⟩, ⟨136, true, (88881/500000)⟩, ⟨236, true, (129901/1000000)⟩, ⟨26, true, (22623/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 69, 70, 9, 29, 88, 19], ⟨37, true, (188183/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [18, 70, 71, 10, 29, 28, 21], ⟨237, true, (31981/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 71, 72, 11, 54, 20], ⟨347, false, (103039/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [6, 68, 11, 15, 80, 8, 39], ⟨137, true, (126039/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [7, 69, 12, 16, 79, 8], ⟨379, true, (165411/1000000)⟩⟩, ⟨.polynomial 36, [92, 7, 74], ⟨15, true, (367607/1000000)⟩⟩, ⟨.polynomial 58, [12, 38, 82], ⟨235, true, (406681/1000000)⟩⟩, ⟨.polynomial 38, [89, 87, 18], ⟨248, true, (304809/1000000)⟩⟩]
def state15 : List Endpoint := [⟨248, true, (304809/1000000)⟩, ⟨235, true, (406681/1000000)⟩, ⟨15, true, (367607/1000000)⟩, ⟨379, true, (165411/1000000)⟩, ⟨137, true, (126039/500000)⟩, ⟨347, false, (103039/200000)⟩, ⟨237, true, (31981/100000)⟩, ⟨37, true, (188183/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨248, true, (304809/1000000)⟩, ⟨235, true, (406681/1000000)⟩, ⟨15, true, (367607/1000000)⟩, ⟨379, true, (165411/1000000)⟩, ⟨137, true, (126039/500000)⟩, ⟨347, false, (103039/200000)⟩, ⟨237, true, (31981/100000)⟩, ⟨37, true, (188183/500000)⟩, ⟨27, true, (117961/1000000)⟩, ⟨127, true, (178749/1000000)⟩, ⟨17, true, (181607/1000000)⟩, ⟨569, false, (496361/1000000)⟩, ⟨26, true, (22623/200000)⟩, ⟨579, true, (107327/1000000)⟩, ⟨457, true, (973/8000)⟩, ⟨126, true, (24663/100000)⟩, ⟨567, true, (32767/250000)⟩, ⟨456, true, (112401/1000000)⟩, ⟨135, false, (87287/100000)⟩, ⟨134, false, (349461/500000)⟩, ⟨13, true, (170877/500000)⟩, ⟨358, true, (29297/200000)⟩, ⟨139, true, (140191/1000000)⟩, ⟨345, true, (12713/100000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 20, 21, 24, 26, 27, 29, 44, 45, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [46, 44, 16], ⟨357, true, (79267/250000)⟩⟩, ⟨.polynomial 2, [26, 4, 14], ⟨357, false, (480251/1000000)⟩⟩, ⟨.polynomial 40, [16, 42, 41], ⟨145, true, (2461/8000)⟩⟩, ⟨.polynomial 41, [61, 25, 23, 48, 21], ⟨39, true, (356791/1000000)⟩⟩, ⟨.polynomial 5, [62, 48, 11, 50, 2], ⟨36, true, (43863/250000)⟩⟩, ⟨.polynomial 43, [6, 49, 11, 51, 3], ⟨236, true, (35171/250000)⟩⟩, ⟨.polynomial 44, [53, 50, 52, 10, 4], ⟨136, true, (91603/500000)⟩⟩, ⟨.polynomial 6, [53, 10, 52, 51, 5], ⟨369, true, (166423/1000000)⟩⟩]
def state16 : List Endpoint := [⟨369, true, (166423/1000000)⟩, ⟨136, true, (91603/500000)⟩, ⟨236, true, (35171/250000)⟩, ⟨36, true, (43863/250000)⟩, ⟨39, true, (356791/1000000)⟩, ⟨145, true, (2461/8000)⟩, ⟨357, false, (480251/1000000)⟩, ⟨357, true, (79267/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [68, 7, 65, 9, 40], ⟨257, true, (4239/40000)⟩⟩, ⟨.polynomial 48, [32, 48, 8, 6, 27], ⟨457, true, (125289/1000000)⟩⟩, ⟨.polynomial 49, [57, 51, 31, 7, 34], ⟨345, true, (132279/1000000)⟩⟩, ⟨.polynomial 8, [10, 49, 56, 50, 29], ⟨579, true, (26931/250000)⟩⟩, ⟨.polynomial 13, [8, 50, 68, 57, 42], ⟨139, true, (37017/250000)⟩⟩, ⟨.polynomial 14, [58, 48, 5, 1, 24], ⟨379, true, (41537/250000)⟩⟩, ⟨.polynomial 18, [3, 29, 11, 8, 61, 66, 33], ⟨256, true, (200943/1000000)⟩⟩, ⟨.polynomial 19, [76, 61, 67, 73, 27, 4, 43], ⟨46, true, (105133/1000000)⟩⟩]
def state17 : List Endpoint := [⟨46, true, (105133/1000000)⟩, ⟨256, true, (200943/1000000)⟩, ⟨379, true, (41537/250000)⟩, ⟨139, true, (37017/250000)⟩, ⟨579, true, (26931/250000)⟩, ⟨345, true, (132279/1000000)⟩, ⟨457, true, (125289/1000000)⟩, ⟨257, true, (4239/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [69, 62, 31, 5, 68, 63, 44], ⟨146, true, (9301/50000)⟩⟩, ⟨.polynomial 53, [63, 57, 61, 14, 16, 0, 36], ⟨567, true, (4303/31250)⟩⟩, ⟨.polynomial 23, [13, 2, 67], ⟨34, true, (74717/200000)⟩⟩, ⟨.polynomial 55, [13, 71, 68], ⟨234, true, (81671/250000)⟩⟩, ⟨.polynomial 26, [14, 5, 66], ⟨235, true, (434627/1000000)⟩⟩, ⟨.polynomial 56, [12, 30, 60], ⟨125, true, (94431/250000)⟩⟩, ⟨.polynomial 57, [71, 15, 5], ⟨134, true, (231113/500000)⟩⟩, ⟨.polynomial 27, [69, 67, 5], ⟨357, true, (20231/62500)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (20231/62500)⟩, ⟨134, true, (231113/500000)⟩, ⟨125, true, (94431/250000)⟩, ⟨235, true, (434627/1000000)⟩, ⟨234, true, (81671/250000)⟩, ⟨34, true, (74717/200000)⟩, ⟨567, true, (4303/31250)⟩, ⟨146, true, (9301/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [49, 10, 12], ⟨357, false, (479117/1000000)⟩⟩, ⟨.polynomial 29, [15, 65, 64], ⟨145, true, (311289/1000000)⟩⟩, ⟨.polynomial 30, [8, 14, 61], ⟨569, true, (16921/50000)⟩⟩, ⟨.polynomial 31, [69, 2], ⟨358, true, (148331/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨123, true, (81671/250000)⟩⟩, ⟨.polynomial 33, [31], ⟨13, true, (367607/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (688711/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨145, false, (268887/500000)⟩⟩]
def state19 : List Endpoint := [⟨145, false, (268887/500000)⟩, ⟨134, false, (688711/1000000)⟩, ⟨13, true, (367607/1000000)⟩, ⟨123, true, (81671/250000)⟩, ⟨358, true, (148331/1000000)⟩, ⟨569, true, (16921/50000)⟩, ⟨145, true, (311289/1000000)⟩, ⟨357, false, (479117/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [21], ⟨135, false, (867721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 72, 43, 90, 17, 50, 16], ⟨467, true, (11853/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 83, 86, 28, 25, 10, 24], ⟨567, true, (140771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [63, 81, 20, 29, 35, 83, 76], ⟨468, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [41, 2, 80, 85, 7, 89, 45], ⟨126, true, (263797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [4, 76, 41, 13, 26, 11], ⟨457, true, (130301/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [5, 77, 42, 14, 83, 76], ⟨579, true, (109073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [14, 4, 83, 85, 101, 99, 47], ⟨26, true, (113503/1000000)⟩⟩]
def state20 : List Endpoint := [⟨26, true, (113503/1000000)⟩, ⟨579, true, (109073/1000000)⟩, ⟨457, true, (130301/1000000)⟩, ⟨126, true, (263797/1000000)⟩, ⟨468, true, (2979/25000)⟩, ⟨567, true, (140771/1000000)⟩, ⟨467, true, (11853/100000)⟩, ⟨135, false, (867721/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨26, true, (113503/1000000)⟩, ⟨579, true, (109073/1000000)⟩, ⟨457, true, (130301/1000000)⟩, ⟨126, true, (263797/1000000)⟩, ⟨468, true, (2979/25000)⟩, ⟨567, true, (140771/1000000)⟩, ⟨135, false, (867721/1000000)⟩, ⟨145, false, (268887/500000)⟩, ⟨134, false, (688711/1000000)⟩, ⟨13, true, (367607/1000000)⟩, ⟨123, true, (81671/250000)⟩, ⟨358, true, (148331/1000000)⟩, ⟨569, true, (16921/50000)⟩, ⟨357, false, (479117/1000000)⟩, ⟨357, true, (20231/62500)⟩, ⟨125, true, (94431/250000)⟩, ⟨235, true, (434627/1000000)⟩, ⟨234, true, (81671/250000)⟩, ⟨34, true, (74717/200000)⟩, ⟨256, true, (200943/1000000)⟩, ⟨379, true, (41537/250000)⟩, ⟨139, true, (37017/250000)⟩, ⟨345, true, (132279/1000000)⟩, ⟨15, true, (367607/1000000)⟩, ⟨137, true, (126039/500000)⟩, ⟨237, true, (31981/100000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 25, 26, 27, 29, 42, 44, 46, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [13, 5, 46, 48, 16, 25], ⟨236, true, (146441/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [14, 6, 47, 49, 50, 25], ⟨136, true, (4591/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [15, 7, 48, 50, 49, 22], ⟨369, true, (2087/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [30, 15, 0, 51, 30], ⟨569, false, (493029/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [31, 5, 24, 18, 13, 27, 62], ⟨17, true, (19337/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [32, 6, 25, 19, 15, 20, 58], ⟨127, true, (94837/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [13, 47, 48, 8, 69, 68, 67], ⟨27, true, (118653/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 48, 49, 9, 25, 67, 16], ⟨37, true, (396667/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (396667/1000000)⟩, ⟨27, true, (118653/1000000)⟩, ⟨127, true, (94837/500000)⟩, ⟨17, true, (19337/100000)⟩, ⟨569, false, (493029/1000000)⟩, ⟨369, true, (2087/12500)⟩, ⟨136, true, (4591/25000)⟩, ⟨236, true, (146441/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 49, 50, 10, 25, 24, 18], ⟨237, true, (345351/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 46, 10, 14, 58, 7, 30], ⟨137, true, (64729/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 47, 11, 15, 57, 7], ⟨379, true, (33569/200000)⟩⟩, ⟨.polynomial 36, [70, 6, 52], ⟨15, true, (37937/100000)⟩⟩, ⟨.polynomial 58, [11, 31, 60], ⟨235, true, (6881/15625)⟩⟩, ⟨.polynomial 38, [67, 65, 17], ⟨248, true, (7629/25000)⟩⟩, ⟨.polynomial 39, [62, 60, 19], ⟨357, true, (326771/1000000)⟩⟩, ⟨.polynomial 2, [42, 4, 16], ⟨357, false, (476071/1000000)⟩⟩]
def state22 : List Endpoint := [⟨357, false, (476071/1000000)⟩, ⟨357, true, (326771/1000000)⟩, ⟨248, true, (7629/25000)⟩, ⟨235, true, (6881/15625)⟩, ⟨15, true, (37937/100000)⟩, ⟨379, true, (33569/200000)⟩, ⟨137, true, (64729/250000)⟩, ⟨237, true, (345351/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 40, [18, 58, 57], ⟨145, true, (316301/1000000)⟩⟩, ⟨.polynomial 41, [77, 38, 26, 64, 23], ⟨39, true, (384393/1000000)⟩⟩, ⟨.polynomial 5, [78, 64, 10, 66, 2], ⟨36, true, (180959/1000000)⟩⟩, ⟨.polynomial 43, [6, 65, 10, 67, 3], ⟨236, true, (38373/250000)⟩⟩, ⟨.polynomial 44, [69, 66, 68, 10, 4], ⟨136, true, (186151/1000000)⟩⟩, ⟨.polynomial 6, [69, 10, 68, 67, 5], ⟨369, true, (4209/25000)⟩⟩, ⟨.polynomial 46, [84, 7, 81, 9, 56], ⟨257, true, (111473/1000000)⟩⟩, ⟨.polynomial 48, [45, 64, 8, 6, 29], ⟨457, true, (133291/1000000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (133291/1000000)⟩, ⟨257, true, (111473/1000000)⟩, ⟨369, true, (4209/25000)⟩, ⟨136, true, (186151/1000000)⟩, ⟨236, true, (38373/250000)⟩, ⟨36, true, (180959/1000000)⟩, ⟨39, true, (384393/1000000)⟩, ⟨145, true, (316301/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [73, 67, 35, 7, 50], ⟨345, true, (134517/1000000)⟩⟩, ⟨.polynomial 8, [10, 65, 72, 66, 31], ⟨579, true, (109403/1000000)⟩⟩, ⟨.polynomial 13, [8, 66, 84, 73, 58], ⟨139, true, (151957/1000000)⟩⟩, ⟨.polynomial 14, [74, 64, 5, 1, 23], ⟨379, true, (42067/250000)⟩⟩, ⟨.polynomial 18, [3, 31, 11, 8, 77, 82, 36], ⟨256, true, (215731/1000000)⟩⟩, ⟨.polynomial 19, [92, 77, 83, 89, 29, 4, 59], ⟨46, true, (105539/1000000)⟩⟩, ⟨.polynomial 51, [85, 78, 33, 5, 84, 79, 60], ⟨146, true, (9491/50000)⟩⟩, ⟨.polynomial 53, [79, 73, 77, 14, 16, 0, 39], ⟨567, true, (145333/1000000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (145333/1000000)⟩, ⟨146, true, (9491/50000)⟩, ⟨46, true, (105539/1000000)⟩, ⟨256, true, (215731/1000000)⟩, ⟨379, true, (42067/250000)⟩, ⟨139, true, (151957/1000000)⟩, ⟨579, true, (109403/1000000)⟩, ⟨345, true, (134517/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨567, true, (145333/1000000)⟩, ⟨146, true, (9491/50000)⟩, ⟨46, true, (105539/1000000)⟩, ⟨256, true, (215731/1000000)⟩, ⟨379, true, (42067/250000)⟩, ⟨139, true, (151957/1000000)⟩, ⟨579, true, (109403/1000000)⟩, ⟨345, true, (134517/1000000)⟩, ⟨457, true, (133291/1000000)⟩, ⟨257, true, (111473/1000000)⟩, ⟨136, true, (186151/1000000)⟩, ⟨236, true, (38373/250000)⟩, ⟨36, true, (180959/1000000)⟩, ⟨248, true, (7629/25000)⟩, ⟨15, true, (37937/100000)⟩, ⟨137, true, (64729/250000)⟩, ⟨237, true, (345351/1000000)⟩, ⟨27, true, (118653/1000000)⟩, ⟨127, true, (94837/500000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 18, 20, 22, 23, 25, 26, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [12, 2, 44], ⟨34, true, (189749/500000)⟩⟩, ⟨.polynomial 55, [12, 48, 45], ⟨234, true, (84873/250000)⟩⟩, ⟨.polynomial 26, [13, 5, 43], ⟨235, true, (462223/1000000)⟩⟩, ⟨.polynomial 56, [12, 21, 37], ⟨125, true, (394147/1000000)⟩⟩, ⟨.polynomial 57, [48, 14, 5], ⟨134, true, (468971/1000000)⟩⟩, ⟨.polynomial 27, [46, 44, 5], ⟨357, true, (331333/1000000)⟩⟩, ⟨.polynomial 28, [26, 10, 12], ⟨357, false, (237659/500000)⟩⟩, ⟨.polynomial 29, [15, 42, 41], ⟨145, true, (319291/1000000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (319291/1000000)⟩, ⟨357, false, (237659/500000)⟩, ⟨357, true, (331333/1000000)⟩, ⟨134, true, (468971/1000000)⟩, ⟨125, true, (394147/1000000)⟩, ⟨235, true, (462223/1000000)⟩, ⟨234, true, (84873/250000)⟩, ⟨34, true, (189749/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 30, [8, 14, 38], ⟨569, true, (43467/125000)⟩⟩, ⟨.polynomial 31, [46, 2], ⟨358, true, (149367/1000000)⟩⟩, ⟨.polynomial 32, [8], ⟨123, true, (84873/250000)⟩⟩, ⟨.polynomial 33, [25], ⟨13, true, (37937/100000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (680709/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨145, false, (531029/1000000)⟩⟩, ⟨.polynomial 35, [21], ⟨135, false, (865483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 59, 62, 26, 24, 9, 23], ⟨567, true, (147527/1000000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (147527/1000000)⟩, ⟨135, false, (865483/1000000)⟩, ⟨145, false, (531029/1000000)⟩, ⟨134, false, (680709/1000000)⟩, ⟨13, true, (37937/100000)⟩, ⟨123, true, (84873/250000)⟩, ⟨358, true, (149367/1000000)⟩, ⟨569, true, (43467/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [39, 57, 19, 27, 29, 59, 52], ⟨468, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [2, 51, 32, 11, 24, 9], ⟨457, true, (8543/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [3, 52, 33, 12, 58, 51], ⟨579, true, (3443/31250)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 3, 58, 60, 76, 74, 36], ⟨26, true, (56901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [13, 4, 59, 61, 17, 36], ⟨236, true, (19751/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [14, 5, 60, 62, 10, 17, 39], ⟨126, true, (13809/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [15, 6, 61, 63, 64, 37], ⟨136, true, (93223/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [16, 7, 62, 64, 63, 27], ⟨369, true, (16871/100000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (16871/100000)⟩, ⟨136, true, (93223/500000)⟩, ⟨126, true, (13809/50000)⟩, ⟨236, true, (19751/125000)⟩, ⟨26, true, (56901/500000)⟩, ⟨579, true, (3443/31250)⟩, ⟨457, true, (8543/62500)⟩, ⟨468, true, (119203/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [44, 15, 0, 65, 44], ⟨569, false, (491279/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 6, 29, 19, 13, 39, 76], ⟨17, true, (39779/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [46, 7, 30, 20, 15, 22, 72], ⟨127, true, (98181/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [13, 61, 62, 9, 83, 82, 81], ⟨27, true, (118979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 62, 63, 10, 27, 81, 16], ⟨37, true, (202857/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 63, 64, 11, 27, 26, 18], ⟨237, true, (180493/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 60, 11, 14, 72, 7, 35], ⟨137, true, (262301/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 61, 12, 15, 71, 7], ⟨379, true, (16921/100000)⟩⟩]
def state28 : List Endpoint := [⟨379, true, (16921/100000)⟩, ⟨137, true, (262301/1000000)⟩, ⟨237, true, (180493/500000)⟩, ⟨37, true, (202857/500000)⟩, ⟨27, true, (118979/1000000)⟩, ⟨127, true, (98181/500000)⟩, ⟨17, true, (39779/200000)⟩, ⟨569, false, (491279/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 36, [84, 6, 66], ⟨15, true, (76979/200000)⟩⟩, ⟨.polynomial 58, [12, 36, 74], ⟨235, true, (466739/1000000)⟩⟩, ⟨.polynomial 38, [81, 79, 17], ⟨248, true, (305203/1000000)⟩⟩, ⟨.polynomial 39, [76, 74, 19], ⟨357, true, (333527/1000000)⟩⟩, ⟨.polynomial 2, [56, 4, 17], ⟨357, false, (473603/1000000)⟩⟩, ⟨.polynomial 40, [19, 72, 71], ⟨145, true, (5042/15625)⟩⟩, ⟨.polynomial 41, [91, 43, 26, 78, 23], ⟨39, true, (993/2500)⟩⟩, ⟨.polynomial 5, [92, 78, 10, 80, 2], ⟨36, true, (91839/500000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (91839/500000)⟩, ⟨39, true, (993/2500)⟩, ⟨145, true, (5042/15625)⟩, ⟨357, false, (473603/1000000)⟩, ⟨357, true, (333527/1000000)⟩, ⟨248, true, (305203/1000000)⟩, ⟨235, true, (466739/1000000)⟩, ⟨15, true, (76979/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨36, true, (91839/500000)⟩, ⟨39, true, (993/2500)⟩, ⟨145, true, (5042/15625)⟩, ⟨357, false, (473603/1000000)⟩, ⟨357, true, (333527/1000000)⟩, ⟨248, true, (305203/1000000)⟩, ⟨235, true, (466739/1000000)⟩, ⟨15, true, (76979/200000)⟩, ⟨379, true, (16921/100000)⟩, ⟨137, true, (262301/1000000)⟩, ⟨237, true, (180493/500000)⟩, ⟨27, true, (118979/1000000)⟩, ⟨127, true, (98181/500000)⟩, ⟨569, false, (491279/1000000)⟩, ⟨126, true, (13809/50000)⟩, ⟨26, true, (56901/500000)⟩, ⟨135, false, (865483/1000000)⟩, ⟨134, false, (680709/1000000)⟩, ⟨358, true, (149367/1000000)⟩, ⟨345, true, (134517/1000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 18, 20, 25, 27, 30, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 43, [6, 40, 10, 42, 3], ⟨236, true, (162537/1000000)⟩⟩, ⟨.polynomial 44, [44, 41, 43, 10, 4], ⟨136, true, (37557/200000)⟩⟩, ⟨.polynomial 6, [44, 10, 43, 42, 5], ⟨369, true, (33901/200000)⟩⟩, ⟨.polynomial 46, [59, 7, 56, 9, 31], ⟨257, true, (14451/125000)⟩⟩, ⟨.polynomial 48, [23, 39, 8, 6, 20], ⟨457, true, (138807/1000000)⟩⟩, ⟨.polynomial 49, [48, 42, 23, 7, 25], ⟨345, true, (2126/15625)⟩⟩, ⟨.polynomial 8, [10, 40, 47, 41, 22], ⟨579, true, (27603/250000)⟩⟩, ⟨.polynomial 13, [8, 41, 59, 48, 33], ⟨139, true, (76881/500000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (76881/500000)⟩, ⟨579, true, (27603/250000)⟩, ⟨345, true, (2126/15625)⟩, ⟨457, true, (138807/1000000)⟩, ⟨257, true, (14451/125000)⟩, ⟨369, true, (33901/200000)⟩, ⟨136, true, (37557/200000)⟩, ⟨236, true, (162537/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [49, 39, 5, 1, 21], ⟨379, true, (16947/100000)⟩⟩, ⟨.polynomial 18, [3, 23, 11, 8, 52, 57, 26], ⟨256, true, (22707/100000)⟩⟩, ⟨.polynomial 19, [67, 52, 58, 64, 25, 4, 34], ⟨46, true, (52913/500000)⟩⟩, ⟨.polynomial 51, [60, 53, 25, 5, 59, 54, 35], ⟨146, true, (963/5000)⟩⟩, ⟨.polynomial 53, [54, 48, 52, 14, 16, 0, 29], ⟨567, true, (3779/25000)⟩⟩, ⟨.polynomial 23, [13, 2, 58], ⟨34, true, (47813/125000)⟩⟩, ⟨.polynomial 55, [13, 62, 59], ⟨234, true, (348537/1000000)⟩⟩, ⟨.polynomial 26, [14, 5, 57], ⟨235, true, (482607/1000000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (482607/1000000)⟩, ⟨234, true, (348537/1000000)⟩, ⟨34, true, (47813/125000)⟩, ⟨567, true, (3779/25000)⟩, ⟨146, true, (963/5000)⟩, ⟨46, true, (52913/500000)⟩, ⟨256, true, (22707/100000)⟩, ⟨379, true, (16947/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [12, 28, 51], ⟨125, true, (40497/100000)⟩⟩, ⟨.polynomial 57, [62, 15, 5], ⟨134, true, (94677/200000)⟩⟩, ⟨.polynomial 27, [60, 58, 5], ⟨357, true, (8429/25000)⟩⟩, ⟨.polynomial 28, [40, 10, 12], ⟨357, false, (473107/1000000)⟩⟩, ⟨.polynomial 29, [15, 56, 55], ⟨145, true, (324807/1000000)⟩⟩, ⟨.polynomial 30, [8, 14, 52], ⟨569, true, (88643/250000)⟩⟩, ⟨.polynomial 31, [60, 2], ⟨358, true, (14997/100000)⟩⟩, ⟨.polynomial 32, [8], ⟨123, true, (348537/1000000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (348537/1000000)⟩, ⟨358, true, (14997/100000)⟩, ⟨569, true, (88643/250000)⟩, ⟨145, true, (324807/1000000)⟩, ⟨357, false, (473107/1000000)⟩, ⟨357, true, (8429/25000)⟩, ⟨134, true, (94677/200000)⟩, ⟨125, true, (40497/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [31], ⟨13, true, (76979/200000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (675193/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨145, false, (105323/200000)⟩⟩, ⟨.polynomial 35, [21], ⟨135, false, (13499/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 73, 76, 27, 24, 9, 23], ⟨567, true, (7627/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [53, 71, 19, 28, 34, 73, 66], ⟨468, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [2, 65, 39, 11, 24, 9], ⟨457, true, (70703/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [3, 66, 40, 12, 72, 65], ⟨579, true, (111001/1000000)⟩⟩]
def state33 : List Endpoint := [⟨579, true, (111001/1000000)⟩, ⟨457, true, (70703/500000)⟩, ⟨468, true, (14901/125000)⟩, ⟨567, true, (7627/50000)⟩, ⟨135, false, (13499/15625)⟩, ⟨145, false, (105323/200000)⟩, ⟨134, false, (675193/1000000)⟩, ⟨13, true, (76979/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 3, 72, 74, 90, 88, 43], ⟨26, true, (28491/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [13, 4, 73, 75, 17, 43], ⟨236, true, (165827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [14, 5, 74, 76, 10, 17, 46], ⟨126, true, (286433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [15, 6, 75, 77, 78, 44], ⟨136, true, (93991/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [16, 7, 76, 78, 77, 27], ⟨369, true, (84867/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [58, 15, 0, 79, 12, 44, 89], ⟨16, true, (148123/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [59, 16, 1, 80, 59], ⟨569, false, (98051/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 7, 30, 20, 14, 46, 91], ⟨17, true, (50431/250000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (50431/250000)⟩, ⟨569, false, (98051/200000)⟩, ⟨16, true, (148123/500000)⟩, ⟨369, true, (84867/500000)⟩, ⟨136, true, (93991/500000)⟩, ⟨126, true, (286433/1000000)⟩, ⟨236, true, (165827/1000000)⟩, ⟨26, true, (28491/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨17, true, (50431/250000)⟩, ⟨569, false, (98051/200000)⟩, ⟨16, true, (148123/500000)⟩, ⟨369, true, (84867/500000)⟩, ⟨136, true, (93991/500000)⟩, ⟨126, true, (286433/1000000)⟩, ⟨236, true, (165827/1000000)⟩, ⟨26, true, (28491/250000)⟩, ⟨579, true, (111001/1000000)⟩, ⟨457, true, (70703/500000)⟩, ⟨468, true, (14901/125000)⟩, ⟨567, true, (7627/50000)⟩, ⟨135, false, (13499/15625)⟩, ⟨145, false, (105323/200000)⟩, ⟨134, false, (675193/1000000)⟩, ⟨13, true, (76979/200000)⟩, ⟨123, true, (348537/1000000)⟩, ⟨358, true, (14997/100000)⟩, ⟨357, true, (8429/25000)⟩, ⟨125, true, (40497/100000)⟩, ⟨235, true, (482607/1000000)⟩, ⟨234, true, (348537/1000000)⟩, ⟨34, true, (47813/125000)⟩, ⟨46, true, (52913/500000)⟩, ⟨256, true, (22707/100000)⟩, ⟨379, true, (16947/100000)⟩, ⟨139, true, (76881/500000)⟩, ⟨345, true, (2126/15625)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 24, 25, 26, 29, 30, 31, 32, 34, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [29, 8, 25, 18, 16, 19, 55], ⟨127, true, (100441/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [14, 44, 45, 10, 66, 65, 64], ⟨27, true, (29799/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 45, 46, 11, 24, 64, 17], ⟨37, true, (81827/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [16, 46, 47, 12, 24, 23, 19], ⟨237, true, (372213/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 43, 12, 15, 55, 8, 30], ⟨137, true, (263991/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 44, 13, 16, 54, 8], ⟨379, true, (1063/6250)⟩⟩, ⟨.polynomial 36, [67, 6, 49], ⟨15, true, (96931/250000)⟩⟩, ⟨.polynomial 58, [13, 31, 57], ⟨235, true, (485897/1000000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (485897/1000000)⟩, ⟨15, true, (96931/250000)⟩, ⟨379, true, (1063/6250)⟩, ⟨137, true, (263991/1000000)⟩, ⟨237, true, (372213/1000000)⟩, ⟨37, true, (81827/200000)⟩, ⟨27, true, (29799/250000)⟩, ⟨127, true, (100441/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [64, 62, 18], ⟨248, true, (38151/125000)⟩⟩, ⟨.polynomial 0, [27, 4, 52], ⟨135, true, (694151/1000000)⟩⟩, ⟨.polynomial 39, [60, 58, 21], ⟨357, true, (16927/50000)⟩⟩, ⟨.polynomial 2, [40, 5, 19], ⟨357, false, (117977/250000)⟩⟩, ⟨.polynomial 40, [21, 56, 55], ⟨145, true, (163703/500000)⟩⟩, ⟨.polynomial 41, [75, 39, 28, 62, 25], ⟨39, true, (6304/15625)⟩⟩, ⟨.polynomial 5, [76, 62, 11, 64, 2], ⟨36, true, (46253/250000)⟩⟩, ⟨.polynomial 43, [7, 63, 11, 65, 3], ⟨236, true, (169109/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (169109/1000000)⟩, ⟨36, true, (46253/250000)⟩, ⟨39, true, (6304/15625)⟩, ⟨145, true, (163703/500000)⟩, ⟨357, false, (117977/250000)⟩, ⟨357, true, (16927/50000)⟩, ⟨135, true, (694151/1000000)⟩, ⟨248, true, (38151/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [6, 64, 66, 11, 4], ⟨136, true, (188823/1000000)⟩⟩, ⟨.polynomial 6, [67, 11, 66, 65, 5], ⟨369, true, (85143/500000)⟩⟩, ⟨.polynomial 46, [82, 7, 79, 10, 54], ⟨257, true, (59317/500000)⟩⟩, ⟨.polynomial 48, [46, 62, 8, 6, 31], ⟨457, true, (142943/1000000)⟩⟩, ⟨.polynomial 49, [10, 65, 37, 7, 48], ⟨345, true, (13717/100000)⟩⟩, ⟨.polynomial 8, [10, 63, 70, 64, 33], ⟨579, true, (111149/1000000)⟩⟩, ⟨.polynomial 13, [8, 64, 82, 71, 56], ⟨139, true, (154643/1000000)⟩⟩, ⟨.polynomial 14, [72, 62, 5, 1, 24], ⟨379, true, (10641/62500)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (10641/62500)⟩, ⟨139, true, (154643/1000000)⟩, ⟨579, true, (111149/1000000)⟩, ⟨345, true, (13717/100000)⟩, ⟨457, true, (142943/1000000)⟩, ⟨257, true, (59317/500000)⟩, ⟨369, true, (85143/500000)⟩, ⟨136, true, (188823/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 59, [3, 26, 11, 9, 14, 47, 38], ⟨56, true, (51739/200000)⟩⟩, ⟨.polynomial 18, [4, 30, 12, 9, 15, 81, 39], ⟨256, true, (58951/250000)⟩⟩, ⟨.polynomial 19, [91, 76, 82, 88, 33, 5, 58], ⟨46, true, (106023/1000000)⟩⟩, ⟨.polynomial 51, [84, 77, 32, 6, 83, 17, 59], ⟨146, true, (48723/250000)⟩⟩, ⟨.polynomial 53, [78, 72, 76, 15, 17, 0, 42], ⟨567, true, (19453/125000)⟩⟩, ⟨.polynomial 23, [14, 2, 82], ⟨34, true, (76807/200000)⟩⟩, ⟨.polynomial 60, [15, 5, 80], ⟨35, true, (536707/1000000)⟩⟩, ⟨.polynomial 55, [15, 87, 84], ⟨234, true, (355109/1000000)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (355109/1000000)⟩, ⟨35, true, (536707/1000000)⟩, ⟨34, true, (76807/200000)⟩, ⟨567, true, (19453/125000)⟩, ⟨146, true, (48723/250000)⟩, ⟨46, true, (106023/1000000)⟩, ⟨256, true, (58951/250000)⟩, ⟨56, true, (51739/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨234, true, (355109/1000000)⟩, ⟨35, true, (536707/1000000)⟩, ⟨34, true, (76807/200000)⟩, ⟨567, true, (19453/125000)⟩, ⟨146, true, (48723/250000)⟩, ⟨46, true, (106023/1000000)⟩, ⟨256, true, (58951/250000)⟩, ⟨56, true, (51739/200000)⟩, ⟨379, true, (10641/62500)⟩, ⟨139, true, (154643/1000000)⟩, ⟨579, true, (111149/1000000)⟩, ⟨345, true, (13717/100000)⟩, ⟨457, true, (142943/1000000)⟩, ⟨257, true, (59317/500000)⟩, ⟨136, true, (188823/1000000)⟩, ⟨236, true, (169109/1000000)⟩, ⟨357, true, (16927/50000)⟩, ⟨248, true, (38151/125000)⟩, ⟨15, true, (96931/250000)⟩, ⟨137, true, (263991/1000000)⟩, ⟨237, true, (372213/1000000)⟩, ⟨37, true, (81827/200000)⟩, ⟨27, true, (29799/250000)⟩, ⟨127, true, (100441/500000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 23, 25, 27, 28, 29, 30, 31, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 26, [15, 6, 46], ⟨235, true, (497913/1000000)⟩⟩, ⟨.polynomial 56, [14, 24, 40], ⟨125, true, (103129/250000)⟩⟩, ⟨.polynomial 57, [50, 16, 6], ⟨134, true, (95343/200000)⟩⟩, ⟨.polynomial 61, [19, 22, 42], ⟨135, true, (695531/1000000)⟩⟩, ⟨.polynomial 27, [50, 48, 7], ⟨357, true, (42703/125000)⟩⟩, ⟨.polynomial 28, [30, 13, 15], ⟨357, false, (14737/31250)⟩⟩, ⟨.polynomial 29, [18, 46, 45], ⟨145, true, (328943/1000000)⟩⟩, ⟨.polynomial 30, [10, 17, 42], ⟨569, true, (359773/1000000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (359773/1000000)⟩, ⟨145, true, (328943/1000000)⟩, ⟨357, false, (14737/31250)⟩, ⟨357, true, (42703/125000)⟩, ⟨135, true, (695531/1000000)⟩, ⟨134, true, (95343/200000)⟩, ⟨125, true, (103129/250000)⟩, ⟨235, true, (497913/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 31, [50, 2], ⟨358, true, (75193/500000)⟩⟩, ⟨.polynomial 32, [9], ⟨123, true, (355109/1000000)⟩⟩, ⟨.polynomial 33, [28], ⟨13, true, (96931/250000)⟩⟩, ⟨.polynomial 34, [4], ⟨134, false, (671057/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨145, false, (104657/200000)⟩⟩, ⟨.polynomial 35, [24], ⟨135, false, (86283/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 62, 65, 29, 27, 9, 26], ⟨567, true, (39071/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [43, 61, 21, 30, 32, 62, 56], ⟨468, true, (119209/1000000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (119209/1000000)⟩, ⟨567, true, (39071/250000)⟩, ⟨135, false, (86283/100000)⟩, ⟨145, false, (104657/200000)⟩, ⟨134, false, (671057/1000000)⟩, ⟨13, true, (96931/250000)⟩, ⟨123, true, (355109/1000000)⟩, ⟨358, true, (75193/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [2, 55, 35, 11, 27, 9], ⟨457, true, (2266/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [3, 56, 36, 12, 62, 55], ⟨579, true, (13953/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 3, 62, 64, 78, 76, 40], ⟨26, true, (57037/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,3, false⟩, [13, 4, 63, 65, 20, 40], ⟨36, true, (186527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [14, 5, 64, 66, 19, 40], ⟨236, true, (34319/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [15, 6, 65, 67, 11, 19, 44], ⟨126, true, (293729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [16, 7, 66, 68, 18, 41], ⟨136, true, (7569/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [17, 8, 67, 69, 68, 31], ⟨369, true, (170437/1000000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (170437/1000000)⟩, ⟨136, true, (7569/40000)⟩, ⟨126, true, (293729/1000000)⟩, ⟨236, true, (34319/200000)⟩, ⟨36, true, (186527/1000000)⟩, ⟨26, true, (57037/500000)⟩, ⟨579, true, (13953/125000)⟩, ⟨457, true, (2266/15625)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [49, 16, 0, 70, 13, 42, 79], ⟨16, true, (300527/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [50, 17, 1, 71, 50], ⟨569, false, (30597/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 8, 34, 21, 15, 44, 81], ⟨17, true, (203329/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [52, 9, 35, 22, 17, 25, 77], ⟨127, true, (2041/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [15, 67, 68, 11, 87, 86, 85], ⟨27, true, (119363/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 68, 69, 12, 31, 30, 18], ⟨37, true, (41219/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [17, 69, 70, 13, 30, 29, 20], ⟨237, true, (47561/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 66, 13, 16, 27, 8, 40], ⟨137, true, (829/3125)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (829/3125)⟩, ⟨237, true, (47561/125000)⟩, ⟨37, true, (41219/100000)⟩, ⟨27, true, (119363/1000000)⟩, ⟨127, true, (2041/10000)⟩, ⟨17, true, (203329/1000000)⟩, ⟨569, false, (30597/62500)⟩, ⟨16, true, (300527/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 67, 14, 17, 77, 8], ⟨379, true, (1707/10000)⟩⟩, ⟨.polynomial 62, [13, 40, 79], ⟨35, true, (269111/500000)⟩⟩, ⟨.polynomial 36, [90, 7, 73], ⟨15, true, (389329/1000000)⟩⟩, ⟨.polynomial 58, [14, 41, 81], ⟨235, true, (500399/1000000)⟩⟩, ⟨.polynomial 38, [87, 85, 20], ⟨248, true, (305209/1000000)⟩⟩, ⟨.polynomial 0, [32, 5, 76], ⟨135, true, (10936/15625)⟩⟩, ⟨.polynomial 39, [84, 82, 23], ⟨357, true, (85571/250000)⟩⟩, ⟨.polynomial 2, [64, 6, 21], ⟨357, false, (94133/200000)⟩⟩]
def state43 : List Endpoint := [⟨357, false, (94133/200000)⟩, ⟨357, true, (85571/250000)⟩, ⟨135, true, (10936/15625)⟩, ⟨248, true, (305209/1000000)⟩, ⟨235, true, (500399/1000000)⟩, ⟨15, true, (389329/1000000)⟩, ⟨35, true, (269111/500000)⟩, ⟨379, true, (1707/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨357, false, (94133/200000)⟩, ⟨357, true, (85571/250000)⟩, ⟨135, true, (10936/15625)⟩, ⟨248, true, (305209/1000000)⟩, ⟨235, true, (500399/1000000)⟩, ⟨15, true, (389329/1000000)⟩, ⟨35, true, (269111/500000)⟩, ⟨379, true, (1707/10000)⟩, ⟨137, true, (829/3125)⟩, ⟨237, true, (47561/125000)⟩, ⟨37, true, (41219/100000)⟩, ⟨27, true, (119363/1000000)⟩, ⟨127, true, (2041/10000)⟩, ⟨569, false, (30597/62500)⟩, ⟨16, true, (300527/1000000)⟩, ⟨126, true, (293729/1000000)⟩, ⟨26, true, (57037/500000)⟩, ⟨457, true, (2266/15625)⟩, ⟨468, true, (119209/1000000)⟩, ⟨135, false, (86283/100000)⟩, ⟨134, false, (671057/1000000)⟩, ⟨13, true, (96931/250000)⟩, ⟨123, true, (355109/1000000)⟩, ⟨358, true, (75193/500000)⟩, ⟨46, true, (106023/1000000)⟩, ⟨139, true, (154643/1000000)⟩, ⟨345, true, (13717/100000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 21, 23, 24, 26, 28, 29, 30, 31, 45, 49, 51, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 40, [17, 42, 41], ⟨145, true, (20689/62500)⟩⟩, ⟨.polynomial 41, [7, 26, 22, 48, 20], ⟨39, true, (204161/500000)⟩⟩, ⟨.polynomial 5, [8, 48, 12, 50, 2], ⟨36, true, (93897/500000)⟩⟩, ⟨.polynomial 42, [34, 23, 25, 29, 5], ⟨234, false, (326179/500000)⟩⟩, ⟨.polynomial 43, [8, 50, 13, 52, 4], ⟨236, true, (21757/125000)⟩⟩, ⟨.polynomial 44, [7, 51, 53, 13, 5], ⟨136, true, (190713/1000000)⟩⟩, ⟨.polynomial 6, [54, 13, 53, 52, 6], ⟨369, true, (85429/500000)⟩⟩, ⟨.polynomial 46, [67, 8, 65, 11, 41], ⟨257, true, (24183/200000)⟩⟩]
def state44 : List Endpoint := [⟨257, true, (24183/200000)⟩, ⟨369, true, (85429/500000)⟩, ⟨136, true, (190713/1000000)⟩, ⟨236, true, (21757/125000)⟩, ⟨234, false, (326179/500000)⟩, ⟨36, true, (93897/500000)⟩, ⟨39, true, (204161/500000)⟩, ⟨145, true, (20689/62500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [34, 49, 9, 7, 27], ⟨457, true, (146101/1000000)⟩⟩, ⟨.polynomial 49, [11, 52, 32, 8, 36], ⟨345, true, (138637/1000000)⟩⟩, ⟨.polynomial 8, [11, 50, 57, 51, 29], ⟨579, true, (22339/200000)⟩⟩, ⟨.polynomial 13, [9, 51, 68, 58, 43], ⟨139, true, (155329/1000000)⟩⟩, ⟨.polynomial 14, [59, 49, 5, 1, 25], ⟨379, true, (170821/1000000)⟩⟩, ⟨.polynomial 59, [3, 27, 12, 10, 15, 37, 33], ⟨56, true, (33163/125000)⟩⟩, ⟨.polynomial 18, [4, 29, 13, 9, 16, 67, 34], ⟨256, true, (12177/50000)⟩⟩, ⟨.polynomial 19, [76, 63, 68, 21, 31, 5, 46], ⟨46, true, (107321/1000000)⟩⟩]
def state45 : List Endpoint := [⟨46, true, (107321/1000000)⟩, ⟨256, true, (12177/50000)⟩, ⟨56, true, (33163/125000)⟩, ⟨379, true, (170821/1000000)⟩, ⟨139, true, (155329/1000000)⟩, ⟨579, true, (22339/200000)⟩, ⟨345, true, (138637/1000000)⟩, ⟨457, true, (146101/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 51, [70, 64, 31, 6, 69, 18, 47], ⟨146, true, (3086/15625)⟩⟩, ⟨.polynomial 53, [65, 59, 63, 16, 18, 0, 37], ⟨567, true, (9969/62500)⟩⟩, ⟨.polynomial 23, [15, 2, 68], ⟨34, true, (77623/200000)⟩⟩, ⟨.polynomial 60, [16, 5, 67], ⟨35, true, (273049/500000)⟩⟩, ⟨.polynomial 55, [15, 73, 70], ⟨234, true, (45007/125000)⟩⟩, ⟨.polynomial 26, [16, 6, 69], ⟨235, true, (127649/250000)⟩⟩, ⟨.polynomial 56, [14, 34, 63], ⟨125, true, (83603/200000)⟩⟩, ⟨.polynomial 57, [73, 17, 6], ⟨134, true, (481217/1000000)⟩⟩]
def state46 : List Endpoint := [⟨134, true, (481217/1000000)⟩, ⟨125, true, (83603/200000)⟩, ⟨235, true, (127649/250000)⟩, ⟨234, true, (45007/125000)⟩, ⟨35, true, (273049/500000)⟩, ⟨34, true, (77623/200000)⟩, ⟨567, true, (9969/62500)⟩, ⟨146, true, (3086/15625)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 61, [25, 32, 65], ⟨135, true, (175141/250000)⟩⟩, ⟨.polynomial 27, [73, 71, 7], ⟨357, true, (10797/31250)⟩⟩, ⟨.polynomial 28, [54, 13, 15], ⟨357, false, (470473/1000000)⟩⟩, ⟨.polynomial 29, [18, 69, 68], ⟨145, true, (332101/1000000)⟩⟩, ⟨.polynomial 30, [10, 17, 65], ⟨569, true, (364199/1000000)⟩⟩, ⟨.polynomial 31, [73, 2], ⟨358, true, (150689/1000000)⟩⟩, ⟨.polynomial 32, [9], ⟨123, true, (45007/125000)⟩⟩, ⟨.polynomial 33, [36], ⟨13, true, (389329/1000000)⟩⟩]
def state47 : List Endpoint := [⟨13, true, (389329/1000000)⟩, ⟨123, true, (45007/125000)⟩, ⟨358, true, (150689/1000000)⟩, ⟨569, true, (364199/1000000)⟩, ⟨145, true, (332101/1000000)⟩, ⟨357, false, (470473/1000000)⟩, ⟨357, true, (10797/31250)⟩, ⟨135, true, (175141/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 34, [4], ⟨134, false, (667899/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨145, false, (518783/1000000)⟩⟩, ⟨.polynomial 35, [24], ⟨135, false, (861363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [31, 85, 88, 30, 27, 9, 26], ⟨567, true, (39913/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [1, 77, 44, 10, 1], ⟨137, false, (422859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [2, 78, 45, 11, 27, 9], ⟨457, true, (74089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [3, 79, 46, 12, 85, 78], ⟨579, true, (112233/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 3, 85, 87, 101, 99, 50], ⟨26, true, (114157/1000000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (114157/1000000)⟩, ⟨579, true, (112233/1000000)⟩, ⟨457, true, (74089/500000)⟩, ⟨137, false, (422859/1000000)⟩, ⟨567, true, (39913/250000)⟩, ⟨135, false, (861363/1000000)⟩, ⟨145, false, (518783/1000000)⟩, ⟨134, false, (667899/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨26, true, (114157/1000000)⟩, ⟨579, true, (112233/1000000)⟩, ⟨457, true, (74089/500000)⟩, ⟨137, false, (422859/1000000)⟩, ⟨567, true, (39913/250000)⟩, ⟨135, false, (861363/1000000)⟩, ⟨145, false, (518783/1000000)⟩, ⟨134, false, (667899/1000000)⟩, ⟨13, true, (389329/1000000)⟩, ⟨123, true, (45007/125000)⟩, ⟨358, true, (150689/1000000)⟩, ⟨569, true, (364199/1000000)⟩, ⟨357, false, (470473/1000000)⟩, ⟨357, true, (10797/31250)⟩, ⟨135, true, (175141/250000)⟩, ⟨125, true, (83603/200000)⟩, ⟨235, true, (127649/250000)⟩, ⟨234, true, (45007/125000)⟩, ⟨35, true, (273049/500000)⟩, ⟨34, true, (77623/200000)⟩, ⟨46, true, (107321/1000000)⟩, ⟨256, true, (12177/50000)⟩, ⟨56, true, (33163/125000)⟩, ⟨379, true, (170821/1000000)⟩, ⟨139, true, (155329/1000000)⟩, ⟨345, true, (138637/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨15, true, (389329/1000000)⟩, ⟨137, true, (829/3125)⟩, ⟨237, true, (47561/125000)⟩, ⟨37, true, (41219/100000)⟩, ⟨127, true, (2041/10000)⟩, ⟨468, true, (119209/1000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 43, 45, 48, 49, 50, 52, 58, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,3, false⟩, [12, 4, 52, 54, 18, 30], ⟨36, true, (47357/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [13, 5, 53, 55, 17, 30], ⟨236, true, (176143/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [14, 6, 54, 56, 11, 17, 33], ⟨126, true, (299307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [15, 7, 55, 57, 17, 31], ⟨136, true, (190921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [16, 8, 56, 58, 57, 27], ⟨369, true, (21369/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [39, 16, 0, 59, 13, 32, 68], ⟨16, true, (303601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [40, 17, 1, 60, 40], ⟨569, false, (489037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [41, 8, 30, 20, 15, 34, 70], ⟨17, true, (25549/125000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (25549/125000)⟩, ⟨569, false, (489037/1000000)⟩, ⟨16, true, (303601/1000000)⟩, ⟨369, true, (21369/125000)⟩, ⟨136, true, (190921/1000000)⟩, ⟨126, true, (299307/1000000)⟩, ⟨236, true, (176143/1000000)⟩, ⟨36, true, (47357/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [42, 9, 31, 21, 17, 23, 66], ⟨127, true, (25817/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [43, 10, 32, 22, 70, 45, 44], ⟨278, false, (720611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [16, 57, 58, 12, 77, 76, 75], ⟨27, true, (14949/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 58, 59, 13, 30, 29, 19], ⟨37, true, (208391/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [18, 59, 60, 14, 29, 28, 21], ⟨237, true, (193521/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [6, 56, 14, 17, 27, 9, 37], ⟨137, true, (16699/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [7, 57, 15, 18, 67, 9], ⟨379, true, (17121/100000)⟩⟩, ⟨.polynomial 62, [14, 37, 69], ⟨35, true, (136933/250000)⟩⟩]
def state50 : List Endpoint := [⟨35, true, (136933/250000)⟩, ⟨379, true, (17121/100000)⟩, ⟨137, true, (16699/62500)⟩, ⟨237, true, (193521/500000)⟩, ⟨37, true, (208391/500000)⟩, ⟨27, true, (14949/125000)⟩, ⟨278, false, (720611/1000000)⟩, ⟨127, true, (25817/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [80, 8, 63], ⟨15, true, (48799/125000)⟩⟩, ⟨.polynomial 37, [15, 76, 73], ⟨234, true, (362143/1000000)⟩⟩, ⟨.polynomial 58, [16, 39, 72], ⟨235, true, (512683/1000000)⟩⟩, ⟨.polynomial 0, [32, 5, 66], ⟨135, true, (88211/125000)⟩⟩, ⟨.polynomial 39, [74, 72, 24], ⟨357, true, (86413/250000)⟩⟩, ⟨.polynomial 2, [55, 6, 22], ⟨357, false, (234773/500000)⟩⟩, ⟨.polynomial 40, [24, 70, 69], ⟨145, true, (167089/500000)⟩⟩, ⟨.polynomial 41, [7, 47, 31, 76, 28], ⟨39, true, (206227/500000)⟩⟩]
def state51 : List Endpoint := [⟨39, true, (206227/500000)⟩, ⟨145, true, (167089/500000)⟩, ⟨357, false, (234773/500000)⟩, ⟨357, true, (86413/250000)⟩, ⟨135, true, (88211/125000)⟩, ⟨235, true, (512683/1000000)⟩, ⟨234, true, (362143/1000000)⟩, ⟨15, true, (48799/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 5, [8, 76, 12, 78, 2], ⟨36, true, (38207/200000)⟩⟩, ⟨.polynomial 42, [62, 32, 34, 50, 5], ⟨234, false, (641931/1000000)⟩⟩, ⟨.polynomial 43, [7, 78, 13, 80, 4], ⟨236, true, (89101/500000)⟩⟩, ⟨.polynomial 44, [7, 79, 81, 13, 5], ⟨136, true, (19269/100000)⟩⟩, ⟨.polynomial 6, [82, 13, 81, 80, 6], ⟨369, true, (85683/500000)⟩⟩, ⟨.polynomial 45, [11, 6, 89, 54, 36], ⟨245, true, (138479/500000)⟩⟩, ⟨.polynomial 46, [96, 9, 94, 11, 70], ⟨257, true, (24577/200000)⟩⟩, ⟨.polynomial 48, [56, 78, 10, 8, 36], ⟨457, true, (149069/1000000)⟩⟩]
def state52 : List Endpoint := [⟨457, true, (149069/1000000)⟩, ⟨257, true, (24577/200000)⟩, ⟨245, true, (138479/500000)⟩, ⟨369, true, (85683/500000)⟩, ⟨136, true, (19269/100000)⟩, ⟨236, true, (89101/500000)⟩, ⟨234, false, (641931/1000000)⟩, ⟨36, true, (38207/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨457, true, (149069/1000000)⟩, ⟨257, true, (24577/200000)⟩, ⟨245, true, (138479/500000)⟩, ⟨369, true, (85683/500000)⟩, ⟨136, true, (19269/100000)⟩, ⟨236, true, (89101/500000)⟩, ⟨234, false, (641931/1000000)⟩, ⟨36, true, (38207/200000)⟩, ⟨39, true, (206227/500000)⟩, ⟨145, true, (167089/500000)⟩, ⟨357, true, (86413/250000)⟩, ⟨135, true, (88211/125000)⟩, ⟨15, true, (48799/125000)⟩, ⟨35, true, (136933/250000)⟩, ⟨379, true, (17121/100000)⟩, ⟨137, true, (16699/62500)⟩, ⟨237, true, (193521/500000)⟩, ⟨37, true, (208391/500000)⟩, ⟨27, true, (14949/125000)⟩, ⟨278, false, (720611/1000000)⟩, ⟨127, true, (25817/125000)⟩, ⟨569, false, (489037/1000000)⟩, ⟨16, true, (303601/1000000)⟩, ⟨126, true, (299307/1000000)⟩, ⟨26, true, (114157/1000000)⟩, ⟨137, false, (422859/1000000)⟩, ⟨134, false, (667899/1000000)⟩, ⟨358, true, (150689/1000000)⟩, ⟨46, true, (107321/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨468, true, (119209/1000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 32, 35, 39, 42, 52, 58, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 49, [11, 45, 27, 9, 31], ⟨345, true, (139981/1000000)⟩⟩, ⟨.polynomial 63, [11, 42, 15, 44, 26], ⟨579, true, (56837/500000)⟩⟩, ⟨.polynomial 13, [10, 44, 61, 51, 36], ⟨139, true, (155911/1000000)⟩⟩, ⟨.polynomial 14, [52, 42, 6, 1, 24], ⟨379, true, (17181/100000)⟩⟩, ⟨.polynomial 59, [3, 26, 13, 11, 15, 32, 30], ⟨56, true, (54521/200000)⟩⟩, ⟨.polynomial 18, [4, 28, 14, 10, 16, 60, 31], ⟨256, true, (250153/1000000)⟩⟩, ⟨.polynomial 19, [69, 56, 61, 19, 30, 5, 39], ⟨46, true, (21743/200000)⟩⟩, ⟨.polynomial 51, [63, 57, 30, 6, 62, 18, 40], ⟨146, true, (199779/1000000)⟩⟩]
def state53 : List Endpoint := [⟨146, true, (199779/1000000)⟩, ⟨46, true, (21743/200000)⟩, ⟨256, true, (250153/1000000)⟩, ⟨56, true, (54521/200000)⟩, ⟨379, true, (17181/100000)⟩, ⟨139, true, (155911/1000000)⟩, ⟨579, true, (56837/500000)⟩, ⟨345, true, (139981/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [13, 52, 56, 64, 24, 0, 34], ⟨267, true, (204823/1000000)⟩⟩, ⟨.polynomial 53, [59, 53, 57, 18, 19, 1, 35], ⟨567, true, (162871/1000000)⟩⟩, ⟨.polynomial 23, [17, 3, 62], ⟨34, true, (1571/4000)⟩⟩, ⟨.polynomial 60, [18, 6, 61], ⟨35, true, (3479/6250)⟩⟩, ⟨.polynomial 55, [17, 67, 64], ⟨234, true, (182101/500000)⟩⟩, ⟨.polynomial 26, [18, 7, 63], ⟨235, true, (104271/200000)⟩⟩, ⟨.polynomial 56, [15, 34, 57], ⟨125, true, (422421/1000000)⟩⟩, ⟨.polynomial 57, [67, 19, 7], ⟨134, true, (485469/1000000)⟩⟩]
def state54 : List Endpoint := [⟨134, true, (485469/1000000)⟩, ⟨125, true, (422421/1000000)⟩, ⟨235, true, (104271/200000)⟩, ⟨234, true, (182101/500000)⟩, ⟨35, true, (3479/6250)⟩, ⟨34, true, (1571/4000)⟩, ⟨567, true, (162871/1000000)⟩, ⟨267, true, (204823/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 61, [26, 31, 59], ⟨135, true, (176459/250000)⟩⟩, ⟨.polynomial 27, [67, 65, 7], ⟨357, true, (348871/1000000)⟩⟩, ⟨.polynomial 28, [50, 14, 16], ⟨357, false, (93501/200000)⟩⟩, ⟨.polynomial 29, [19, 63, 62], ⟨145, true, (335069/1000000)⟩⟩, ⟨.polynomial 30, [10, 18, 59], ⟨569, true, (73909/200000)⟩⟩, ⟨.polynomial 31, [67, 2], ⟨358, true, (75749/500000)⟩⟩, ⟨.polynomial 32, [9], ⟨123, true, (182101/500000)⟩⟩, ⟨.polynomial 33, [35], ⟨13, true, (48799/125000)⟩⟩]
def state55 : List Endpoint := [⟨13, true, (48799/125000)⟩, ⟨123, true, (182101/500000)⟩, ⟨358, true, (75749/500000)⟩, ⟨569, true, (73909/200000)⟩, ⟨145, true, (335069/1000000)⟩, ⟨357, false, (93501/200000)⟩, ⟨357, true, (348871/1000000)⟩, ⟨135, true, (176459/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 34, [4], ⟨134, false, (664931/1000000)⟩⟩, ⟨.polynomial 34, [9], ⟨145, false, (514531/1000000)⟩⟩, ⟨.polynomial 35, [25], ⟨135, false, (860019/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [33, 79, 82, 32, 28, 9, 27], ⟨567, true, (162893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [47, 68, 81, 19, 30, 28, 73], ⟨456, true, (123977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [2, 72, 44, 11, 2], ⟨137, false, (104537/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [3, 73, 45, 12, 29, 10], ⟨457, true, (151059/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 3, 79, 81, 95, 93, 49], ⟨26, true, (114337/1000000)⟩⟩]
def state56 : List Endpoint := [⟨26, true, (114337/1000000)⟩, ⟨457, true, (151059/1000000)⟩, ⟨137, false, (104537/250000)⟩, ⟨456, true, (123977/1000000)⟩, ⟨567, true, (162893/1000000)⟩, ⟨135, false, (860019/1000000)⟩, ⟨145, false, (514531/1000000)⟩, ⟨134, false, (664931/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,3, false⟩, [13, 4, 80, 82, 20, 49], ⟨36, true, (193641/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [14, 5, 81, 83, 19, 49], ⟨236, true, (36141/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [15, 6, 82, 84, 11, 19, 54], ⟨126, true, (304417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [16, 7, 83, 85, 18, 50], ⟨136, true, (193561/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [17, 8, 84, 86, 85, 32], ⟨369, true, (86117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [69, 16, 0, 87, 13, 49, 96], ⟨16, true, (12279/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [70, 17, 1, 88, 70], ⟨569, false, (97551/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 37, 35, 21, 15, 51, 98], ⟨17, true, (205751/1000000)⟩⟩]
def state57 : List Endpoint := [⟨17, true, (205751/1000000)⟩, ⟨569, false, (97551/200000)⟩, ⟨16, true, (12279/40000)⟩, ⟨369, true, (86117/500000)⟩, ⟨136, true, (193561/1000000)⟩, ⟨126, true, (304417/1000000)⟩, ⟨236, true, (36141/200000)⟩, ⟨36, true, (193641/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨17, true, (205751/1000000)⟩, ⟨569, false, (97551/200000)⟩, ⟨16, true, (12279/40000)⟩, ⟨369, true, (86117/500000)⟩, ⟨136, true, (193561/1000000)⟩, ⟨126, true, (304417/1000000)⟩, ⟨236, true, (36141/200000)⟩, ⟨36, true, (193641/1000000)⟩, ⟨26, true, (114337/1000000)⟩, ⟨457, true, (151059/1000000)⟩, ⟨137, false, (104537/250000)⟩, ⟨456, true, (123977/1000000)⟩, ⟨567, true, (162893/1000000)⟩, ⟨135, false, (860019/1000000)⟩, ⟨145, false, (514531/1000000)⟩, ⟨134, false, (664931/1000000)⟩, ⟨13, true, (48799/125000)⟩, ⟨123, true, (182101/500000)⟩, ⟨358, true, (75749/500000)⟩, ⟨357, true, (348871/1000000)⟩, ⟨135, true, (176459/250000)⟩, ⟨125, true, (422421/1000000)⟩, ⟨235, true, (104271/200000)⟩, ⟨234, true, (182101/500000)⟩, ⟨35, true, (3479/6250)⟩, ⟨34, true, (1571/4000)⟩, ⟨46, true, (21743/200000)⟩, ⟨256, true, (250153/1000000)⟩, ⟨56, true, (54521/200000)⟩, ⟨379, true, (17181/100000)⟩, ⟨139, true, (155911/1000000)⟩, ⟨579, true, (56837/500000)⟩, ⟨345, true, (139981/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨468, true, (119209/1000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [36, 31, 29, 19, 17, 21, 56], ⟨127, true, (104553/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [15, 47, 48, 10, 66, 65, 64], ⟨27, true, (29953/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 48, 49, 11, 27, 26, 18], ⟨37, true, (420867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [17, 49, 50, 12, 26, 25, 20], ⟨237, true, (196303/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 47, 35, 16, 24, 8, 34], ⟨137, true, (269539/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 48, 36, 17, 57, 8], ⟨379, true, (10779/62500)⟩⟩, ⟨.polynomial 62, [13, 34, 59], ⟨35, true, (279623/500000)⟩⟩, ⟨.polynomial 36, [69, 7, 53], ⟨15, true, (391751/1000000)⟩⟩]
def state58 : List Endpoint := [⟨15, true, (391751/1000000)⟩, ⟨35, true, (279623/500000)⟩, ⟨379, true, (10779/62500)⟩, ⟨137, true, (269539/1000000)⟩, ⟨237, true, (196303/500000)⟩, ⟨37, true, (420867/1000000)⟩, ⟨27, true, (29953/250000)⟩, ⟨127, true, (104553/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 58, [14, 35, 61], ⟨235, true, (261929/500000)⟩⟩, ⟨.polynomial 0, [28, 4, 55], ⟨135, true, (71141/100000)⟩⟩, ⟨.polynomial 39, [63, 61, 22], ⟨357, true, (348893/1000000)⟩⟩, ⟨.polynomial 2, [47, 5, 42], ⟨357, false, (466851/1000000)⟩⟩, ⟨.polynomial 40, [21, 59, 58], ⟨145, true, (337059/1000000)⟩⟩, ⟨.polynomial 41, [6, 43, 29, 65, 26], ⟨39, true, (208207/500000)⟩⟩, ⟨.polynomial 5, [7, 65, 11, 67, 2], ⟨36, true, (39049/200000)⟩⟩, ⟨.polynomial 43, [6, 66, 11, 68, 3], ⟨236, true, (91283/500000)⟩⟩]
def state59 : List Endpoint := [⟨236, true, (91283/500000)⟩, ⟨36, true, (39049/200000)⟩, ⟨39, true, (208207/500000)⟩, ⟨145, true, (337059/1000000)⟩, ⟨357, false, (466851/1000000)⟩, ⟨357, true, (348893/1000000)⟩, ⟨135, true, (71141/100000)⟩, ⟨235, true, (261929/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 44, [6, 67, 69, 11, 4], ⟨136, true, (195411/1000000)⟩⟩, ⟨.polynomial 6, [70, 11, 69, 68, 5], ⟨369, true, (34521/200000)⟩⟩, ⟨.polynomial 46, [82, 7, 80, 9, 58], ⟨257, true, (124713/1000000)⟩⟩, ⟨.polynomial 48, [51, 65, 8, 6, 32], ⟨457, true, (243/1600)⟩⟩, ⟨.polynomial 49, [10, 68, 38, 7, 55], ⟨345, true, (35369/250000)⟩⟩, ⟨.polynomial 63, [10, 65, 15, 67, 31], ⟨579, true, (57977/500000)⟩⟩, ⟨.polynomial 13, [8, 67, 83, 74, 60], ⟨139, true, (156469/1000000)⟩⟩, ⟨.polynomial 14, [75, 66, 5, 1, 24], ⟨379, true, (86679/500000)⟩⟩]
def state60 : List Endpoint := [⟨379, true, (86679/500000)⟩, ⟨139, true, (156469/1000000)⟩, ⟨579, true, (57977/500000)⟩, ⟨345, true, (35369/250000)⟩, ⟨457, true, (243/1600)⟩, ⟨257, true, (124713/1000000)⟩, ⟨369, true, (34521/200000)⟩, ⟨136, true, (195411/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨379, true, (86679/500000)⟩, ⟨139, true, (156469/1000000)⟩, ⟨579, true, (57977/500000)⟩, ⟨345, true, (35369/250000)⟩, ⟨457, true, (243/1600)⟩, ⟨257, true, (124713/1000000)⟩, ⟨136, true, (195411/1000000)⟩, ⟨236, true, (91283/500000)⟩, ⟨36, true, (39049/200000)⟩, ⟨145, true, (337059/1000000)⟩, ⟨357, true, (348893/1000000)⟩, ⟨135, true, (71141/100000)⟩, ⟨15, true, (391751/1000000)⟩, ⟨35, true, (279623/500000)⟩, ⟨137, true, (269539/1000000)⟩, ⟨237, true, (196303/500000)⟩, ⟨37, true, (420867/1000000)⟩, ⟨27, true, (29953/250000)⟩, ⟨127, true, (104553/500000)⟩, ⟨17, true, (205751/1000000)⟩, ⟨16, true, (12279/40000)⟩, ⟨126, true, (304417/1000000)⟩, ⟨26, true, (114337/1000000)⟩, ⟨456, true, (123977/1000000)⟩, ⟨134, false, (664931/1000000)⟩, ⟨46, true, (21743/200000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨468, true, (119209/1000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 26, 29, 32, 35, 39, 50, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 59, [3, 20, 9, 8, 11, 25, 24], ⟨56, true, (280599/1000000)⟩⟩, ⟨.polynomial 18, [4, 22, 10, 8, 12, 49, 25], ⟨256, true, (51363/200000)⟩⟩, ⟨.polynomial 19, [58, 46, 50, 15, 24, 5, 32], ⟨46, true, (110397/1000000)⟩⟩, ⟨.polynomial 51, [52, 47, 24, 6, 51, 14, 33], ⟨146, true, (5051/25000)⟩⟩, ⟨.polynomial 53, [48, 42, 46, 13, 14, 0, 28], ⟨567, true, (166161/1000000)⟩⟩, ⟨.polynomial 60, [13, 4, 49], ⟨35, true, (142211/250000)⟩⟩, ⟨.polynomial 55, [13, 54, 52], ⟨234, true, (184283/500000)⟩⟩, ⟨.polynomial 26, [14, 5, 51], ⟨235, true, (532381/1000000)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (532381/1000000)⟩, ⟨234, true, (184283/500000)⟩, ⟨35, true, (142211/250000)⟩, ⟨567, true, (166161/1000000)⟩, ⟨146, true, (5051/25000)⟩, ⟨46, true, (110397/1000000)⟩, ⟨256, true, (51363/200000)⟩, ⟨56, true, (280599/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 56, [13, 26, 45], ⟨125, true, (426819/1000000)⟩⟩, ⟨.polynomial 57, [55, 15, 5], ⟨134, true, (490451/1000000)⟩⟩, ⟨.polynomial 61, [20, 24, 47], ⟨135, true, (88929/125000)⟩⟩, ⟨.polynomial 27, [55, 53, 6], ⟨357, true, (352161/1000000)⟩⟩, ⟨.polynomial 28, [41, 12, 14], ⟨357, false, (463677/1000000)⟩⟩, ⟨.polynomial 28, [1, 42, 15], ⟨379, false, (142437/500000)⟩⟩, ⟨.polynomial 29, [18, 52, 51], ⟨145, true, (2703/8000)⟩⟩, ⟨.polynomial 30, [10, 17, 49], ⟨569, true, (75023/200000)⟩⟩]
def state62 : List Endpoint := [⟨569, true, (75023/200000)⟩, ⟨145, true, (2703/8000)⟩, ⟨379, false, (142437/500000)⟩, ⟨357, false, (463677/1000000)⟩, ⟨357, true, (352161/1000000)⟩, ⟨135, true, (88929/125000)⟩, ⟨134, true, (490451/1000000)⟩, ⟨125, true, (426819/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 32, [9], ⟨123, true, (184283/500000)⟩⟩, ⟨.polynomial 33, [29], ⟨13, true, (391751/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨134, false, (5297/8000)⟩⟩, ⟨.polynomial 34, [9], ⟨145, false, (509549/1000000)⟩⟩, ⟨.polynomial 35, [23], ⟨135, false, (214631/250000)⟩⟩, ⟨.polynomial 35, [10], ⟨345, false, (36071/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 59, 41, 75, 19, 45, 18], ⟨467, true, (15943/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [2, 60, 37, 11, 2], ⟨137, false, (413363/1000000)⟩⟩]
def state63 : List Endpoint := [⟨137, false, (413363/1000000)⟩, ⟨467, true, (15943/125000)⟩, ⟨345, false, (36071/125000)⟩, ⟨135, false, (214631/250000)⟩, ⟨145, false, (509549/1000000)⟩, ⟨134, false, (5297/8000)⟩, ⟨13, true, (391751/1000000)⟩, ⟨123, true, (184283/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [3, 61, 38, 12, 27, 9], ⟨457, true, (153919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [12, 20, 67, 69, 82, 80, 42], ⟨26, true, (114557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,3, false⟩, [13, 21, 68, 70, 20, 42], ⟨36, true, (99253/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [14, 22, 69, 71, 19, 42], ⟨236, true, (7421/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [15, 23, 70, 72, 11, 19, 46], ⟨126, true, (77479/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [16, 24, 71, 73, 18, 43], ⟨136, true, (196753/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [17, 25, 72, 74, 73, 30], ⟨369, true, (86983/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [60, 15, 0, 75, 60], ⟨569, false, (486023/1000000)⟩⟩]
def state64 : List Endpoint := [⟨569, false, (486023/1000000)⟩, ⟨369, true, (86983/500000)⟩, ⟨136, true, (196753/1000000)⟩, ⟨126, true, (77479/250000)⟩, ⟨236, true, (7421/40000)⟩, ⟨36, true, (99253/500000)⟩, ⟨26, true, (114557/1000000)⟩, ⟨457, true, (153919/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [61, 34, 32, 20, 14, 44, 84], ⟨17, true, (41557/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [62, 35, 33, 21, 16, 24, 80], ⟨127, true, (3317/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [14, 71, 72, 9, 27, 26, 17], ⟨237, true, (6226/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [15, 72, 73, 10, 13, 16], ⟨347, false, (473099/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [4, 70, 38, 31, 25, 6, 37], ⟨137, true, (272271/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [5, 71, 39, 32, 80, 6], ⟨379, true, (1743/10000)⟩⟩, ⟨.polynomial 62, [11, 37, 82], ⟨35, true, (114421/200000)⟩⟩, ⟨.polynomial 36, [92, 6, 76], ⟨15, true, (78757/200000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (78757/200000)⟩, ⟨35, true, (114421/200000)⟩, ⟨379, true, (1743/10000)⟩, ⟨137, true, (272271/1000000)⟩, ⟨347, false, (473099/1000000)⟩, ⟨237, true, (6226/15625)⟩, ⟨127, true, (3317/15625)⟩, ⟨17, true, (41557/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨15, true, (78757/200000)⟩, ⟨35, true, (114421/200000)⟩, ⟨379, true, (1743/10000)⟩, ⟨137, true, (272271/1000000)⟩, ⟨347, false, (473099/1000000)⟩, ⟨237, true, (6226/15625)⟩, ⟨127, true, (3317/15625)⟩, ⟨569, false, (486023/1000000)⟩, ⟨136, true, (196753/1000000)⟩, ⟨126, true, (77479/250000)⟩, ⟨236, true, (7421/40000)⟩, ⟨26, true, (114557/1000000)⟩, ⟨457, true, (153919/1000000)⟩, ⟨137, false, (413363/1000000)⟩, ⟨467, true, (15943/125000)⟩, ⟨345, false, (36071/125000)⟩, ⟨135, false, (214631/250000)⟩, ⟨134, false, (5297/8000)⟩, ⟨13, true, (391751/1000000)⟩, ⟨123, true, (184283/500000)⟩, ⟨379, false, (142437/500000)⟩, ⟨357, true, (352161/1000000)⟩, ⟨146, true, (5051/25000)⟩, ⟨256, true, (51363/200000)⟩, ⟨579, true, (57977/500000)⟩, ⟨345, true, (35369/250000)⟩, ⟨257, true, (124713/1000000)⟩, ⟨248, true, (305209/1000000)⟩, ⟨468, true, (119209/1000000)⟩, ⟨158, false, (52201539827/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 26, 28, 36, 38, 42, 43, 45, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 58, [10, 23, 44], ⟨235, true, (26767/50000)⟩⟩, ⟨.polynomial 65, [27, 7, 38], ⟨125, true, (430001/1000000)⟩⟩, ⟨.polynomial 66, [48, 10, 24], ⟨134, true, (491793/1000000)⟩⟩, ⟨.polynomial 67, [49, 45, 17], ⟨347, true, (39193/125000)⟩⟩, ⟨.polynomial 0, [25, 7, 41], ⟨135, true, (89679/125000)⟩⟩, ⟨.polynomial 2, [35, 7, 29], ⟨357, false, (92547/200000)⟩⟩, ⟨.polynomial 40, [18, 44, 43], ⟨145, true, (339919/1000000)⟩⟩, ⟨.polynomial 43, [6, 49, 12, 51, 1], ⟨236, true, (93837/500000)⟩⟩]
def state66 : List Endpoint := [⟨236, true, (93837/500000)⟩, ⟨145, true, (339919/1000000)⟩, ⟨357, false, (92547/200000)⟩, ⟨135, true, (89679/125000)⟩, ⟨347, true, (39193/125000)⟩, ⟨134, true, (491793/1000000)⟩, ⟨125, true, (430001/1000000)⟩, ⟨235, true, (26767/50000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [33, 48, 53, 29, 12], ⟨358, true, (76329/500000)⟩⟩, ⟨.polynomial 6, [53, 11, 52, 51, 3], ⟨369, true, (17451/100000)⟩⟩, ⟨.polynomial 69, [7, 49, 55, 3, 25], ⟨148, true, (53609/200000)⟩⟩, ⟨.polynomial 48, [36, 48, 32, 4, 27], ⟨457, true, (77379/500000)⟩⟩, ⟨.polynomial 49, [7, 51, 3, 5, 41], ⟨345, true, (143151/1000000)⟩⟩, ⟨.polynomial 63, [34, 48, 15, 50, 26], ⟨579, true, (23689/200000)⟩⟩, ⟨.polynomial 70, [35, 46, 54, 0, 34], ⟨578, true, (230969/1000000)⟩⟩, ⟨.polynomial 14, [58, 49, 5, 1, 22], ⟨379, true, (43831/250000)⟩⟩]
def state67 : List Endpoint := [⟨379, true, (43831/250000)⟩, ⟨578, true, (230969/1000000)⟩, ⟨579, true, (23689/200000)⟩, ⟨345, true, (143151/1000000)⟩, ⟨457, true, (77379/500000)⟩, ⟨148, true, (53609/200000)⟩, ⟨369, true, (17451/100000)⟩, ⟨358, true, (76329/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 18, [3, 25, 9, 8, 11, 63, 33], ⟨256, true, (264119/1000000)⟩⟩, ⟨.polynomial 19, [71, 61, 64, 18, 28, 4, 48], ⟨46, true, (56141/500000)⟩⟩, ⟨.polynomial 51, [66, 62, 27, 5, 65, 13, 49], ⟨146, true, (204507/1000000)⟩⟩, ⟨.polynomial 53, [63, 57, 61, 12, 40, 0, 36], ⟨567, true, (21197/125000)⟩⟩, ⟨.polynomial 71, [21, 55, 20, 4, 38, 6, 36], ⟨79, true, (196437/1000000)⟩⟩, ⟨.polynomial 72, [20, 56, 19, 5, 40, 7, 37], ⟨279, true, (49163/250000)⟩⟩, ⟨.polynomial 24, [4, 72, 50], ⟨48, true, (324491/1000000)⟩⟩, ⟨.polynomial 73, [75, 2, 9], ⟨59, true, (203941/500000)⟩⟩]
def state68 : List Endpoint := [⟨59, true, (203941/500000)⟩, ⟨48, true, (324491/1000000)⟩, ⟨279, true, (49163/250000)⟩, ⟨79, true, (196437/1000000)⟩, ⟨567, true, (21197/125000)⟩, ⟨146, true, (204507/1000000)⟩, ⟨46, true, (56141/500000)⟩, ⟨256, true, (264119/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨59, true, (203941/500000)⟩, ⟨48, true, (324491/1000000)⟩, ⟨279, true, (49163/250000)⟩, ⟨79, true, (196437/1000000)⟩, ⟨567, true, (21197/125000)⟩, ⟨256, true, (264119/1000000)⟩, ⟨379, true, (43831/250000)⟩, ⟨578, true, (230969/1000000)⟩, ⟨579, true, (23689/200000)⟩, ⟨345, true, (143151/1000000)⟩, ⟨457, true, (77379/500000)⟩, ⟨148, true, (53609/200000)⟩, ⟨369, true, (17451/100000)⟩, ⟨236, true, (93837/500000)⟩, ⟨135, true, (89679/125000)⟩, ⟨347, true, (39193/125000)⟩, ⟨15, true, (78757/200000)⟩, ⟨137, true, (272271/1000000)⟩, ⟨237, true, (6226/15625)⟩, ⟨248, true, (305209/1000000)⟩, ⟨468, true, (119209/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 24, 27, 29, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 79] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 55, [13, 36, 35], ⟨234, true, (186837/500000)⟩⟩, ⟨.polynomial 26, [14, 6, 34], ⟨235, true, (544793/1000000)⟩⟩, ⟨.polynomial 27, [35, 33, 6], ⟨357, true, (44447/125000)⟩⟩, ⟨.polynomial 28, [24, 9, 11], ⟨357, false, (22961/50000)⟩⟩, ⟨.polynomial 74, [34, 16, 27], ⟨389, true, (36051/100000)⟩⟩, ⟨.polynomial 29, [15, 33, 32], ⟨145, true, (170379/500000)⟩⟩, ⟨.polynomial 30, [10, 14, 30], ⟨569, true, (381021/1000000)⟩⟩, ⟨.polynomial 75, [14, 15, 29], ⟨589, true, (221207/500000)⟩⟩]
def state69 : List Endpoint := [⟨589, true, (221207/500000)⟩, ⟨569, true, (381021/1000000)⟩, ⟨145, true, (170379/500000)⟩, ⟨389, true, (36051/100000)⟩, ⟨357, false, (22961/50000)⟩, ⟨357, true, (44447/125000)⟩, ⟨235, true, (544793/1000000)⟩, ⟨234, true, (186837/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 33, [24], ⟨13, true, (78757/200000)⟩⟩, ⟨.polynomial 34, [3], ⟨134, false, (329621/500000)⟩⟩, ⟨.polynomial 35, [19], ⟨135, false, (856849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [7, 15, 42, 44, 9, 29], ⟨236, true, (7641/40000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [8, 16, 43, 45, 26, 29], ⟨136, true, (200431/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [9, 17, 44, 46, 45, 19], ⟨369, true, (176053/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [35, 7, 0, 47, 5, 30, 52], ⟨16, true, (157763/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [36, 23, 21, 12, 6, 31, 53], ⟨17, true, (210347/1000000)⟩⟩]
def state70 : List Endpoint := [⟨17, true, (210347/1000000)⟩, ⟨16, true, (157763/500000)⟩, ⟨369, true, (176053/1000000)⟩, ⟨136, true, (200431/1000000)⟩, ⟨236, true, (7641/40000)⟩, ⟨135, false, (856849/1000000)⟩, ⟨134, false, (329621/500000)⟩, ⟨13, true, (78757/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-78757/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-324491/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-203941/500000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-186837/500000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-544793/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((329621/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-53609/200000),[])]
def factor11 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-221207/500000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((329621/500000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-7641/40000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-119209/1000000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-381021/1000000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-157763/500000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-200431/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-23689/200000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-210347/1000000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-39193/125000),[])]
def factor23 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-176053/1000000),[])]
def factor25 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-44447/125000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((22961/50000),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-196437/1000000),[])]
def factor32 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-49163/250000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (3,8,5,9) [6, 7] false
end CoordinateRelation40
def factor40 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (1,[4, 13]), (-1,[2, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (5697769/4000000)
end CoordinateRelation42
def factor42 : Polynomial := [((856849/1000000),[2, 11]), ((-2270373/4000000),[5, 10]), ((2270373/4000000),[2, 5]), ((-5697769/4000000),[4, 11]), ((5697769/4000000),[10]), ((-5697769/4000000),[2])]
def factor43 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-36051/100000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (78757/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((78757/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (324491/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((324491/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (203941/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((203941/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (186837/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((186837/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (544793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((544793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (329621/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((329621/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨148, true, (53609/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((53609/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (221207/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((221207/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (170379/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((170379/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (7641/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((7641/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (381021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((381021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (157763/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((157763/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (200431/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((200431/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (23689/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((23689/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (210347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((210347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (39193/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((39193/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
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
  · have he := hb (⟨369, true, (176053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((176053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (44447/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((44447/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (22961/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((22961/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (196437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((196437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (49163/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((49163/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (5837/10000) (5697769/4000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (5837/10000) (170379/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (170379/500000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (856849/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((856849/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (36051/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((36051/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32809/250000),(359391/1000000)), ((126057/1000000),(142631/500000)), ((99211/125000),(830983/1000000)), ((582251/1000000),(340859/500000)), ((99211/125000),(833397/1000000)), ((640839/1000000),(434497/500000)), ((586097/1000000),(156699/200000)), ((253689/1000000),(102379/250000)), ((320157/1000000),(520919/1000000)), ((134271/200000),(842701/1000000)), ((969897/1000000),1), ((65739/500000),(46189/200000)), ((126057/1000000),(36499/200000)), ((750701/1000000),1)]

def box0 : Box := [((31/251),(213611/500000)), ((31/251),(225083/500000)), ((529671/1000000),(220/251)), ((111999/250000),(220/251)), ((294431/500000),(220/251)), ((286389/500000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((702049/1000000),1), ((31/251),(138001/250000)), ((31/251),(205569/500000)), ((44523/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(213611/500000)⟩, ⟨0,5,true,(286389/500000)⟩, ⟨1,3,true,(111999/250000)⟩, ⟨1,11,false,(138001/250000)⟩, ⟨2,4,true,(294431/500000)⟩, ⟨2,12,false,(205569/500000)⟩, ⟨2,13,true,(44523/62500)⟩, ⟨3,1,false,(225083/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(213611/500000)), ((31/251),(165851/500000)), ((334149/500000),(220/251)), ((248127/500000),(351079/500000)), ((99211/125000),(220/251)), ((286389/500000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((410571/500000),1), ((31/251),(528279/1000000)), ((31/251),(205569/500000)), ((44523/62500),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(274917/500000)⟩, ⟨3,3,true,(248127/500000)⟩, ⟨4,1,false,(165851/500000)⟩, ⟨4,2,true,(334149/500000)⟩, ⟨5,11,false,(528279/1000000)⟩, ⟨6,10,true,(410571/500000)⟩, ⟨7,3,false,(351079/500000)⟩, ⟨8,4,true,(99211/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(213611/500000)), ((31/251),(165851/500000)), ((334149/500000),(220/251)), ((248127/500000),(340859/500000)), ((99211/125000),(220/251)), ((286389/500000),(220/251)), ((297649/1000000),(157289/200000)), ((253689/1000000),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((410571/500000),1), ((31/251),(229817/500000)), ((31/251),(36499/200000)), ((369541/500000),1)]
def cutGroup2 : List Cut := [⟨8,12,false,(36499/200000)⟩, ⟨9,11,false,(509593/1000000)⟩, ⟨10,11,false,(93059/200000)⟩, ⟨11,11,false,(229817/500000)⟩, ⟨12,3,false,(340859/500000)⟩, ⟨13,13,true,(369541/500000)⟩, ⟨14,7,true,(253689/1000000)⟩, ⟨15,6,false,(157289/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(213611/500000)), ((31/251),(165851/500000)), ((334149/500000),(220/251)), ((248127/500000),(340859/500000)), ((99211/125000),(220/251)), ((286389/500000),(220/251)), ((6093/12500),(157289/200000)), ((253689/1000000),(123497/250000)), ((279349/1000000),(309199/500000)), ((34259/62500),(842701/1000000)), ((410571/500000),1), ((31/251),(229817/500000)), ((31/251),(36499/200000)), ((369541/500000),1)]
def cutGroup3 : List Cut := [⟨16,7,false,(123497/250000)⟩, ⟨17,6,true,(419031/1000000)⟩, ⟨18,6,true,(441857/1000000)⟩, ⟨19,9,false,(842701/1000000)⟩, ⟨20,8,true,(103581/500000)⟩, ⟨21,8,true,(279349/1000000)⟩, ⟨22,8,false,(309199/500000)⟩, ⟨23,6,true,(6093/12500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(213611/500000)), ((31/251),(165851/500000)), ((334149/500000),(220/251)), ((248127/500000),(340859/500000)), ((99211/125000),(220/251)), ((286389/500000),(220/251)), ((586097/1000000),(156699/200000)), ((253689/1000000),(102379/250000)), ((143313/500000),(520919/1000000)), ((123691/200000),(842701/1000000)), ((410571/500000),1), ((31/251),(229817/500000)), ((31/251),(36499/200000)), ((369541/500000),1)]
def cutGroup4 : List Cut := [⟨24,6,true,(271187/500000)⟩, ⟨25,9,true,(123691/200000)⟩, ⟨26,8,false,(613091/1000000)⟩, ⟨27,6,true,(586097/1000000)⟩, ⟨27,7,false,(102379/250000)⟩, ⟨28,6,false,(156699/200000)⟩, ⟨29,8,false,(520919/1000000)⟩, ⟨30,8,true,(143313/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(213611/500000)), ((31/251),(165851/500000)), ((99211/125000),(833397/1000000)), ((574279/1000000),(340859/500000)), ((99211/125000),(833397/1000000)), ((286389/500000),(434497/500000)), ((586097/1000000),(156699/200000)), ((253689/1000000),(102379/250000)), ((320157/1000000),(520919/1000000)), ((123691/200000),(842701/1000000)), ((410571/500000),1), ((31/251),(46189/200000)), ((31/251),(36499/200000)), ((369541/500000),1)]
def cutGroup5 : List Cut := [⟨31,8,true,(293859/1000000)⟩, ⟨32,8,true,(320157/1000000)⟩, ⟨33,2,true,(99211/125000)⟩, ⟨34,2,false,(833397/1000000)⟩, ⟨34,3,true,(574279/1000000)⟩, ⟨34,11,false,(46189/200000)⟩, ⟨35,4,false,(833397/1000000)⟩, ⟨36,5,false,(434497/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(359391/1000000)), ((499/4000),(311187/1000000)), ((99211/125000),(833397/1000000)), ((574279/1000000),(340859/500000)), ((99211/125000),(833397/1000000)), ((158277/250000),(434497/500000)), ((586097/1000000),(156699/200000)), ((253689/1000000),(102379/250000)), ((320157/1000000),(520919/1000000)), ((134271/200000),(842701/1000000)), ((422963/500000),1), ((31/251),(46189/200000)), ((499/4000),(36499/200000)), ((369541/500000),1)]
def cutGroup6 : List Cut := [⟨37,0,false,(359391/1000000)⟩, ⟨37,5,true,(158277/250000)⟩, ⟨37,12,true,(499/4000)⟩, ⟨38,1,true,(499/4000)⟩, ⟨39,1,false,(311187/1000000)⟩, ⟨40,10,true,(166789/200000)⟩, ⟨41,9,true,(134271/200000)⟩, ⟨42,10,true,(422963/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((32809/250000),(359391/1000000)), ((126057/1000000),(142631/500000)), ((99211/125000),(830983/1000000)), ((574279/1000000),(340859/500000)), ((99211/125000),(833397/1000000)), ((640839/1000000),(434497/500000)), ((586097/1000000),(156699/200000)), ((253689/1000000),(102379/250000)), ((320157/1000000),(520919/1000000)), ((134271/200000),(842701/1000000)), ((422963/500000),1), ((65739/500000),(46189/200000)), ((126057/1000000),(36499/200000)), ((750701/1000000),1)]
def cutGroup7 : List Cut := [⟨43,0,true,(32809/250000)⟩, ⟨44,1,true,(126057/1000000)⟩, ⟨2,13,true,(750701/1000000)⟩, ⟨45,5,true,(640839/1000000)⟩, ⟨45,12,true,(126057/1000000)⟩, ⟨46,11,true,(65739/500000)⟩, ⟨3,1,false,(142631/500000)⟩, ⟨6,2,false,(830983/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨6,3,true,(582251/1000000)⟩, ⟨6,10,true,(969897/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor47.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor47 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  exact coordinate_false p hbox hs hstate70


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmmp
