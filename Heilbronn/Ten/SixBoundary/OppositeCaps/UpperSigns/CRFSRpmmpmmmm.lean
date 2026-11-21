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

/-! The scalar contradiction of the CR/FS route Rpmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmmm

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,2,5) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (6,2,5) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩]) ht6 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (52201539827/63001000000)⟩, ⟨459, false, (1303578679/2761000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (2828278498219/5500000000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨39, true, (10825938800473/62750000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (52201539827/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52201539827/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1303578679/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1303578679/2761000000))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109226423/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109226423/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (10825938800473/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-10825938800473/62750000000000))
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,3,4,5,9⟩
def clause : Clause := [[(-1,[346, 569]), (-1,[356, 469]), (1,[369, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 4 5 6 8 9
def clause : Clause := [[(1,[568, 349]), (-1,[689, 345]), (-1,[589, 346]), (-1,[569, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (1857769/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [[(1,[345, 369]), (-1,[346, 359]), (-1,[349, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 5 4 6 8 9
def clause : Clause := [[(-1,[468, 359]), (-1,[689, 345]), (-1,[489, 356]), (1,[469, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(-1,[135, 679]), (1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(1,[135, 67]), (-1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 8 3 4 5 7
def clause : Clause := [[(-1,[345, 678]), (-1,[457, 368]), (-1,[357, 468]), (1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C87

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.1
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.2
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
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
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 72, 38], ⟨17, false, (47399/100000)⟩⟩, ⟨.polynomial 1, [9, 55, 52], ⟨456, false, (284329/1000000)⟩⟩, ⟨.polynomial 2, [82, 75, 80, 78, 27], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [83, 59, 79, 68, 27], ⟨235, true, (210237/1000000)⟩⟩, ⟨.polynomial 4, [84, 54, 80, 68, 17], ⟨38, true, (99877/1000000)⟩⟩, ⟨.polynomial 5, [82, 56, 81, 59, 13], ⟨36, true, (16067/100000)⟩⟩, ⟨.polynomial 6, [71, 57, 2, 60, 14], ⟨236, true, (48369/500000)⟩⟩, ⟨.polynomial 7, [62, 58, 61, 59, 15], ⟨136, true, (9539/50000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (9539/50000)⟩, ⟨236, true, (48369/500000)⟩, ⟨36, true, (16067/100000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨235, true, (210237/1000000)⟩, ⟨13, true, (54497/500000)⟩, ⟨456, false, (284329/1000000)⟩, ⟨17, false, (47399/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 53, 81, 64, 14], ⟨45, true, (257411/1000000)⟩⟩, ⟨.polynomial 9, [85, 47, 81, 61, 28], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 10, [86, 46, 81, 61, 14], ⟨56, true, (115357/500000)⟩⟩, ⟨.polynomial 11, [89, 56, 84, 74, 22], ⟨14, true, (18427/100000)⟩⟩, ⟨.polynomial 12, [67, 50, 64, 53, 14], ⟨137, true, (7943/50000)⟩⟩, ⟨.polynomial 13, [67, 49, 64, 52, 11], ⟨369, true, (4867/40000)⟩⟩, ⟨.polynomial 14, [41, 70, 47, 68, 50, 67, 21], ⟨568, true, (471/5000)⟩⟩, ⟨.polynomial 15, [44, 91, 82, 66, 83, 5, 20], ⟨67, true, (94709/500000)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (94709/500000)⟩, ⟨568, true, (471/5000)⟩, ⟨369, true, (4867/40000)⟩, ⟨137, true, (7943/50000)⟩, ⟨14, true, (18427/100000)⟩, ⟨56, true, (115357/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (257411/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 65, 43, 92, 82, 67, 21], ⟨69, true, (215069/1000000)⟩⟩, ⟨.polynomial 17, [43, 69, 47, 7, 48, 67, 21], ⟨178, true, (118313/1000000)⟩⟩, ⟨.polynomial 18, [98, 62, 94, 80, 97, 72, 31], ⟨46, true, (49177/500000)⟩⟩, ⟨.polynomial 19, [66, 56, 45, 71, 65, 57, 19], ⟨379, true, (763/6250)⟩⟩, ⟨.polynomial 20, [11, 47, 62, 3, 94, 56, 38], ⟨469, true, (138941/1000000)⟩⟩, ⟨.polynomial 21, [97, 52, 94, 1, 18, 55, 27], ⟨79, true, (1666/15625)⟩⟩, ⟨.polynomial 22, [16, 3, 76], ⟨34, true, (44003/125000)⟩⟩, ⟨.polynomial 23, [4, 91, 63], ⟨48, true, (142177/500000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (142177/500000)⟩, ⟨34, true, (44003/125000)⟩, ⟨79, true, (1666/15625)⟩, ⟨469, true, (138941/1000000)⟩, ⟨379, true, (763/6250)⟩, ⟨46, true, (49177/500000)⟩, ⟨178, true, (118313/1000000)⟩, ⟨69, true, (215069/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 92, 9], ⟨58, true, (208957/500000)⟩⟩, ⟨.polynomial 25, [97, 3, 59], ⟨59, true, (18289/62500)⟩⟩, ⟨.polynomial 26, [10, 94, 55], ⟨78, true, (187709/500000)⟩⟩, ⟨.polynomial 27, [95, 10, 54], ⟨89, true, (401069/1000000)⟩⟩, ⟨.polynomial 28, [21, 90, 82], ⟨234, true, (141369/500000)⟩⟩, ⟨.polynomial 29, [83, 15, 8], ⟨349, true, (22101/62500)⟩⟩, ⟨.polynomial 30, [81, 78, 15], ⟨358, true, (1401/5000)⟩⟩, ⟨.polynomial 31, [21, 11, 65], ⟨359, true, (364353/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (364353/1000000)⟩, ⟨358, true, (1401/5000)⟩, ⟨349, true, (22101/62500)⟩, ⟨234, true, (141369/500000)⟩, ⟨89, true, (401069/1000000)⟩, ⟨78, true, (187709/500000)⟩, ⟨59, true, (18289/62500)⟩, ⟨58, true, (208957/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [70, 67, 14], ⟨158, true, (304313/1000000)⟩⟩, ⟨.polynomial 33, [69, 34], ⟨469, true, (75117/500000)⟩⟩, ⟨.polynomial 34, [5], ⟨123, true, (141369/500000)⟩⟩, ⟨.polynomial 35, [108], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 36, [81], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 37, [93], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [59, 78, 106, 19, 118, 9, 102], ⟨236, true, (58217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [58, 77, 109, 111, 57, 55], ⟨78, false, (735583/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, false, (735583/1000000)⟩, ⟨236, true, (58217/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (141369/500000)⟩, ⟨469, true, (75117/500000)⟩, ⟨158, true, (304313/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, false, (735583/1000000)⟩, ⟨236, true, (58217/500000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (141369/500000)⟩, ⟨469, true, (75117/500000)⟩, ⟨158, true, (304313/1000000)⟩, ⟨359, true, (364353/1000000)⟩, ⟨358, true, (1401/5000)⟩, ⟨349, true, (22101/62500)⟩, ⟨89, true, (401069/1000000)⟩, ⟨78, true, (187709/500000)⟩, ⟨59, true, (18289/62500)⟩, ⟨58, true, (208957/500000)⟩, ⟨48, true, (142177/500000)⟩, ⟨34, true, (44003/125000)⟩, ⟨46, true, (49177/500000)⟩, ⟨178, true, (118313/1000000)⟩, ⟨67, true, (94709/500000)⟩, ⟨568, true, (471/5000)⟩, ⟨137, true, (7943/50000)⟩, ⟨14, true, (18427/100000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (257411/1000000)⟩, ⟨136, true, (9539/50000)⟩, ⟨36, true, (16067/100000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨459, false, (1303578679/2761000000)⟩, ⟨145, false, (141773577/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨129, false, (2828278498219/5500000000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (83139275364293/251000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨39, true, (10825938800473/62750000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 24, 25, 27, 28, 30, 31, 32, 34, 35, 39, 41, 42, 43, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68, 69, 71, 72, 74, 77, 78, 80, 81, 82, 83, 85, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 108, 109, 110, 112, 113, 115, 116, 118, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [45, 57, 80, 81, 43, 79], ⟨79, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [46, 58, 81, 82, 5, 3], ⟨137, false, (119623/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [47, 59, 82, 83, 28, 66, 27], ⟨367, true, (116313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [48, 60, 83, 84, 17, 10], ⟨578, true, (101769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [4, 56, 82, 23, 28, 65, 64], ⟨456, true, (56893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [45, 72, 80, 6, 91, 89, 29], ⟨56, true, (238607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 73, 81, 7, 79, 71, 68], ⟨156, true, (160841/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 74, 82, 8, 79, 30, 68], ⟨567, true, (100929/1000000)⟩⟩]
def state5 : List Endpoint := [⟨567, true, (100929/1000000)⟩, ⟨156, true, (160841/500000)⟩, ⟨56, true, (238607/1000000)⟩, ⟨456, true, (56893/500000)⟩, ⟨578, true, (101769/1000000)⟩, ⟨367, true, (116313/1000000)⟩, ⟨137, false, (119623/250000)⟩, ⟨79, false, (92177/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [43, 3, 72, 75, 24, 92], ⟨36, true, (174341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [44, 4, 73, 76, 13, 31, 91], ⟨16, true, (225919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [45, 5, 74, 77, 15, 86, 83], ⟨126, true, (81911/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [46, 6, 75, 78, 21, 19], ⟨369, true, (70983/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [47, 7, 76, 79, 14, 42], ⟨156, false, (109511/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [48, 8, 77, 80, 45, 42], ⟨569, false, (137141/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [16, 71, 35, 37, 41, 58, 56], ⟨78, false, (144997/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [17, 72, 36, 38, 48, 46], ⟨378, false, (276299/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, false, (276299/500000)⟩, ⟨78, false, (144997/200000)⟩, ⟨569, false, (137141/250000)⟩, ⟨156, false, (109511/200000)⟩, ⟨369, true, (70983/500000)⟩, ⟨126, true, (81911/250000)⟩, ⟨16, true, (225919/1000000)⟩, ⟨36, true, (174341/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [18, 73, 37, 39, 85, 78], ⟨457, true, (3/32)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [50, 37, 80, 81, 100, 30, 28], ⟨69, true, (241463/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [2, 70, 81, 15, 87, 1, 78], ⟨456, true, (124429/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [5, 70, 74, 11, 101, 9, 98], ⟨17, true, (147067/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [6, 71, 75, 12, 93, 9, 91], ⟨127, true, (10823/62500)⟩⟩, ⟨.polynomial 38, [25, 62], ⟨39, true, (56869/250000)⟩⟩, ⟨.polynomial 39, [27, 58], ⟨239, true, (20413/100000)⟩⟩, ⟨.polynomial 40, [14, 40, 90], ⟨34, true, (73139/200000)⟩⟩]
def state7 : List Endpoint := [⟨34, true, (73139/200000)⟩, ⟨239, true, (20413/100000)⟩, ⟨39, true, (56869/250000)⟩, ⟨127, true, (10823/62500)⟩, ⟨17, true, (147067/1000000)⟩, ⟨456, true, (124429/1000000)⟩, ⟨69, true, (241463/1000000)⟩, ⟨457, true, (3/32)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [105, 4, 81], ⟨15, true, (333067/1000000)⟩⟩, ⟨.polynomial 41, [19, 103, 45], ⟨58, true, (425807/1000000)⟩⟩, ⟨.polynomial 42, [104, 8, 76], ⟨89, true, (427463/1000000)⟩⟩, ⟨.polynomial 43, [28, 102, 94], ⟨234, true, (151217/500000)⟩⟩, ⟨.polynomial 44, [100, 7, 85], ⟨125, true, (5612/15625)⟩⟩, ⟨.polynomial 1, [96, 93, 10], ⟨345, true, (310429/1000000)⟩⟩, ⟨.polynomial 45, [97, 18, 36], ⟨349, true, (963/2500)⟩⟩, ⟨.polynomial 46, [14, 90, 88], ⟨145, true, (1119/4000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (1119/4000)⟩, ⟨349, true, (963/2500)⟩, ⟨345, true, (310429/1000000)⟩, ⟨125, true, (5612/15625)⟩, ⟨234, true, (151217/500000)⟩, ⟨89, true, (427463/1000000)⟩, ⟨58, true, (425807/1000000)⟩, ⟨15, true, (333067/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨145, true, (1119/4000)⟩, ⟨349, true, (963/2500)⟩, ⟨345, true, (310429/1000000)⟩, ⟨125, true, (5612/15625)⟩, ⟨234, true, (151217/500000)⟩, ⟨89, true, (427463/1000000)⟩, ⟨58, true, (425807/1000000)⟩, ⟨15, true, (333067/1000000)⟩, ⟨34, true, (73139/200000)⟩, ⟨239, true, (20413/100000)⟩, ⟨39, true, (56869/250000)⟩, ⟨17, true, (147067/1000000)⟩, ⟨456, true, (124429/1000000)⟩, ⟨78, false, (144997/200000)⟩, ⟨569, false, (137141/250000)⟩, ⟨156, false, (109511/200000)⟩, ⟨126, true, (81911/250000)⟩, ⟨567, true, (100929/1000000)⟩, ⟨156, true, (160841/500000)⟩, ⟨578, true, (101769/1000000)⟩, ⟨367, true, (116313/1000000)⟩, ⟨137, false, (119623/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (141369/500000)⟩, ⟨359, true, (364353/1000000)⟩, ⟨358, true, (1401/5000)⟩, ⟨78, true, (187709/500000)⟩, ⟨48, true, (142177/500000)⟩, ⟨178, true, (118313/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (9539/50000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109226423/251000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 17, 18, 19, 21, 24, 25, 28, 29, 30, 31, 34, 35, 36, 37, 40, 41, 44, 47, 50, 55, 57, 60, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [59, 19, 31], ⟨158, true, (156541/500000)⟩⟩, ⟨.polynomial 48, [18, 58, 54], ⟨569, true, (286929/1000000)⟩⟩, ⟨.polynomial 49, [21, 59, 53], ⟨589, true, (287769/1000000)⟩⟩, ⟨.polynomial 4, [85, 31, 82, 78, 44], ⟨38, true, (4001/40000)⟩⟩, ⟨.polynomial 5, [12, 68, 83, 71, 42], ⟨36, true, (44261/250000)⟩⟩, ⟨.polynomial 50, [9, 70, 31, 7, 29], ⟨235, true, (42989/125000)⟩⟩, ⟨.polynomial 6, [10, 70, 0, 73, 44], ⟨236, true, (31951/250000)⟩⟩, ⟨.polynomial 51, [74, 34, 8, 71, 45], ⟨369, true, (37053/250000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (37053/250000)⟩, ⟨236, true, (31951/250000)⟩, ⟨235, true, (42989/125000)⟩, ⟨36, true, (44261/250000)⟩, ⟨38, true, (4001/40000)⟩, ⟨589, true, (287769/1000000)⟩, ⟨569, true, (286929/1000000)⟩, ⟨158, true, (156541/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [87, 8, 15, 10, 31], ⟨45, true, (87229/250000)⟩⟩, ⟨.polynomial 52, [88, 27, 16, 73, 32], ⟨56, true, (279279/1000000)⟩⟩, ⟨.polynomial 53, [88, 9, 16, 69, 57], ⟨578, true, (104117/1000000)⟩⟩, ⟨.polynomial 54, [13, 70, 43, 11, 34], ⟨457, true, (97959/1000000)⟩⟩, ⟨.polynomial 55, [37, 12, 19, 80, 35], ⟨14, true, (309277/1000000)⟩⟩, ⟨.polynomial 56, [38, 71, 90, 78, 60], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 57, [82, 69, 0, 75, 35], ⟨149, true, (53363/500000)⟩⟩, ⟨.polynomial 58, [45, 12, 20, 77, 61], ⟨489, true, (69357/500000)⟩⟩]
def state10 : List Endpoint := [⟨489, true, (69357/500000)⟩, ⟨149, true, (53363/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (309277/1000000)⟩, ⟨457, true, (97959/1000000)⟩, ⟨578, true, (104117/1000000)⟩, ⟨56, true, (279279/1000000)⟩, ⟨45, true, (87229/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [93, 67, 21, 71, 38], ⟨189, true, (105021/1000000)⟩⟩, ⟨.polynomial 60, [68, 24, 0, 95, 72, 23, 62], ⟨178, true, (30433/250000)⟩⟩, ⟨.polynomial 61, [20, 34, 18, 11, 83, 91, 42], ⟨256, true, (258977/1000000)⟩⟩, ⟨.polynomial 14, [71, 21, 16, 86, 17, 85, 56], ⟨568, true, (99617/1000000)⟩⟩, ⟨.polynomial 15, [74, 99, 49, 84, 96, 52, 56], ⟨67, true, (208483/1000000)⟩⟩, ⟨.polynomial 16, [97, 48, 73, 100, 26, 85, 57], ⟨69, true, (130651/500000)⟩⟩, ⟨.polynomial 62, [82, 49, 74, 24, 6, 86, 58], ⟨469, true, (32171/200000)⟩⟩, ⟨.polynomial 18, [105, 35, 102, 96, 104, 90, 64], ⟨46, true, (25559/250000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (25559/250000)⟩, ⟨469, true, (32171/200000)⟩, ⟨69, true, (130651/500000)⟩, ⟨67, true, (208483/1000000)⟩, ⟨568, true, (99617/1000000)⟩, ⟨256, true, (258977/1000000)⟩, ⟨178, true, (30433/250000)⟩, ⟨189, true, (105021/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [89, 97, 27, 91, 50, 36, 65], ⟨146, true, (313/2000)⟩⟩, ⟨.polynomial 64, [45, 83, 78, 90, 17, 84, 40], ⟨379, true, (13489/100000)⟩⟩, ⟨.polynomial 65, [34, 85, 28, 37, 105, 87, 76], ⟨137, true, (46711/250000)⟩⟩, ⟨.polynomial 66, [21, 83, 30, 19, 53, 25, 50], ⟨269, true, (23071/100000)⟩⟩, ⟨.polynomial 21, [107, 83, 35, 2, 53, 85, 51], ⟨79, true, (166621/1000000)⟩⟩, ⟨.polynomial 67, [32, 82, 45, 86, 10, 84, 44], ⟨279, true, (80319/500000)⟩⟩, ⟨.polynomial 68, [95, 83, 63, 87, 94, 85, 45], ⟨379, true, (138161/1000000)⟩⟩, ⟨.polynomial 22, [26, 7, 98], ⟨34, true, (9307/25000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (9307/25000)⟩, ⟨379, true, (138161/1000000)⟩, ⟨279, true, (80319/500000)⟩, ⟨79, true, (166621/1000000)⟩, ⟨269, true, (23071/100000)⟩, ⟨137, true, (46711/250000)⟩, ⟨379, true, (13489/100000)⟩, ⟨146, true, (313/2000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨34, true, (9307/25000)⟩, ⟨379, true, (138161/1000000)⟩, ⟨279, true, (80319/500000)⟩, ⟨79, true, (166621/1000000)⟩, ⟨269, true, (23071/100000)⟩, ⟨137, true, (46711/250000)⟩, ⟨146, true, (313/2000)⟩, ⟨46, true, (25559/250000)⟩, ⟨469, true, (32171/200000)⟩, ⟨69, true, (130651/500000)⟩, ⟨67, true, (208483/1000000)⟩, ⟨568, true, (99617/1000000)⟩, ⟨178, true, (30433/250000)⟩, ⟨149, true, (53363/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (309277/1000000)⟩, ⟨457, true, (97959/1000000)⟩, ⟨578, true, (104117/1000000)⟩, ⟨56, true, (279279/1000000)⟩, ⟨45, true, (87229/250000)⟩, ⟨369, true, (37053/250000)⟩, ⟨236, true, (31951/250000)⟩, ⟨235, true, (42989/125000)⟩, ⟨36, true, (44261/250000)⟩, ⟨38, true, (4001/40000)⟩, ⟨345, true, (310429/1000000)⟩, ⟨125, true, (5612/15625)⟩, ⟨15, true, (333067/1000000)⟩, ⟨239, true, (20413/100000)⟩, ⟨39, true, (56869/250000)⟩, ⟨17, true, (147067/1000000)⟩, ⟨78, false, (144997/200000)⟩, ⟨569, false, (137141/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (9539/50000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 34, 35, 39, 41, 42, 43, 45, 46, 54, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [18, 76, 11], ⟨58, true, (58987/125000)⟩⟩, ⟨.polynomial 25, [79, 4, 59], ⟨59, true, (352621/1000000)⟩⟩, ⟨.polynomial 27, [78, 11, 56], ⟨89, true, (223651/500000)⟩⟩, ⟨.polynomial 28, [24, 76, 71], ⟨234, true, (78451/250000)⟩⟩, ⟨.polynomial 69, [75, 6, 62], ⟨259, true, (173319/500000)⟩⟩, ⟨.polynomial 70, [74, 9, 59], ⟨289, true, (41671/100000)⟩⟩, ⟨.polynomial 71, [74, 41, 12], ⟨134, true, (11007/25000)⟩⟩, ⟨.polynomial 29, [75, 27, 15], ⟨349, true, (402067/1000000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (402067/1000000)⟩, ⟨134, true, (11007/25000)⟩, ⟨289, true, (41671/100000)⟩, ⟨259, true, (173319/500000)⟩, ⟨234, true, (78451/250000)⟩, ⟨89, true, (223651/500000)⟩, ⟨59, true, (352621/1000000)⟩, ⟨58, true, (58987/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [73, 72, 19], ⟨358, true, (285617/1000000)⟩⟩, ⟨.polynomial 31, [43, 10, 67], ⟨359, true, (190217/500000)⟩⟩, ⟨.polynomial 72, [26, 72, 70], ⟨145, true, (283959/1000000)⟩⟩, ⟨.polynomial 32, [71, 28, 23], ⟨158, true, (318849/1000000)⟩⟩, ⟨.polynomial 34, [8], ⟨123, true, (78451/250000)⟩⟩, ⟨.polynomial 35, [40], ⟨13, true, (333067/1000000)⟩⟩, ⟨.polynomial 36, [3], ⟨134, false, (716041/1000000)⟩⟩, ⟨.polynomial 36, [8], ⟨145, false, (13993/25000)⟩⟩]
def state14 : List Endpoint := [⟨145, false, (13993/25000)⟩, ⟨134, false, (716041/1000000)⟩, ⟨13, true, (333067/1000000)⟩, ⟨123, true, (78451/250000)⟩, ⟨158, true, (318849/1000000)⟩, ⟨145, true, (283959/1000000)⟩, ⟨359, true, (190217/500000)⟩, ⟨358, true, (285617/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [41], ⟨135, false, (689571/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [66, 77, 47, 95, 40, 82, 52], ⟨367, true, (118621/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [67, 78, 48, 96, 17, 6], ⟨578, true, (1741/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [50, 75, 95, 29, 38, 35, 82], ⟨456, true, (1976/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [64, 88, 93, 41, 46, 86, 9], ⟨156, true, (16459/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 89, 94, 42, 92, 55, 37], ⟨567, true, (101889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [62, 2, 87, 90, 22, 101], ⟨36, true, (89173/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [63, 3, 88, 91, 9, 38, 50], ⟨16, true, (320377/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (320377/1000000)⟩, ⟨36, true, (89173/500000)⟩, ⟨567, true, (101889/1000000)⟩, ⟨156, true, (16459/50000)⟩, ⟨456, true, (1976/15625)⟩, ⟨578, true, (1741/15625)⟩, ⟨367, true, (118621/1000000)⟩, ⟨135, false, (689571/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [64, 4, 89, 92, 20, 46], ⟨236, true, (32513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [65, 5, 90, 93, 12, 99, 51], ⟨126, true, (87987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [66, 6, 91, 94, 19, 92], ⟨136, true, (11987/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [67, 7, 92, 95, 19, 17], ⟨369, true, (77363/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [68, 8, 93, 96, 11, 12], ⟨156, false, (65943/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [69, 9, 94, 97, 43, 42, 88], ⟨169, true, (101347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [13, 90, 35, 64, 54, 78, 76], ⟨78, false, (718059/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [14, 91, 36, 65, 69, 68], ⟨378, false, (537421/1000000)⟩⟩]
def state16 : List Endpoint := [⟨378, false, (537421/1000000)⟩, ⟨78, false, (718059/1000000)⟩, ⟨169, true, (101347/1000000)⟩, ⟨156, false, (65943/125000)⟩, ⟨369, true, (77363/500000)⟩, ⟨136, true, (11987/62500)⟩, ⟨126, true, (87987/250000)⟩, ⟨236, true, (32513/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [15, 92, 37, 66, 57, 21], ⟨457, true, (20667/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [71, 44, 97, 98, 62, 31, 30], ⟨69, true, (36961/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [72, 45, 98, 99, 62, 29, 28], ⟨269, true, (137171/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [3, 91, 99, 17, 60, 2, 98], ⟨456, true, (66207/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 96, 98, 3, 36, 115, 22], ⟨37, true, (372249/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [69, 92, 95, 15, 64, 13, 114], ⟨17, true, (172247/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [70, 93, 96, 16, 64, 12, 108], ⟨127, true, (22753/125000)⟩⟩, ⟨.polynomial 38, [25, 84], ⟨39, true, (135779/500000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (135779/500000)⟩, ⟨127, true, (22753/125000)⟩, ⟨17, true, (172247/1000000)⟩, ⟨37, true, (372249/1000000)⟩, ⟨456, true, (66207/500000)⟩, ⟨269, true, (137171/500000)⟩, ⟨69, true, (36961/125000)⟩, ⟨457, true, (20667/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨39, true, (135779/500000)⟩, ⟨127, true, (22753/125000)⟩, ⟨17, true, (172247/1000000)⟩, ⟨37, true, (372249/1000000)⟩, ⟨456, true, (66207/500000)⟩, ⟨269, true, (137171/500000)⟩, ⟨69, true, (36961/125000)⟩, ⟨457, true, (20667/200000)⟩, ⟨78, false, (718059/1000000)⟩, ⟨169, true, (101347/1000000)⟩, ⟨156, false, (65943/125000)⟩, ⟨369, true, (77363/500000)⟩, ⟨136, true, (11987/62500)⟩, ⟨126, true, (87987/250000)⟩, ⟨236, true, (32513/250000)⟩, ⟨36, true, (89173/500000)⟩, ⟨567, true, (101889/1000000)⟩, ⟨156, true, (16459/50000)⟩, ⟨578, true, (1741/15625)⟩, ⟨367, true, (118621/1000000)⟩, ⟨135, false, (689571/1000000)⟩, ⟨134, false, (716041/1000000)⟩, ⟨13, true, (333067/1000000)⟩, ⟨123, true, (78451/250000)⟩, ⟨359, true, (190217/500000)⟩, ⟨358, true, (285617/1000000)⟩, ⟨259, true, (173319/500000)⟩, ⟨58, true, (58987/125000)⟩, ⟨146, true, (313/2000)⟩, ⟨46, true, (25559/250000)⟩, ⟨469, true, (32171/200000)⟩, ⟨178, true, (30433/250000)⟩, ⟨139, true, (2279/20000)⟩, ⟨569, false, (137141/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 30, 31, 35, 39, 46, 47, 48, 52, 54, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [15, 29, 67], ⟨34, true, (186791/500000)⟩⟩, ⟨.polynomial 0, [78, 3, 60], ⟨15, true, (358247/1000000)⟩⟩, ⟨.polynomial 42, [77, 8, 55], ⟨89, true, (60211/125000)⟩⟩, ⟨.polynomial 43, [17, 75, 70], ⟨234, true, (79013/250000)⟩⟩, ⟨.polynomial 44, [74, 5, 63], ⟨125, true, (46003/125000)⟩⟩, ⟨.polynomial 73, [73, 10, 58], ⟨289, true, (230171/500000)⟩⟩, ⟨.polynomial 1, [73, 70, 10], ⟨345, true, (159207/500000)⟩⟩, ⟨.polynomial 74, [74, 19, 35], ⟨134, true, (110323/250000)⟩⟩]
def state18 : List Endpoint := [⟨134, true, (110323/250000)⟩, ⟨345, true, (159207/500000)⟩, ⟨289, true, (230171/500000)⟩, ⟨125, true, (46003/125000)⟩, ⟨234, true, (79013/250000)⟩, ⟨89, true, (60211/125000)⟩, ⟨15, true, (358247/1000000)⟩, ⟨34, true, (186791/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 45, [75, 19, 38], ⟨349, true, (408581/1000000)⟩⟩, ⟨.polynomial 46, [16, 70, 68], ⟨145, true, (57867/200000)⟩⟩, ⟨.polynomial 47, [69, 28, 41], ⟨158, true, (81539/250000)⟩⟩, ⟨.polynomial 48, [27, 68, 65], ⟨569, true, (287889/1000000)⟩⟩, ⟨.polynomial 49, [30, 69, 64], ⟨589, true, (18589/62500)⟩⟩, ⟨.polynomial 4, [94, 38, 91, 87, 56], ⟨38, true, (50347/500000)⟩⟩, ⟨.polynomial 5, [13, 78, 92, 81, 54], ⟨36, true, (178603/1000000)⟩⟩, ⟨.polynomial 50, [11, 80, 38, 8, 36], ⟨235, true, (186667/500000)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (186667/500000)⟩, ⟨36, true, (178603/1000000)⟩, ⟨38, true, (50347/500000)⟩, ⟨589, true, (18589/62500)⟩, ⟨569, true, (287889/1000000)⟩, ⟨158, true, (81539/250000)⟩, ⟨145, true, (57867/200000)⟩, ⟨349, true, (408581/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 6, [12, 80, 0, 83, 56], ⟨236, true, (27263/200000)⟩⟩, ⟨.polynomial 75, [1, 49, 40, 41, 37], ⟨239, true, (234817/1000000)⟩⟩, ⟨.polynomial 7, [10, 82, 85, 83, 58], ⟨136, true, (23999/125000)⟩⟩, ⟨.polynomial 51, [86, 43, 10, 83, 59], ⟨369, true, (31203/200000)⟩⟩, ⟨.polynomial 8, [98, 10, 18, 13, 40], ⟨45, true, (77533/200000)⟩⟩, ⟨.polynomial 52, [99, 38, 19, 85, 41], ⟨56, true, (75291/250000)⟩⟩, ⟨.polynomial 53, [99, 11, 49, 81, 70], ⟨578, true, (56227/500000)⟩⟩, ⟨.polynomial 54, [16, 82, 58, 13, 43], ⟨457, true, (13197/125000)⟩⟩]
def state20 : List Endpoint := [⟨457, true, (13197/125000)⟩, ⟨578, true, (56227/500000)⟩, ⟨56, true, (75291/250000)⟩, ⟨45, true, (77533/200000)⟩, ⟨369, true, (31203/200000)⟩, ⟨136, true, (23999/125000)⟩, ⟨239, true, (234817/1000000)⟩, ⟨236, true, (27263/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [46, 14, 22, 16, 44], ⟨14, true, (369011/1000000)⟩⟩, ⟨.polynomial 56, [47, 83, 101, 90, 73], ⟨139, true, (121569/1000000)⟩⟩, ⟨.polynomial 76, [97, 13, 20, 88, 67], ⟨489, true, (152231/1000000)⟩⟩, ⟨.polynomial 59, [103, 79, 24, 83, 61], ⟨189, true, (115963/1000000)⟩⟩, ⟨.polynomial 60, [80, 26, 0, 105, 84, 55, 74], ⟨178, true, (133317/1000000)⟩⟩, ⟨.polynomial 77, [46, 32, 10, 106, 93, 31, 49], ⟨67, true, (226823/1000000)⟩⟩, ⟨.polynomial 61, [23, 43, 20, 13, 95, 102, 51], ⟨256, true, (140191/500000)⟩⟩, ⟨.polynomial 14, [84, 24, 18, 98, 19, 97, 70], ⟨568, true, (10171/100000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (10171/100000)⟩, ⟨256, true, (140191/500000)⟩, ⟨67, true, (226823/1000000)⟩, ⟨178, true, (133317/1000000)⟩, ⟨189, true, (115963/1000000)⟩, ⟨489, true, (152231/1000000)⟩, ⟨139, true, (121569/1000000)⟩, ⟨14, true, (369011/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [92, 56, 85, 25, 5, 96, 70], ⟨469, true, (168287/1000000)⟩⟩, ⟨.polynomial 78, [2, 7, 21, 56, 59, 14, 53], ⟨269, true, (34619/125000)⟩⟩, ⟨.polynomial 18, [115, 38, 112, 106, 114, 101, 77], ⟨46, true, (51611/500000)⟩⟩, ⟨.polynomial 63, [100, 107, 30, 102, 58, 39, 78], ⟨146, true, (33211/200000)⟩⟩, ⟨.polynomial 64, [55, 94, 90, 101, 16, 95, 46], ⟨379, true, (14179/100000)⟩⟩, ⟨.polynomial 65, [36, 96, 30, 39, 115, 98, 88], ⟨137, true, (201229/1000000)⟩⟩, ⟨.polynomial 79, [116, 47, 36, 18, 60, 26, 58], ⟨69, true, (297951/1000000)⟩⟩, ⟨.polynomial 21, [117, 95, 37, 2, 61, 96, 59], ⟨79, true, (190017/1000000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (190017/1000000)⟩, ⟨69, true, (297951/1000000)⟩, ⟨137, true, (201229/1000000)⟩, ⟨379, true, (14179/100000)⟩, ⟨146, true, (33211/200000)⟩, ⟨46, true, (51611/500000)⟩, ⟨269, true, (34619/125000)⟩, ⟨469, true, (168287/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨79, true, (190017/1000000)⟩, ⟨69, true, (297951/1000000)⟩, ⟨137, true, (201229/1000000)⟩, ⟨146, true, (33211/200000)⟩, ⟨46, true, (51611/500000)⟩, ⟨269, true, (34619/125000)⟩, ⟨469, true, (168287/1000000)⟩, ⟨568, true, (10171/100000)⟩, ⟨256, true, (140191/500000)⟩, ⟨67, true, (226823/1000000)⟩, ⟨178, true, (133317/1000000)⟩, ⟨139, true, (121569/1000000)⟩, ⟨14, true, (369011/1000000)⟩, ⟨457, true, (13197/125000)⟩, ⟨578, true, (56227/500000)⟩, ⟨56, true, (75291/250000)⟩, ⟨45, true, (77533/200000)⟩, ⟨369, true, (31203/200000)⟩, ⟨136, true, (23999/125000)⟩, ⟨239, true, (234817/1000000)⟩, ⟨236, true, (27263/200000)⟩, ⟨235, true, (186667/500000)⟩, ⟨36, true, (178603/1000000)⟩, ⟨38, true, (50347/500000)⟩, ⟨345, true, (159207/500000)⟩, ⟨125, true, (46003/125000)⟩, ⟨15, true, (358247/1000000)⟩, ⟨39, true, (135779/500000)⟩, ⟨17, true, (172247/1000000)⟩, ⟨78, false, (718059/1000000)⟩, ⟨156, false, (65943/125000)⟩, ⟨126, true, (87987/250000)⟩, ⟨569, false, (137141/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 35, 38, 40, 42, 48, 50, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [25, 53, 31, 56, 8, 55, 30], ⟨279, true, (176351/1000000)⟩⟩, ⟨.polynomial 68, [65, 54, 19, 57, 64, 56, 31], ⟨379, true, (28723/200000)⟩⟩, ⟨.polynomial 22, [24, 6, 68], ⟨34, true, (14993/40000)⟩⟩, ⟨.polynomial 24, [18, 77, 10], ⟨58, true, (247937/500000)⟩⟩, ⟨.polynomial 25, [80, 4, 60], ⟨59, true, (376017/1000000)⟩⟩, ⟨.polynomial 27, [79, 6, 57], ⟨89, true, (483951/1000000)⟩⟩, ⟨.polynomial 28, [26, 77, 72], ⟨234, true, (64463/200000)⟩⟩, ⟨.polynomial 69, [76, 6, 63], ⟨259, true, (362351/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (362351/1000000)⟩, ⟨234, true, (64463/200000)⟩, ⟨89, true, (483951/1000000)⟩, ⟨59, true, (376017/1000000)⟩, ⟨58, true, (247937/500000)⟩, ⟨34, true, (14993/40000)⟩, ⟨379, true, (28723/200000)⟩, ⟨279, true, (176351/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [75, 13, 60], ⟨289, true, (57869/125000)⟩⟩, ⟨.polynomial 71, [75, 27, 12], ⟨134, true, (451047/1000000)⟩⟩, ⟨.polynomial 29, [76, 27, 16], ⟨349, true, (208651/500000)⟩⟩, ⟨.polynomial 31, [45, 9, 67], ⟨359, true, (12059/31250)⟩⟩, ⟨.polynomial 72, [25, 72, 70], ⟨145, true, (36447/125000)⟩⟩, ⟨.polynomial 32, [71, 27, 23], ⟨158, true, (338771/1000000)⟩⟩, ⟨.polynomial 34, [7], ⟨123, true, (64463/200000)⟩⟩, ⟨.polynomial 35, [41], ⟨13, true, (358247/1000000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (358247/1000000)⟩, ⟨123, true, (64463/200000)⟩, ⟨158, true, (338771/1000000)⟩, ⟨145, true, (36447/125000)⟩, ⟨359, true, (12059/31250)⟩, ⟨349, true, (208651/500000)⟩, ⟨134, true, (451047/1000000)⟩, ⟨289, true, (57869/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [3], ⟨134, false, (88553/125000)⟩⟩, ⟨.polynomial 36, [7], ⟨145, false, (548953/1000000)⟩⟩, ⟨.polynomial 37, [42], ⟨135, false, (340793/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [66, 77, 47, 95, 41, 82, 37], ⟨367, true, (119011/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [67, 78, 48, 96, 16, 6], ⟨578, true, (11761/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [50, 75, 95, 30, 37, 34, 82], ⟨456, true, (16599/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [65, 88, 93, 42, 47, 86, 9], ⟨156, true, (167949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [66, 89, 94, 43, 92, 57, 36], ⟨567, true, (51763/500000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (51763/500000)⟩, ⟨156, true, (167949/500000)⟩, ⟨456, true, (16599/125000)⟩, ⟨578, true, (11761/100000)⟩, ⟨367, true, (119011/1000000)⟩, ⟨135, false, (340793/500000)⟩, ⟨145, false, (548953/1000000)⟩, ⟨134, false, (88553/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [63, 2, 87, 90, 21, 101], ⟨36, true, (178849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [64, 3, 88, 91, 9, 37, 51], ⟨16, true, (2883/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [65, 4, 89, 92, 19, 47], ⟨236, true, (137553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [66, 5, 90, 93, 12, 99, 52], ⟨126, true, (89711/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [67, 6, 91, 94, 18, 92], ⟨136, true, (193921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [68, 7, 92, 95, 18, 17], ⟨369, true, (158817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [69, 8, 93, 96, 11, 12], ⟨156, false, (130147/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [12, 89, 33, 65, 54, 77, 75], ⟨78, false, (44757/62500)⟩⟩]
def state26 : List Endpoint := [⟨78, false, (44757/62500)⟩, ⟨156, false, (130147/250000)⟩, ⟨369, true, (158817/1000000)⟩, ⟨136, true, (193921/1000000)⟩, ⟨126, true, (89711/250000)⟩, ⟨236, true, (137553/1000000)⟩, ⟨16, true, (2883/8000)⟩, ⟨36, true, (178849/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [13, 90, 34, 66, 74, 73], ⟨237, false, (629879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [14, 91, 35, 67, 70, 69], ⟨378, false, (265499/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [15, 92, 36, 68, 58, 21], ⟨457, true, (13413/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [72, 42, 97, 98, 62, 30, 29], ⟨69, true, (33421/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [73, 43, 98, 99, 55, 28, 27], ⟨269, true, (38143/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [3, 91, 99, 17, 61, 2, 98], ⟨456, true, (16873/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [20, 96, 98, 3, 35, 115, 22], ⟨37, true, (390097/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [71, 92, 95, 15, 65, 13, 114], ⟨17, true, (183297/1000000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (183297/1000000)⟩, ⟨37, true, (390097/1000000)⟩, ⟨456, true, (16873/125000)⟩, ⟨269, true, (38143/125000)⟩, ⟨69, true, (33421/100000)⟩, ⟨457, true, (13413/125000)⟩, ⟨378, false, (265499/500000)⟩, ⟨237, false, (629879/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨17, true, (183297/1000000)⟩, ⟨37, true, (390097/1000000)⟩, ⟨456, true, (16873/125000)⟩, ⟨269, true, (38143/125000)⟩, ⟨69, true, (33421/100000)⟩, ⟨457, true, (13413/125000)⟩, ⟨237, false, (629879/1000000)⟩, ⟨78, false, (44757/62500)⟩, ⟨156, false, (130147/250000)⟩, ⟨369, true, (158817/1000000)⟩, ⟨136, true, (193921/1000000)⟩, ⟨126, true, (89711/250000)⟩, ⟨236, true, (137553/1000000)⟩, ⟨16, true, (2883/8000)⟩, ⟨36, true, (178849/1000000)⟩, ⟨567, true, (51763/500000)⟩, ⟨156, true, (167949/500000)⟩, ⟨578, true, (11761/100000)⟩, ⟨367, true, (119011/1000000)⟩, ⟨135, false, (340793/500000)⟩, ⟨134, false, (88553/125000)⟩, ⟨13, true, (358247/1000000)⟩, ⟨123, true, (64463/200000)⟩, ⟨359, true, (12059/31250)⟩, ⟨58, true, (247937/500000)⟩, ⟨146, true, (33211/200000)⟩, ⟨46, true, (51611/500000)⟩, ⟨469, true, (168287/1000000)⟩, ⟨178, true, (133317/1000000)⟩, ⟨139, true, (121569/1000000)⟩, ⟨125, true, (46003/125000)⟩, ⟨569, false, (137141/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 28, 36, 43, 44, 46, 50, 51, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [31, 52, 55, 15, 30, 11, 67], ⟨127, true, (36939/200000)⟩⟩, ⟨.polynomial 40, [15, 27, 66], ⟨34, true, (375071/1000000)⟩⟩, ⟨.polynomial 0, [77, 2, 59], ⟨15, true, (369297/1000000)⟩⟩, ⟨.polynomial 42, [76, 7, 54], ⟨89, true, (52021/100000)⟩⟩, ⟨.polynomial 43, [16, 74, 69], ⟨234, true, (323553/1000000)⟩⟩, ⟨.polynomial 44, [73, 4, 62], ⟨125, true, (74139/200000)⟩⟩, ⟨.polynomial 73, [72, 9, 57], ⟨289, true, (61393/125000)⟩⟩, ⟨.polynomial 1, [72, 69, 9], ⟨345, true, (40123/125000)⟩⟩]
def state28 : List Endpoint := [⟨345, true, (40123/125000)⟩, ⟨289, true, (61393/125000)⟩, ⟨125, true, (74139/200000)⟩, ⟨234, true, (323553/1000000)⟩, ⟨89, true, (52021/100000)⟩, ⟨15, true, (369297/1000000)⟩, ⟨34, true, (375071/1000000)⟩, ⟨127, true, (36939/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [73, 18, 33], ⟨134, true, (28311/62500)⟩⟩, ⟨.polynomial 45, [74, 18, 36], ⟨349, true, (52513/125000)⟩⟩, ⟨.polynomial 80, [28, 71, 63], ⟨378, true, (305011/1000000)⟩⟩, ⟨.polynomial 46, [16, 70, 68], ⟨145, true, (36663/125000)⟩⟩, ⟨.polynomial 47, [69, 29, 40], ⟨158, true, (343927/1000000)⟩⟩, ⟨.polynomial 48, [28, 68, 65], ⟨569, true, (144763/500000)⟩⟩, ⟨.polynomial 49, [31, 69, 64], ⟨589, true, (30361/100000)⟩⟩, ⟨.polynomial 81, [94, 4, 16, 87, 21], ⟨38, true, (10263/100000)⟩⟩]
def state29 : List Endpoint := [⟨38, true, (10263/100000)⟩, ⟨589, true, (30361/100000)⟩, ⟨569, true, (144763/500000)⟩, ⟨158, true, (343927/1000000)⟩, ⟨145, true, (36663/125000)⟩, ⟨378, true, (305011/1000000)⟩, ⟨349, true, (52513/125000)⟩, ⟨134, true, (28311/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 5, [14, 78, 92, 81, 54], ⟨36, true, (89449/500000)⟩⟩, ⟨.polynomial 82, [93, 46, 38, 40, 36], ⟨39, true, (148649/500000)⟩⟩, ⟨.polynomial 50, [13, 81, 40, 10, 38], ⟨235, true, (24247/62500)⟩⟩, ⟨.polynomial 6, [14, 81, 0, 84, 57], ⟨236, true, (8793/62500)⟩⟩, ⟨.polynomial 75, [1, 49, 42, 43, 39], ⟨239, true, (125839/500000)⟩⟩, ⟨.polynomial 7, [12, 83, 86, 84, 59], ⟨136, true, (97151/500000)⟩⟩, ⟨.polynomial 51, [87, 45, 12, 84, 60], ⟨369, true, (159371/1000000)⟩⟩, ⟨.polynomial 8, [99, 11, 20, 15, 42], ⟨45, true, (200923/500000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (200923/500000)⟩, ⟨369, true, (159371/1000000)⟩, ⟨136, true, (97151/500000)⟩, ⟨239, true, (125839/500000)⟩, ⟨236, true, (8793/62500)⟩, ⟨235, true, (24247/62500)⟩, ⟨39, true, (148649/500000)⟩, ⟨36, true, (89449/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [99, 11, 48, 81, 70], ⟨578, true, (118337/1000000)⟩⟩, ⟨.polynomial 54, [17, 82, 58, 13, 44], ⟨457, true, (108033/1000000)⟩⟩, ⟨.polynomial 55, [47, 14, 23, 17, 45], ⟨14, true, (199797/500000)⟩⟩, ⟨.polynomial 56, [48, 83, 101, 90, 73], ⟨139, true, (125117/1000000)⟩⟩, ⟨.polynomial 59, [102, 78, 24, 82, 60], ⟨189, true, (123737/1000000)⟩⟩, ⟨.polynomial 60, [79, 26, 0, 104, 83, 53, 73], ⟨178, true, (34837/250000)⟩⟩, ⟨.polynomial 83, [22, 43, 18, 13, 93, 56, 50], ⟨56, true, (9829/31250)⟩⟩, ⟨.polynomial 77, [47, 32, 9, 106, 93, 31, 50], ⟨67, true, (30471/125000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (30471/125000)⟩, ⟨56, true, (9829/31250)⟩, ⟨178, true, (34837/250000)⟩, ⟨189, true, (123737/1000000)⟩, ⟨139, true, (125117/1000000)⟩, ⟨14, true, (199797/500000)⟩, ⟨457, true, (108033/1000000)⟩, ⟨578, true, (118337/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [24, 43, 20, 12, 95, 102, 52], ⟨256, true, (72593/250000)⟩⟩, ⟨.polynomial 14, [84, 25, 18, 98, 19, 97, 70], ⟨568, true, (643/6250)⟩⟩, ⟨.polynomial 18, [113, 36, 110, 104, 112, 99, 75], ⟨46, true, (103539/1000000)⟩⟩, ⟨.polynomial 63, [98, 105, 29, 100, 57, 37, 76], ⟨146, true, (168981/1000000)⟩⟩, ⟨.polynomial 64, [54, 92, 88, 99, 13, 93, 44], ⟨379, true, (144353/1000000)⟩⟩, ⟨.polynomial 84, [35, 94, 28, 112, 58, 11, 85], ⟨357, true, (38417/250000)⟩⟩, ⟨.polynomial 65, [36, 95, 30, 38, 114, 97, 87], ⟨137, true, (51803/250000)⟩⟩, ⟨.polynomial 21, [115, 93, 36, 2, 60, 94, 58], ⟨79, true, (99683/500000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (99683/500000)⟩, ⟨137, true, (51803/250000)⟩, ⟨357, true, (38417/250000)⟩, ⟨379, true, (144353/1000000)⟩, ⟨146, true, (168981/1000000)⟩, ⟨46, true, (103539/1000000)⟩, ⟨568, true, (643/6250)⟩, ⟨256, true, (72593/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨79, true, (99683/500000)⟩, ⟨137, true, (51803/250000)⟩, ⟨357, true, (38417/250000)⟩, ⟨146, true, (168981/1000000)⟩, ⟨46, true, (103539/1000000)⟩, ⟨568, true, (643/6250)⟩, ⟨256, true, (72593/250000)⟩, ⟨67, true, (30471/125000)⟩, ⟨56, true, (9829/31250)⟩, ⟨178, true, (34837/250000)⟩, ⟨139, true, (125117/1000000)⟩, ⟨14, true, (199797/500000)⟩, ⟨457, true, (108033/1000000)⟩, ⟨578, true, (118337/1000000)⟩, ⟨45, true, (200923/500000)⟩, ⟨136, true, (97151/500000)⟩, ⟨239, true, (125839/500000)⟩, ⟨236, true, (8793/62500)⟩, ⟨235, true, (24247/62500)⟩, ⟨39, true, (148649/500000)⟩, ⟨36, true, (89449/500000)⟩, ⟨38, true, (10263/100000)⟩, ⟨345, true, (40123/125000)⟩, ⟨289, true, (61393/125000)⟩, ⟨125, true, (74139/200000)⟩, ⟨89, true, (52021/100000)⟩, ⟨15, true, (369297/1000000)⟩, ⟨17, true, (183297/1000000)⟩, ⟨78, false, (44757/62500)⟩, ⟨156, false, (130147/250000)⟩, ⟨126, true, (89711/250000)⟩, ⟨569, false, (137141/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 32, 33, 34, 36, 37, 40, 47, 48, 51, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [24, 51, 30, 54, 6, 53, 29], ⟨279, true, (182201/1000000)⟩⟩, ⟨.polynomial 68, [63, 52, 16, 55, 62, 54, 30], ⟨379, true, (145947/1000000)⟩⟩, ⟨.polynomial 22, [22, 6, 66], ⟨34, true, (375437/1000000)⟩⟩, ⟨.polynomial 23, [7, 75, 60], ⟨48, true, (289539/1000000)⟩⟩, ⟨.polynomial 24, [12, 76, 9], ⟨58, true, (63801/125000)⟩⟩, ⟨.polynomial 25, [79, 5, 59], ⟨59, true, (192683/500000)⟩⟩, ⟨.polynomial 28, [23, 75, 70], ⟨234, true, (10209/31250)⟩⟩, ⟨.polynomial 69, [74, 6, 61], ⟨259, true, (368201/1000000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (368201/1000000)⟩, ⟨234, true, (10209/31250)⟩, ⟨59, true, (192683/500000)⟩, ⟨58, true, (63801/125000)⟩, ⟨48, true, (289539/1000000)⟩, ⟨34, true, (375437/1000000)⟩, ⟨379, true, (145947/1000000)⟩, ⟨279, true, (182201/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [72, 23, 11], ⟨134, true, (456283/1000000)⟩⟩, ⟨.polynomial 31, [11, 7, 63], ⟨359, true, (78523/200000)⟩⟩, ⟨.polynomial 72, [22, 68, 66], ⟨145, true, (294033/1000000)⟩⟩, ⟨.polynomial 32, [67, 24, 20], ⟨158, true, (70137/200000)⟩⟩, ⟨.polynomial 34, [5], ⟨123, true, (10209/31250)⟩⟩, ⟨.polynomial 35, [39], ⟨13, true, (369297/1000000)⟩⟩, ⟨.polynomial 36, [3], ⟨134, false, (705967/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨145, false, (543717/1000000)⟩⟩]
def state34 : List Endpoint := [⟨145, false, (543717/1000000)⟩, ⟨134, false, (705967/1000000)⟩, ⟨13, true, (369297/1000000)⟩, ⟨123, true, (10209/31250)⟩, ⟨158, true, (70137/200000)⟩, ⟨145, true, (294033/1000000)⟩, ⟨359, true, (78523/200000)⟩, ⟨134, true, (456283/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [38], ⟨135, false, (84877/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [62, 73, 44, 91, 37, 78, 32], ⟨367, true, (59689/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [63, 74, 45, 92, 13, 6], ⟨578, true, (121337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [47, 71, 91, 26, 33, 31, 78], ⟨456, true, (135061/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [61, 84, 89, 37, 44, 82, 9], ⟨156, true, (338039/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 85, 90, 38, 88, 23, 33], ⟨567, true, (104753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [59, 2, 83, 86, 19, 97], ⟨36, true, (17897/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 3, 84, 87, 9, 34, 49], ⟨16, true, (375287/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (375287/1000000)⟩, ⟨36, true, (17897/100000)⟩, ⟨567, true, (104753/1000000)⟩, ⟨156, true, (338039/1000000)⟩, ⟨456, true, (135061/1000000)⟩, ⟨578, true, (121337/1000000)⟩, ⟨367, true, (59689/500000)⟩, ⟨135, false, (84877/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [61, 4, 85, 88, 17, 42], ⟨236, true, (35327/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 5, 86, 89, 12, 95, 49], ⟨126, true, (11313/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [63, 6, 87, 90, 17, 88], ⟨136, true, (48739/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [64, 7, 88, 91, 10, 11], ⟨156, false, (517999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [11, 84, 29, 30, 49, 72, 70], ⟨78, false, (17861/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [12, 85, 30, 31, 69, 68], ⟨237, false, (628811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [13, 86, 31, 32, 65, 64], ⟨378, false, (26423/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [14, 87, 32, 33, 53, 20], ⟨457, true, (22101/200000)⟩⟩]
def state36 : List Endpoint := [⟨457, true, (22101/200000)⟩, ⟨378, false, (26423/50000)⟩, ⟨237, false, (628811/1000000)⟩, ⟨78, false, (17861/25000)⟩, ⟨156, false, (517999/1000000)⟩, ⟨136, true, (48739/250000)⟩, ⟨126, true, (11313/31250)⟩, ⟨236, true, (35327/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [67, 37, 92, 93, 51, 26, 57], ⟨69, true, (358789/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [68, 38, 93, 94, 49, 25, 56], ⟨269, true, (322069/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [3, 86, 94, 16, 56, 2, 93], ⟨456, true, (136201/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 91, 93, 3, 32, 110, 21], ⟨37, true, (198889/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [67, 87, 90, 14, 62, 12, 109], ⟨17, true, (93849/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [68, 88, 91, 15, 61, 11, 103], ⟨127, true, (37137/200000)⟩⟩, ⟨.polynomial 40, [15, 42, 102], ⟨34, true, (375509/1000000)⟩⟩, ⟨.polynomial 0, [113, 2, 95], ⟨15, true, (186849/500000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (186849/500000)⟩, ⟨34, true, (375509/1000000)⟩, ⟨127, true, (37137/200000)⟩, ⟨17, true, (93849/500000)⟩, ⟨37, true, (198889/500000)⟩, ⟨456, true, (136201/1000000)⟩, ⟨269, true, (322069/1000000)⟩, ⟨69, true, (358789/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨15, true, (186849/500000)⟩, ⟨34, true, (375509/1000000)⟩, ⟨127, true, (37137/200000)⟩, ⟨17, true, (93849/500000)⟩, ⟨37, true, (198889/500000)⟩, ⟨456, true, (136201/1000000)⟩, ⟨269, true, (322069/1000000)⟩, ⟨69, true, (358789/1000000)⟩, ⟨457, true, (22101/200000)⟩, ⟨237, false, (628811/1000000)⟩, ⟨78, false, (17861/25000)⟩, ⟨156, false, (517999/1000000)⟩, ⟨136, true, (48739/250000)⟩, ⟨236, true, (35327/250000)⟩, ⟨16, true, (375287/1000000)⟩, ⟨567, true, (104753/1000000)⟩, ⟨156, true, (338039/1000000)⟩, ⟨578, true, (121337/1000000)⟩, ⟨367, true, (59689/500000)⟩, ⟨135, false, (84877/125000)⟩, ⟨134, false, (705967/1000000)⟩, ⟨13, true, (369297/1000000)⟩, ⟨123, true, (10209/31250)⟩, ⟨359, true, (78523/200000)⟩, ⟨58, true, (63801/125000)⟩, ⟨48, true, (289539/1000000)⟩, ⟨379, true, (145947/1000000)⟩, ⟨357, true, (38417/250000)⟩, ⟨146, true, (168981/1000000)⟩, ⟨46, true, (103539/1000000)⟩, ⟨139, true, (125117/1000000)⟩, ⟨569, false, (137141/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 30, 35, 36, 38, 42, 43, 44, 50, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [72, 7, 50], ⟨89, true, (544789/1000000)⟩⟩, ⟨.polynomial 43, [14, 70, 65], ⟨234, true, (81827/250000)⟩⟩, ⟨.polynomial 44, [69, 4, 58], ⟨125, true, (74337/200000)⟩⟩, ⟨.polynomial 73, [68, 9, 53], ⟨289, true, (508069/1000000)⟩⟩, ⟨.polynomial 1, [68, 65, 9], ⟨345, true, (322201/1000000)⟩⟩, ⟨.polynomial 74, [69, 17, 33], ⟨134, true, (456937/1000000)⟩⟩, ⟨.polynomial 80, [24, 66, 58], ⟨378, true, (152689/500000)⟩⟩, ⟨.polynomial 46, [15, 65, 63], ⟨145, true, (59301/200000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (59301/200000)⟩, ⟨378, true, (152689/500000)⟩, ⟨134, true, (456937/1000000)⟩, ⟨345, true, (322201/1000000)⟩, ⟨289, true, (508069/1000000)⟩, ⟨125, true, (74337/200000)⟩, ⟨234, true, (81827/250000)⟩, ⟨89, true, (544789/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [23, 62, 59], ⟨569, true, (290753/1000000)⟩⟩, ⟨.polynomial 49, [26, 63, 58], ⟨589, true, (307337/1000000)⟩⟩, ⟨.polynomial 81, [88, 3, 14, 81, 19], ⟨38, true, (20799/200000)⟩⟩, ⟨.polynomial 5, [12, 72, 86, 75, 48], ⟨36, true, (22373/125000)⟩⟩, ⟨.polynomial 82, [87, 42, 33, 35, 31], ⟨39, true, (31113/100000)⟩⟩, ⟨.polynomial 50, [11, 75, 35, 8, 33], ⟨235, true, (394671/1000000)⟩⟩, ⟨.polynomial 6, [12, 75, 0, 78, 51], ⟨236, true, (142759/1000000)⟩⟩, ⟨.polynomial 7, [9, 76, 79, 77, 52], ⟨136, true, (39017/200000)⟩⟩]
def state39 : List Endpoint := [⟨136, true, (39017/200000)⟩, ⟨236, true, (142759/1000000)⟩, ⟨235, true, (394671/1000000)⟩, ⟨39, true, (31113/100000)⟩, ⟨36, true, (22373/125000)⟩, ⟨38, true, (20799/200000)⟩, ⟨589, true, (307337/1000000)⟩, ⟨569, true, (290753/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 8, [91, 8, 16, 11, 35], ⟨45, true, (204307/500000)⟩⟩, ⟨.polynomial 54, [12, 73, 44, 9, 36], ⟨457, true, (111231/1000000)⟩⟩, ⟨.polynomial 55, [39, 10, 18, 12, 37], ⟨14, true, (6449/15625)⟩⟩, ⟨.polynomial 56, [40, 74, 92, 81, 64], ⟨139, true, (63337/500000)⟩⟩, ⟨.polynomial 76, [88, 10, 16, 79, 58], ⟨489, true, (160949/1000000)⟩⟩, ⟨.polynomial 59, [94, 70, 20, 74, 53], ⟨189, true, (16087/125000)⟩⟩, ⟨.polynomial 60, [71, 22, 0, 96, 75, 46, 65], ⟨178, true, (28543/200000)⟩⟩, ⟨.polynomial 83, [18, 37, 15, 11, 85, 52, 43], ⟨56, true, (64827/200000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (64827/200000)⟩, ⟨178, true, (28543/200000)⟩, ⟨189, true, (16087/125000)⟩, ⟨489, true, (160949/1000000)⟩, ⟨139, true, (63337/500000)⟩, ⟨14, true, (6449/15625)⟩, ⟨457, true, (111231/1000000)⟩, ⟨45, true, (204307/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 77, [40, 28, 8, 98, 85, 27, 43], ⟨67, true, (50091/200000)⟩⟩, ⟨.polynomial 14, [75, 20, 15, 89, 16, 88, 61], ⟨568, true, (51787/500000)⟩⟩, ⟨.polynomial 18, [104, 31, 101, 95, 103, 90, 66], ⟨46, true, (10369/100000)⟩⟩, ⟨.polynomial 63, [89, 96, 24, 91, 49, 32, 67], ⟨146, true, (10651/62500)⟩⟩, ⟨.polynomial 84, [29, 84, 22, 102, 49, 10, 75], ⟨357, true, (78683/500000)⟩⟩, ⟨.polynomial 85, [54, 83, 8, 103, 28, 11, 75], ⟨578, true, (1908/15625)⟩⟩, ⟨.polynomial 65, [31, 86, 25, 33, 105, 88, 78], ⟨137, true, (209649/1000000)⟩⟩, ⟨.polynomial 21, [106, 84, 31, 57, 52, 85, 50], ⟨79, true, (203447/1000000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (203447/1000000)⟩, ⟨137, true, (209649/1000000)⟩, ⟨578, true, (1908/15625)⟩, ⟨357, true, (78683/500000)⟩, ⟨146, true, (10651/62500)⟩, ⟨46, true, (10369/100000)⟩, ⟨568, true, (51787/500000)⟩, ⟨67, true, (50091/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨79, true, (203447/1000000)⟩, ⟨137, true, (209649/1000000)⟩, ⟨578, true, (1908/15625)⟩, ⟨357, true, (78683/500000)⟩, ⟨146, true, (10651/62500)⟩, ⟨46, true, (10369/100000)⟩, ⟨568, true, (51787/500000)⟩, ⟨67, true, (50091/200000)⟩, ⟨56, true, (64827/200000)⟩, ⟨178, true, (28543/200000)⟩, ⟨139, true, (63337/500000)⟩, ⟨14, true, (6449/15625)⟩, ⟨457, true, (111231/1000000)⟩, ⟨45, true, (204307/500000)⟩, ⟨136, true, (39017/200000)⟩, ⟨236, true, (142759/1000000)⟩, ⟨235, true, (394671/1000000)⟩, ⟨39, true, (31113/100000)⟩, ⟨36, true, (22373/125000)⟩, ⟨38, true, (20799/200000)⟩, ⟨345, true, (322201/1000000)⟩, ⟨125, true, (74337/200000)⟩, ⟨89, true, (544789/1000000)⟩, ⟨15, true, (186849/500000)⟩, ⟨17, true, (93849/500000)⟩, ⟨78, false, (17861/25000)⟩, ⟨156, false, (517999/1000000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 29, 31, 32, 35, 42, 43, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [54, 43, 14, 46, 53, 45, 26], ⟨379, true, (146817/1000000)⟩⟩, ⟨.polynomial 22, [19, 6, 57], ⟨34, true, (187837/500000)⟩⟩, ⟨.polynomial 24, [10, 65, 8], ⟨58, true, (520709/1000000)⟩⟩, ⟨.polynomial 25, [68, 3, 49], ⟨59, true, (389447/1000000)⟩⟩, ⟨.polynomial 28, [19, 64, 60], ⟨234, true, (328759/1000000)⟩⟩, ⟨.polynomial 71, [61, 19, 9], ⟨134, true, (458501/1000000)⟩⟩, ⟨.polynomial 31, [9, 5, 52], ⟨359, true, (397183/1000000)⟩⟩, ⟨.polynomial 72, [19, 57, 55], ⟨145, true, (297231/1000000)⟩⟩]
def state42 : List Endpoint := [⟨145, true, (297231/1000000)⟩, ⟨359, true, (397183/1000000)⟩, ⟨134, true, (458501/1000000)⟩, ⟨234, true, (328759/1000000)⟩, ⟨59, true, (389447/1000000)⟩, ⟨58, true, (520709/1000000)⟩, ⟨34, true, (187837/500000)⟩, ⟨379, true, (146817/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 32, [56, 10, 17], ⟨158, true, (357827/1000000)⟩⟩, ⟨.polynomial 34, [4], ⟨123, true, (328759/1000000)⟩⟩, ⟨.polynomial 35, [33], ⟨13, true, (186849/500000)⟩⟩, ⟨.polynomial 36, [3], ⟨134, false, (702769/1000000)⟩⟩, ⟨.polynomial 36, [6], ⟨145, false, (541499/1000000)⟩⟩, ⟨.polynomial 37, [33], ⟨135, false, (677799/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [52, 62, 38, 79, 32, 67, 28], ⟨367, true, (119501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [53, 63, 39, 80, 12, 6], ⟨578, true, (24759/200000)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (24759/200000)⟩, ⟨367, true, (119501/1000000)⟩, ⟨135, false, (677799/1000000)⟩, ⟨145, false, (541499/1000000)⟩, ⟨134, false, (702769/1000000)⟩, ⟨13, true, (186849/500000)⟩, ⟨123, true, (328759/1000000)⟩, ⟨158, true, (357827/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [41, 60, 79, 23, 29, 28, 67], ⟨456, true, (136457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [52, 73, 77, 32, 38, 71, 9], ⟨156, true, (13619/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 74, 78, 33, 76, 21, 30], ⟨567, true, (106013/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [51, 2, 72, 75, 17, 85], ⟨36, true, (179017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [52, 3, 73, 76, 9, 31, 43], ⟨16, true, (381417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [53, 4, 74, 77, 16, 37], ⟨236, true, (71523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [54, 5, 75, 78, 12, 83, 43], ⟨126, true, (45433/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [55, 6, 76, 79, 17, 77], ⟨136, true, (39079/200000)⟩⟩]
def state44 : List Endpoint := [⟨136, true, (39079/200000)⟩, ⟨126, true, (45433/125000)⟩, ⟨236, true, (71523/500000)⟩, ⟨16, true, (381417/1000000)⟩, ⟨36, true, (179017/1000000)⟩, ⟨567, true, (106013/1000000)⟩, ⟨156, true, (13619/40000)⟩, ⟨456, true, (136457/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [56, 7, 77, 80, 10, 11], ⟨156, false, (20673/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [11, 73, 26, 28, 44, 62, 61], ⟨78, false, (89161/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [12, 74, 27, 29, 60, 59], ⟨237, false, (7851/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [13, 75, 28, 30, 57, 56], ⟨378, false, (26369/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [14, 76, 29, 31, 48, 20], ⟨457, true, (113217/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [59, 35, 81, 82, 46, 25, 51], ⟨69, true, (186409/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [2, 74, 82, 15, 50, 1, 81], ⟨456, true, (136983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 79, 81, 2, 29, 97, 20], ⟨37, true, (16033/40000)⟩⟩]
def state45 : List Endpoint := [⟨37, true, (16033/40000)⟩, ⟨456, true, (136983/1000000)⟩, ⟨69, true, (186409/500000)⟩, ⟨457, true, (113217/1000000)⟩, ⟨378, false, (26369/50000)⟩, ⟨237, false, (7851/12500)⟩, ⟨78, false, (89161/125000)⟩, ⟨156, false, (20673/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [59, 75, 78, 13, 55, 11, 96], ⟨17, true, (47371/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [60, 76, 79, 14, 54, 10, 90], ⟨127, true, (186099/1000000)⟩⟩, ⟨.polynomial 40, [14, 39, 90], ⟨34, true, (375707/1000000)⟩⟩, ⟨.polynomial 0, [100, 2, 83], ⟨15, true, (93871/250000)⟩⟩, ⟨.polynomial 42, [99, 6, 78], ⟨89, true, (279409/500000)⟩⟩, ⟨.polynomial 43, [15, 97, 93], ⟨234, true, (164523/500000)⟩⟩, ⟨.polynomial 44, [96, 4, 86], ⟨125, true, (372099/1000000)⟩⟩, ⟨.polynomial 1, [95, 92, 8], ⟨345, true, (322983/1000000)⟩⟩]
def state46 : List Endpoint := [⟨345, true, (322983/1000000)⟩, ⟨125, true, (372099/1000000)⟩, ⟨234, true, (164523/500000)⟩, ⟨89, true, (279409/500000)⟩, ⟨15, true, (93871/250000)⟩, ⟨34, true, (375707/1000000)⟩, ⟨127, true, (186099/1000000)⟩, ⟨17, true, (47371/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨345, true, (322983/1000000)⟩, ⟨125, true, (372099/1000000)⟩, ⟨234, true, (164523/500000)⟩, ⟨89, true, (279409/500000)⟩, ⟨15, true, (93871/250000)⟩, ⟨34, true, (375707/1000000)⟩, ⟨17, true, (47371/250000)⟩, ⟨37, true, (16033/40000)⟩, ⟨456, true, (136983/1000000)⟩, ⟨457, true, (113217/1000000)⟩, ⟨237, false, (7851/12500)⟩, ⟨78, false, (89161/125000)⟩, ⟨156, false, (20673/40000)⟩, ⟨136, true, (39079/200000)⟩, ⟨567, true, (106013/1000000)⟩, ⟨156, true, (13619/40000)⟩, ⟨578, true, (24759/200000)⟩, ⟨367, true, (119501/1000000)⟩, ⟨135, false, (677799/1000000)⟩, ⟨134, false, (702769/1000000)⟩, ⟨13, true, (186849/500000)⟩, ⟨123, true, (328759/1000000)⟩, ⟨359, true, (397183/1000000)⟩, ⟨379, true, (146817/1000000)⟩, ⟨357, true, (78683/500000)⟩, ⟨146, true, (10651/62500)⟩, ⟨139, true, (63337/500000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 21, 22, 24, 25, 26, 28, 29, 30, 33, 39, 43, 44, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 74, [56, 13, 25], ⟨134, true, (458811/1000000)⟩⟩, ⟨.polynomial 80, [18, 53, 45], ⟨378, true, (305501/1000000)⟩⟩, ⟨.polynomial 46, [11, 52, 50], ⟨145, true, (299217/1000000)⟩⟩, ⟨.polynomial 48, [17, 49, 46], ⟨569, true, (292013/1000000)⟩⟩, ⟨.polynomial 49, [20, 50, 45], ⟨589, true, (61959/200000)⟩⟩, ⟨.polynomial 81, [74, 3, 12, 67, 15], ⟨38, true, (20917/200000)⟩⟩, ⟨.polynomial 5, [11, 59, 72, 62, 38], ⟨36, true, (179023/1000000)⟩⟩, ⟨.polynomial 82, [73, 33, 27, 29, 25], ⟨39, true, (317973/1000000)⟩⟩]
def state47 : List Endpoint := [⟨39, true, (317973/1000000)⟩, ⟨36, true, (179023/1000000)⟩, ⟨38, true, (20917/200000)⟩, ⟨589, true, (61959/200000)⟩, ⟨569, true, (292013/1000000)⟩, ⟨145, true, (299217/1000000)⟩, ⟨378, true, (305501/1000000)⟩, ⟨134, true, (458811/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 50, [10, 62, 29, 8, 27], ⟨235, true, (99773/250000)⟩⟩, ⟨.polynomial 6, [11, 62, 0, 65, 41], ⟨236, true, (143977/1000000)⟩⟩, ⟨.polynomial 7, [9, 63, 66, 64, 42], ⟨136, true, (3054/15625)⟩⟩, ⟨.polynomial 8, [77, 8, 15, 11, 29], ⟨45, true, (412749/1000000)⟩⟩, ⟨.polynomial 54, [12, 60, 36, 9, 30], ⟨457, true, (22757/200000)⟩⟩, ⟨.polynomial 55, [33, 10, 17, 12, 31], ⟨14, true, (20957/50000)⟩⟩, ⟨.polynomial 56, [34, 61, 78, 68, 52], ⟨139, true, (63647/500000)⟩⟩, ⟨.polynomial 77, [30, 22, 4, 80, 68, 21, 33], ⟨67, true, (254161/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (254161/1000000)⟩, ⟨139, true, (63647/500000)⟩, ⟨14, true, (20957/50000)⟩, ⟨457, true, (22757/200000)⟩, ⟨45, true, (412749/1000000)⟩, ⟨136, true, (3054/15625)⟩, ⟨236, true, (143977/1000000)⟩, ⟨235, true, (99773/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 14, [58, 16, 11, 72, 12, 71, 47], ⟨568, true, (104081/1000000)⟩⟩, ⟨.polynomial 18, [86, 25, 83, 77, 85, 73, 51], ⟨46, true, (51893/500000)⟩⟩, ⟨.polynomial 63, [72, 78, 19, 74, 39, 26, 52], ⟨146, true, (171183/1000000)⟩⟩, ⟨.polynomial 84, [24, 67, 18, 84, 39, 6, 58], ⟨357, true, (159539/1000000)⟩⟩, ⟨.polynomial 65, [25, 68, 20, 26, 86, 70, 60], ⟨137, true, (8429/40000)⟩⟩, ⟨.polynomial 21, [87, 66, 25, 44, 41, 67, 39], ⟨79, true, (205283/1000000)⟩⟩, ⟨.polynomial 68, [76, 65, 11, 68, 75, 67, 34], ⟨379, true, (147217/1000000)⟩⟩, ⟨.polynomial 22, [16, 5, 79], ⟨34, true, (375809/1000000)⟩⟩]
def state49 : List Endpoint := [⟨34, true, (375809/1000000)⟩, ⟨379, true, (147217/1000000)⟩, ⟨79, true, (205283/1000000)⟩, ⟨137, true, (8429/40000)⟩, ⟨357, true, (159539/1000000)⟩, ⟨146, true, (171183/1000000)⟩, ⟨46, true, (51893/500000)⟩, ⟨568, true, (104081/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 25, [89, 2, 70], ⟨59, true, (391283/1000000)⟩⟩, ⟨.polynomial 28, [15, 85, 81], ⟨234, true, (329977/1000000)⟩⟩, ⟨.polynomial 71, [82, 15, 7], ⟨134, true, (459639/1000000)⟩⟩, ⟨.polynomial 31, [7, 4, 73], ⟨359, true, (99939/250000)⟩⟩, ⟨.polynomial 72, [15, 78, 76], ⟨145, true, (59957/200000)⟩⟩, ⟨.polynomial 34, [3], ⟨123, true, (329977/1000000)⟩⟩, ⟨.polynomial 35, [34], ⟨13, true, (93871/250000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (140043/200000)⟩⟩]
def state50 : List Endpoint := [⟨134, false, (140043/200000)⟩, ⟨13, true, (93871/250000)⟩, ⟨123, true, (329977/1000000)⟩, ⟨145, true, (59957/200000)⟩, ⟨359, true, (99939/250000)⟩, ⟨134, true, (459639/1000000)⟩, ⟨234, true, (329977/1000000)⟩, ⟨59, true, (391283/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [5], ⟨145, false, (540361/1000000)⟩⟩, ⟨.polynomial 37, [33], ⟨135, false, (677017/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [72, 82, 40, 99, 27, 87, 23], ⟨367, true, (59779/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [46, 79, 98, 19, 23, 22, 86], ⟨456, true, (137399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [71, 92, 96, 26, 37, 90, 7], ⟨156, true, (10699/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 93, 97, 27, 95, 17, 24], ⟨567, true, (10691/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [70, 2, 91, 94, 14, 104], ⟨36, true, (44761/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [71, 3, 92, 95, 8, 25, 43], ⟨16, true, (96029/250000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (96029/250000)⟩, ⟨36, true, (44761/250000)⟩, ⟨567, true, (10691/100000)⟩, ⟨156, true, (10699/31250)⟩, ⟨456, true, (137399/1000000)⟩, ⟨367, true, (59779/500000)⟩, ⟨135, false, (677017/1000000)⟩, ⟨145, false, (540361/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨16, true, (96029/250000)⟩, ⟨36, true, (44761/250000)⟩, ⟨567, true, (10691/100000)⟩, ⟨156, true, (10699/31250)⟩, ⟨456, true, (137399/1000000)⟩, ⟨367, true, (59779/500000)⟩, ⟨135, false, (677017/1000000)⟩, ⟨145, false, (540361/1000000)⟩, ⟨134, false, (140043/200000)⟩, ⟨13, true, (93871/250000)⟩, ⟨123, true, (329977/1000000)⟩, ⟨145, true, (59957/200000)⟩, ⟨359, true, (99939/250000)⟩, ⟨134, true, (459639/1000000)⟩, ⟨234, true, (329977/1000000)⟩, ⟨59, true, (391283/1000000)⟩, ⟨34, true, (375809/1000000)⟩, ⟨379, true, (147217/1000000)⟩, ⟨137, true, (8429/40000)⟩, ⟨357, true, (159539/1000000)⟩, ⟨146, true, (171183/1000000)⟩, ⟨46, true, (51893/500000)⟩, ⟨568, true, (104081/1000000)⟩, ⟨139, true, (63647/500000)⟩, ⟨235, true, (99773/250000)⟩, ⟨39, true, (317973/1000000)⟩, ⟨38, true, (20917/200000)⟩, ⟨345, true, (322983/1000000)⟩, ⟨125, true, (372099/1000000)⟩, ⟨89, true, (279409/500000)⟩, ⟨15, true, (93871/250000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 31, 32, 34, 40, 41, 43, 44, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [35, 4, 55, 58, 14, 24], ⟨236, true, (144161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [36, 5, 56, 59, 11, 64, 29], ⟨126, true, (182141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [37, 6, 57, 60, 15, 58], ⟨136, true, (9781/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [38, 7, 58, 61, 9, 10], ⟨156, false, (516127/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [10, 54, 22, 23, 30, 44, 43], ⟨78, false, (356311/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [11, 55, 23, 24, 42, 41], ⟨237, false, (313819/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [12, 56, 24, 25, 41, 14], ⟨347, false, (133119/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [13, 57, 25, 26, 41, 40], ⟨378, false, (526843/1000000)⟩⟩]
def state52 : List Endpoint := [⟨378, false, (526843/1000000)⟩, ⟨347, false, (133119/250000)⟩, ⟨237, false, (313819/500000)⟩, ⟨78, false, (356311/500000)⟩, ⟨156, false, (516127/1000000)⟩, ⟨136, true, (9781/50000)⟩, ⟨126, true, (182141/500000)⟩, ⟨236, true, (144161/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [14, 58, 26, 27, 35, 19], ⟨457, true, (115011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [43, 31, 63, 64, 34, 24, 38], ⟨69, true, (95023/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [2, 56, 64, 15, 37, 1, 63], ⟨456, true, (68741/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 61, 63, 2, 27, 79, 20], ⟨37, true, (100519/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [43, 57, 60, 14, 42, 12, 78], ⟨17, true, (47561/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [44, 58, 61, 15, 41, 11, 72], ⟨127, true, (46577/250000)⟩⟩, ⟨.polynomial 40, [15, 35, 72], ⟨34, true, (37583/100000)⟩⟩, ⟨.polynomial 0, [82, 2, 65], ⟨15, true, (94061/250000)⟩⟩]
def state53 : List Endpoint := [⟨15, true, (94061/250000)⟩, ⟨34, true, (37583/100000)⟩, ⟨127, true, (46577/250000)⟩, ⟨17, true, (47561/250000)⟩, ⟨37, true, (100519/250000)⟩, ⟨456, true, (68741/500000)⟩, ⟨69, true, (95023/250000)⟩, ⟨457, true, (115011/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 42, [81, 6, 60], ⟨89, true, (141523/250000)⟩⟩, ⟨.polynomial 43, [16, 79, 75], ⟨234, true, (330161/1000000)⟩⟩, ⟨.polynomial 44, [78, 4, 68], ⟨125, true, (93077/250000)⟩⟩, ⟨.polynomial 1, [77, 74, 8], ⟨345, true, (161741/500000)⟩⟩, ⟨.polynomial 74, [78, 17, 40], ⟨134, true, (459803/1000000)⟩⟩, ⟨.polynomial 80, [26, 75, 67], ⟨378, true, (152779/500000)⟩⟩, ⟨.polynomial 46, [13, 74, 72], ⟨145, true, (301011/1000000)⟩⟩, ⟨.polynomial 81, [94, 1, 11, 87, 17], ⟨38, true, (104853/1000000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (104853/1000000)⟩, ⟨145, true, (301011/1000000)⟩, ⟨378, true, (152779/500000)⟩, ⟨134, true, (459803/1000000)⟩, ⟨345, true, (161741/500000)⟩, ⟨125, true, (93077/250000)⟩, ⟨234, true, (330161/1000000)⟩, ⟨89, true, (141523/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨38, true, (104853/1000000)⟩, ⟨145, true, (301011/1000000)⟩, ⟨134, true, (459803/1000000)⟩, ⟨345, true, (161741/500000)⟩, ⟨125, true, (93077/250000)⟩, ⟨234, true, (330161/1000000)⟩, ⟨89, true, (141523/250000)⟩, ⟨15, true, (94061/250000)⟩, ⟨34, true, (37583/100000)⟩, ⟨17, true, (47561/250000)⟩, ⟨37, true, (100519/250000)⟩, ⟨456, true, (68741/500000)⟩, ⟨347, false, (133119/250000)⟩, ⟨78, false, (356311/500000)⟩, ⟨156, false, (516127/1000000)⟩, ⟨156, true, (10699/31250)⟩, ⟨135, false, (677017/1000000)⟩, ⟨134, false, (140043/200000)⟩, ⟨13, true, (93871/250000)⟩, ⟨123, true, (329977/1000000)⟩, ⟨359, true, (99939/250000)⟩, ⟨379, true, (147217/1000000)⟩, ⟨357, true, (159539/1000000)⟩, ⟨139, true, (63647/500000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 19, 20, 27, 30, 32, 33, 34, 36, 41, 43, 47, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 5, [8, 47, 60, 50, 27], ⟨36, true, (22381/125000)⟩⟩, ⟨.polynomial 82, [61, 24, 19, 21, 17], ⟨39, true, (3213/10000)⟩⟩, ⟨.polynomial 50, [7, 50, 21, 5, 19], ⟨235, true, (100547/250000)⟩⟩, ⟨.polynomial 6, [8, 50, 0, 53, 30], ⟨236, true, (14481/100000)⟩⟩, ⟨.polynomial 7, [6, 51, 54, 52, 31], ⟨136, true, (48913/250000)⟩⟩, ⟨.polynomial 8, [65, 6, 12, 8, 21], ⟨45, true, (41527/100000)⟩⟩, ⟨.polynomial 54, [9, 48, 28, 7, 22], ⟨457, true, (115369/1000000)⟩⟩, ⟨.polynomial 55, [25, 8, 14, 9, 23], ⟨14, true, (16899/40000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (16899/40000)⟩, ⟨457, true, (115369/1000000)⟩, ⟨45, true, (41527/100000)⟩, ⟨136, true, (48913/250000)⟩, ⟨236, true, (14481/100000)⟩, ⟨235, true, (100547/250000)⟩, ⟨39, true, (3213/10000)⟩, ⟨36, true, (22381/125000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [26, 49, 66, 56, 41], ⟨139, true, (63773/500000)⟩⟩, ⟨.polynomial 77, [24, 19, 4, 68, 56, 18, 25], ⟨67, true, (256339/1000000)⟩⟩, ⟨.polynomial 18, [73, 21, 70, 64, 72, 60, 39], ⟨46, true, (12981/125000)⟩⟩, ⟨.polynomial 63, [59, 65, 15, 61, 30, 22, 40], ⟨146, true, (171649/1000000)⟩⟩, ⟨.polynomial 84, [20, 54, 14, 71, 30, 5, 46], ⟨357, true, (160737/1000000)⟩⟩, ⟨.polynomial 65, [21, 55, 16, 22, 73, 57, 48], ⟨137, true, (105617/500000)⟩⟩, ⟨.polynomial 86, [17, 52, 7, 60, 1, 57, 26], ⟨568, true, (104721/1000000)⟩⟩, ⟨.polynomial 21, [75, 54, 22, 36, 33, 55, 31], ⟨79, true, (25769/125000)⟩⟩]
def state56 : List Endpoint := [⟨79, true, (25769/125000)⟩, ⟨568, true, (104721/1000000)⟩, ⟨137, true, (105617/500000)⟩, ⟨357, true, (160737/1000000)⟩, ⟨146, true, (171649/1000000)⟩, ⟨46, true, (12981/125000)⟩, ⟨67, true, (256339/1000000)⟩, ⟨139, true, (63773/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [64, 53, 11, 56, 63, 55, 30], ⟨379, true, (36863/250000)⟩⟩, ⟨.polynomial 22, [16, 6, 67], ⟨34, true, (46987/125000)⟩⟩, ⟨.polynomial 25, [77, 2, 58], ⟨59, true, (49019/125000)⟩⟩, ⟨.polynomial 28, [15, 73, 69], ⟨234, true, (33081/100000)⟩⟩, ⟨.polynomial 71, [70, 15, 8], ⟨134, true, (460301/1000000)⟩⟩, ⟨.polynomial 31, [8, 4, 61], ⟨359, true, (401189/1000000)⟩⟩, ⟨.polynomial 72, [15, 66, 64], ⟨145, true, (301369/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨123, true, (33081/100000)⟩⟩]
def state57 : List Endpoint := [⟨123, true, (33081/100000)⟩, ⟨145, true, (301369/1000000)⟩, ⟨359, true, (401189/1000000)⟩, ⟨134, true, (460301/1000000)⟩, ⟨234, true, (33081/100000)⟩, ⟨59, true, (49019/125000)⟩, ⟨34, true, (46987/125000)⟩, ⟨379, true, (36863/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 35, [31], ⟨13, true, (94061/250000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (698631/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨145, false, (539699/1000000)⟩⟩, ⟨.polynomial 37, [30], ⟨135, false, (338259/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [61, 70, 37, 87, 27, 75, 23], ⟨367, true, (119589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [42, 67, 86, 19, 23, 22, 74], ⟨456, true, (17247/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 80, 84, 26, 34, 78, 7], ⟨156, true, (68707/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 81, 85, 27, 83, 18, 24], ⟨567, true, (26863/250000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (26863/250000)⟩, ⟨156, true, (68707/200000)⟩, ⟨456, true, (17247/125000)⟩, ⟨367, true, (119589/1000000)⟩, ⟨135, false, (338259/500000)⟩, ⟨145, false, (539699/1000000)⟩, ⟨134, false, (698631/1000000)⟩, ⟨13, true, (94061/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [59, 2, 79, 82, 14, 92], ⟨36, true, (179061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 3, 80, 83, 8, 25, 40], ⟨16, true, (77077/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [61, 4, 81, 84, 14, 31], ⟨236, true, (72469/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 5, 82, 85, 11, 90, 39], ⟨126, true, (364827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [63, 6, 83, 86, 15, 84], ⟨136, true, (195751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [64, 7, 84, 87, 9, 10], ⟨156, false, (257847/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [10, 80, 24, 25, 38, 70, 69], ⟨78, false, (356123/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [11, 81, 25, 26, 68, 67], ⟨237, false, (31369/50000)⟩⟩]
def state59 : List Endpoint := [⟨237, false, (31369/50000)⟩, ⟨78, false, (356123/500000)⟩, ⟨156, false, (257847/500000)⟩, ⟨136, true, (195751/1000000)⟩, ⟨126, true, (364827/1000000)⟩, ⟨236, true, (72469/500000)⟩, ⟨16, true, (77077/200000)⟩, ⟨36, true, (179061/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [12, 82, 26, 27, 67, 14], ⟨347, false, (531307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [13, 83, 27, 28, 44, 18], ⟨457, true, (14509/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [68, 27, 88, 89, 40, 23, 48], ⟨69, true, (383713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 85, 87, 1, 25, 103, 18], ⟨37, true, (402469/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [68, 81, 84, 12, 51, 10, 102], ⟨17, true, (47647/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [69, 82, 85, 13, 49, 9, 96], ⟨127, true, (37287/200000)⟩⟩, ⟨.polynomial 40, [13, 35, 96], ⟨34, true, (375909/1000000)⟩⟩, ⟨.polynomial 0, [106, 2, 89], ⟨15, true, (94147/250000)⟩⟩]
def state60 : List Endpoint := [⟨15, true, (94147/250000)⟩, ⟨34, true, (375909/1000000)⟩, ⟨127, true, (37287/200000)⟩, ⟨17, true, (47647/250000)⟩, ⟨37, true, (402469/1000000)⟩, ⟨69, true, (383713/1000000)⟩, ⟨457, true, (14509/125000)⟩, ⟨347, false, (531307/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨15, true, (94147/250000)⟩, ⟨34, true, (375909/1000000)⟩, ⟨127, true, (37287/200000)⟩, ⟨17, true, (47647/250000)⟩, ⟨37, true, (402469/1000000)⟩, ⟨69, true, (383713/1000000)⟩, ⟨457, true, (14509/125000)⟩, ⟨347, false, (531307/1000000)⟩, ⟨237, false, (31369/50000)⟩, ⟨78, false, (356123/500000)⟩, ⟨156, false, (257847/500000)⟩, ⟨136, true, (195751/1000000)⟩, ⟨236, true, (72469/500000)⟩, ⟨156, true, (68707/200000)⟩, ⟨456, true, (17247/125000)⟩, ⟨367, true, (119589/1000000)⟩, ⟨135, false, (338259/500000)⟩, ⟨134, false, (698631/1000000)⟩, ⟨13, true, (94061/250000)⟩, ⟨123, true, (33081/100000)⟩, ⟨359, true, (401189/1000000)⟩, ⟨379, true, (36863/250000)⟩, ⟨357, true, (160737/1000000)⟩, ⟨146, true, (171649/1000000)⟩, ⟨139, true, (63773/500000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 22, 23, 24, 26, 31, 35, 36, 39, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 42, [58, 5, 37], ⟨89, true, (569713/1000000)⟩⟩, ⟨.polynomial 43, [13, 56, 52], ⟨234, true, (165469/500000)⟩⟩, ⟨.polynomial 44, [55, 4, 45], ⟨125, true, (74487/200000)⟩⟩, ⟨.polynomial 1, [54, 51, 17], ⟨345, true, (40497/125000)⟩⟩, ⟨.polynomial 74, [55, 15, 27], ⟨134, true, (1151/2500)⟩⟩, ⟨.polynomial 80, [20, 52, 44], ⟨378, true, (305589/1000000)⟩⟩, ⟨.polynomial 46, [12, 51, 49], ⟨145, true, (37759/125000)⟩⟩, ⟨.polynomial 81, [71, 1, 11, 64, 15], ⟨38, true, (104959/1000000)⟩⟩]
def state61 : List Endpoint := [⟨38, true, (104959/1000000)⟩, ⟨145, true, (37759/125000)⟩, ⟨378, true, (305589/1000000)⟩, ⟨134, true, (1151/2500)⟩, ⟨345, true, (40497/125000)⟩, ⟨125, true, (74487/200000)⟩, ⟨234, true, (165469/500000)⟩, ⟨89, true, (569713/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 5, [9, 56, 69, 59, 36], ⟨36, true, (179063/1000000)⟩⟩, ⟨.polynomial 82, [70, 33, 27, 29, 25], ⟨39, true, (16149/50000)⟩⟩, ⟨.polynomial 50, [8, 59, 29, 6, 27], ⟨235, true, (101077/250000)⟩⟩, ⟨.polynomial 6, [9, 59, 0, 62, 39], ⟨236, true, (145383/1000000)⟩⟩, ⟨.polynomial 7, [7, 60, 63, 61, 40], ⟨136, true, (19577/100000)⟩⟩, ⟨.polynomial 8, [74, 6, 13, 9, 29], ⟨45, true, (208423/500000)⟩⟩, ⟨.polynomial 54, [10, 57, 36, 7, 30], ⟨457, true, (116307/1000000)⟩⟩, ⟨.polynomial 55, [33, 8, 15, 10, 31], ⟨14, true, (424281/1000000)⟩⟩]
def state62 : List Endpoint := [⟨14, true, (424281/1000000)⟩, ⟨457, true, (116307/1000000)⟩, ⟨45, true, (208423/500000)⟩, ⟨136, true, (19577/100000)⟩, ⟨236, true, (145383/1000000)⟩, ⟨235, true, (101077/250000)⟩, ⟨39, true, (16149/50000)⟩, ⟨36, true, (179063/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 56, [34, 58, 75, 65, 50], ⟨139, true, (127653/1000000)⟩⟩, ⟨.polynomial 77, [30, 21, 4, 77, 65, 20, 33], ⟨67, true, (51497/200000)⟩⟩, ⟨.polynomial 18, [82, 32, 79, 73, 81, 69, 48], ⟨46, true, (103909/1000000)⟩⟩, ⟨.polynomial 63, [68, 74, 16, 70, 38, 33, 49], ⟨146, true, (86017/500000)⟩⟩, ⟨.polynomial 84, [21, 63, 15, 80, 38, 5, 55], ⟨357, true, (32281/200000)⟩⟩, ⟨.polynomial 65, [22, 64, 17, 24, 82, 66, 57], ⟨137, true, (211543/1000000)⟩⟩, ⟨.polynomial 86, [18, 61, 7, 69, 1, 66, 29], ⟨568, true, (105319/1000000)⟩⟩, ⟨.polynomial 21, [84, 63, 23, 44, 41, 64, 39], ⟨79, true, (103307/500000)⟩⟩]
def state63 : List Endpoint := [⟨79, true, (103307/500000)⟩, ⟨568, true, (105319/1000000)⟩, ⟨137, true, (211543/1000000)⟩, ⟨357, true, (32281/200000)⟩, ⟨146, true, (86017/500000)⟩, ⟨46, true, (103909/1000000)⟩, ⟨67, true, (51497/200000)⟩, ⟨139, true, (127653/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 68, [73, 62, 11, 65, 72, 64, 34], ⟨379, true, (147597/1000000)⟩⟩, ⟨.polynomial 22, [16, 6, 76], ⟨34, true, (93993/250000)⟩⟩, ⟨.polynomial 25, [86, 2, 67], ⟨59, true, (196307/500000)⟩⟩, ⟨.polynomial 28, [15, 82, 78], ⟨234, true, (331383/1000000)⟩⟩, ⟨.polynomial 71, [79, 15, 8], ⟨134, true, (115201/250000)⟩⟩, ⟨.polynomial 31, [8, 4, 70], ⟨359, true, (201001/500000)⟩⟩, ⟨.polynomial 72, [15, 75, 73], ⟨145, true, (302307/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨123, true, (331383/1000000)⟩⟩]
def state64 : List Endpoint := [⟨123, true, (331383/1000000)⟩, ⟨145, true, (302307/1000000)⟩, ⟨359, true, (201001/500000)⟩, ⟨134, true, (115201/250000)⟩, ⟨234, true, (331383/1000000)⟩, ⟨59, true, (196307/500000)⟩, ⟨34, true, (93993/250000)⟩, ⟨379, true, (147597/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 35, [32], ⟨13, true, (94147/250000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (697693/1000000)⟩⟩, ⟨.polynomial 36, [5], ⟨145, false, (134799/250000)⟩⟩, ⟨.polynomial 37, [31], ⟨135, false, (84503/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [70, 79, 39, 96, 27, 84, 23], ⟨367, true, (14951/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [46, 76, 95, 19, 97, 70], ⟨56, false, (635459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, false⟩, [47, 77, 96, 20, 64, 70], ⟨16, false, (618239/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [48, 78, 97, 21, 25, 24, 85], ⟨456, true, (17291/125000)⟩⟩]
def state65 : List Endpoint := [⟨456, true, (17291/125000)⟩, ⟨16, false, (618239/1000000)⟩, ⟨56, false, (635459/1000000)⟩, ⟨367, true, (14951/125000)⟩, ⟨135, false, (84503/125000)⟩, ⟨145, false, (134799/250000)⟩, ⟨134, false, (697693/1000000)⟩, ⟨13, true, (94147/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨456, true, (17291/125000)⟩, ⟨16, false, (618239/1000000)⟩, ⟨56, false, (635459/1000000)⟩, ⟨367, true, (14951/125000)⟩, ⟨135, false, (84503/125000)⟩, ⟨145, false, (134799/250000)⟩, ⟨134, false, (697693/1000000)⟩, ⟨13, true, (94147/250000)⟩, ⟨123, true, (331383/1000000)⟩, ⟨145, true, (302307/1000000)⟩, ⟨359, true, (201001/500000)⟩, ⟨134, true, (115201/250000)⟩, ⟨234, true, (331383/1000000)⟩, ⟨59, true, (196307/500000)⟩, ⟨34, true, (93993/250000)⟩, ⟨379, true, (147597/1000000)⟩, ⟨568, true, (105319/1000000)⟩, ⟨137, true, (211543/1000000)⟩, ⟨357, true, (32281/200000)⟩, ⟨146, true, (86017/500000)⟩, ⟨46, true, (103909/1000000)⟩, ⟨139, true, (127653/1000000)⟩, ⟨14, true, (424281/1000000)⟩, ⟨457, true, (116307/1000000)⟩, ⟨236, true, (145383/1000000)⟩, ⟨235, true, (101077/250000)⟩, ⟨39, true, (16149/50000)⟩, ⟨38, true, (104959/1000000)⟩, ⟨345, true, (40497/125000)⟩, ⟨125, true, (74487/200000)⟩, ⟨89, true, (569713/1000000)⟩, ⟨15, true, (94147/250000)⟩, ⟨127, true, (37287/200000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 28, 29, 30, 32, 36, 37, 39, 40, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [39, 58, 62, 24, 29, 56, 9], ⟨156, true, (172113/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 59, 63, 25, 61, 19, 24], ⟨567, true, (107773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [41, 60, 64, 26, 34, 19, 54], ⟨167, true, (12287/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [39, 3, 58, 61, 17, 71], ⟨36, true, (44769/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [40, 4, 59, 62, 11, 26, 35], ⟨16, true, (193009/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [41, 5, 60, 63, 17, 30], ⟨236, true, (145471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [42, 6, 61, 64, 14, 69, 35], ⟨126, true, (365199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [43, 7, 62, 65, 18, 63], ⟨136, true, (3917/20000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (3917/20000)⟩, ⟨126, true, (365199/1000000)⟩, ⟨236, true, (145471/1000000)⟩, ⟨16, true, (193009/500000)⟩, ⟨36, true, (44769/250000)⟩, ⟨167, true, (12287/100000)⟩, ⟨567, true, (107773/1000000)⟩, ⟨156, true, (172113/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [44, 8, 63, 66, 12, 13], ⟨156, false, (16103/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [13, 59, 26, 27, 36, 50, 49], ⟨78, false, (711989/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,3, true⟩, [14, 60, 27, 28, 48, 47], ⟨237, false, (627197/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 61, 28, 29, 47, 17], ⟨347, false, (106113/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 62, 29, 30, 40, 21], ⟨457, true, (58373/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [48, 29, 67, 68, 39, 26, 43], ⟨69, true, (6024/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [19, 64, 66, 1, 28, 82, 21], ⟨37, true, (80523/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,6, true⟩, [6, 12, 13, 65, 17, 16], ⟨67, false, (517171/1000000)⟩⟩]
def state67 : List Endpoint := [⟨67, false, (517171/1000000)⟩, ⟨37, true, (80523/200000)⟩, ⟨69, true, (6024/15625)⟩, ⟨457, true, (58373/500000)⟩, ⟨347, false, (106113/200000)⟩, ⟨237, false, (627197/1000000)⟩, ⟨78, false, (711989/1000000)⟩, ⟨156, false, (16103/31250)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [49, 61, 64, 14, 47, 11, 82], ⟨17, true, (95377/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [50, 62, 65, 15, 46, 10, 76], ⟨127, true, (4663/25000)⟩⟩, ⟨.polynomial 40, [14, 38, 76], ⟨34, true, (75197/200000)⟩⟩, ⟨.polynomial 0, [86, 2, 69], ⟨15, true, (188377/500000)⟩⟩, ⟨.polynomial 42, [85, 6, 64], ⟨89, true, (35721/62500)⟩⟩, ⟨.polynomial 43, [15, 83, 79], ⟨234, true, (331471/1000000)⟩⟩, ⟨.polynomial 44, [82, 4, 72], ⟨125, true, (9313/25000)⟩⟩, ⟨.polynomial 1, [81, 78, 23], ⟨345, true, (40541/125000)⟩⟩]
def state68 : List Endpoint := [⟨345, true, (40541/125000)⟩, ⟨125, true, (9313/25000)⟩, ⟨234, true, (331471/1000000)⟩, ⟨89, true, (35721/62500)⟩, ⟨15, true, (188377/500000)⟩, ⟨34, true, (75197/200000)⟩, ⟨127, true, (4663/25000)⟩, ⟨17, true, (95377/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 74, [82, 16, 43], ⟨134, true, (115221/250000)⟩⟩, ⟨.polynomial 80, [28, 79, 71], ⟨378, true, (38201/125000)⟩⟩, ⟨.polynomial 46, [13, 78, 76], ⟨145, true, (151373/500000)⟩⟩, ⟨.polynomial 81, [98, 1, 12, 91, 16], ⟨38, true, (52507/500000)⟩⟩, ⟨.polynomial 5, [9, 83, 96, 86, 64], ⟨36, true, (89539/500000)⟩⟩, ⟨.polynomial 82, [97, 50, 36, 39, 33], ⟨39, true, (323957/1000000)⟩⟩, ⟨.polynomial 50, [8, 86, 38, 6, 36], ⟨235, true, (40569/100000)⟩⟩, ⟨.polynomial 6, [9, 86, 0, 89, 67], ⟨236, true, (145761/1000000)⟩⟩]
def state69 : List Endpoint := [⟨236, true, (145761/1000000)⟩, ⟨235, true, (40569/100000)⟩, ⟨39, true, (323957/1000000)⟩, ⟨36, true, (89539/500000)⟩, ⟨38, true, (52507/500000)⟩, ⟨145, true, (151373/500000)⟩, ⟨378, true, (38201/125000)⟩, ⟨134, true, (115221/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨236, true, (145761/1000000)⟩, ⟨235, true, (40569/100000)⟩, ⟨39, true, (323957/1000000)⟩, ⟨36, true, (89539/500000)⟩, ⟨38, true, (52507/500000)⟩, ⟨145, true, (151373/500000)⟩, ⟨134, true, (115221/250000)⟩, ⟨345, true, (40541/125000)⟩, ⟨125, true, (9313/25000)⟩, ⟨89, true, (35721/62500)⟩, ⟨15, true, (188377/500000)⟩, ⟨34, true, (75197/200000)⟩, ⟨127, true, (4663/25000)⟩, ⟨17, true, (95377/500000)⟩, ⟨67, false, (517171/1000000)⟩, ⟨37, true, (80523/200000)⟩, ⟨347, false, (106113/200000)⟩, ⟨78, false, (711989/1000000)⟩, ⟨156, false, (16103/31250)⟩, ⟨16, true, (193009/500000)⟩, ⟨156, true, (172113/500000)⟩, ⟨456, true, (17291/125000)⟩, ⟨135, false, (84503/125000)⟩, ⟨13, true, (94147/250000)⟩, ⟨123, true, (331383/1000000)⟩, ⟨379, true, (147597/1000000)⟩, ⟨357, true, (32281/200000)⟩, ⟨569, false, (137141/250000)⟩, ⟨17, false, (47399/100000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 27, 31, 32, 36, 39, 40, 47, 50, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 7, [6, 48, 51, 49, 30], ⟨136, true, (97933/500000)⟩⟩, ⟨.polynomial 8, [62, 6, 11, 8, 23], ⟨45, true, (83591/200000)⟩⟩, ⟨.polynomial 54, [9, 45, 28, 7, 24], ⟨457, true, (1169/10000)⟩⟩, ⟨.polynomial 55, [26, 8, 13, 9, 25], ⟨14, true, (425503/1000000)⟩⟩, ⟨.polynomial 77, [24, 19, 3, 64, 52, 17, 26], ⟨67, true, (51639/200000)⟩⟩, ⟨.polynomial 18, [69, 26, 66, 60, 68, 56, 36], ⟨46, true, (6497/62500)⟩⟩, ⟨.polynomial 63, [55, 61, 14, 57, 30, 27, 37], ⟨146, true, (10769/62500)⟩⟩, ⟨.polynomial 84, [18, 50, 13, 67, 30, 4, 42], ⟨357, true, (5057/31250)⟩⟩]
def state70 : List Endpoint := [⟨357, true, (5057/31250)⟩, ⟨146, true, (10769/62500)⟩, ⟨46, true, (6497/62500)⟩, ⟨67, true, (51639/200000)⟩, ⟨14, true, (425503/1000000)⟩, ⟨457, true, (1169/10000)⟩, ⟨45, true, (83591/200000)⟩, ⟨136, true, (97933/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 65, [19, 51, 15, 21, 69, 53, 44], ⟨137, true, (13233/62500)⟩⟩, ⟨.polynomial 86, [16, 48, 6, 56, 1, 53, 25], ⟨568, true, (21141/200000)⟩⟩, ⟨.polynomial 21, [71, 50, 20, 35, 33, 51, 32], ⟨79, true, (20693/100000)⟩⟩, ⟨.polynomial 68, [60, 49, 10, 52, 59, 51, 29], ⟨379, true, (9233/62500)⟩⟩, ⟨.polynomial 22, [15, 6, 63], ⟨34, true, (37603/100000)⟩⟩, ⟨.polynomial 25, [73, 2, 54], ⟨59, true, (39293/100000)⟩⟩, ⟨.polynomial 28, [14, 69, 65], ⟨234, true, (331761/1000000)⟩⟩, ⟨.polynomial 71, [66, 14, 8], ⟨134, true, (46117/100000)⟩⟩]
def state71 : List Endpoint := [⟨134, true, (46117/100000)⟩, ⟨234, true, (331761/1000000)⟩, ⟨59, true, (39293/100000)⟩, ⟨34, true, (37603/100000)⟩, ⟨379, true, (9233/62500)⟩, ⟨79, true, (20693/100000)⟩, ⟨568, true, (21141/200000)⟩, ⟨137, true, (13233/62500)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [13, 61, 59], ⟨145, true, (3029/10000)⟩⟩, ⟨.polynomial 87, [36, 31], ⟨17, true, (190869/1000000)⟩⟩, ⟨.polynomial 34, [3], ⟨123, true, (331761/1000000)⟩⟩, ⟨.polynomial 35, [29], ⟨13, true, (188377/500000)⟩⟩, ⟨.polynomial 36, [3], ⟨134, false, (6971/10000)⟩⟩, ⟨.polynomial 36, [5], ⟨145, false, (53883/100000)⟩⟩, ⟨.polynomial 37, [29], ⟨135, false, (84459/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, false⟩, [40, 62, 81, 18, 83, 57], ⟨56, false, (158843/250000)⟩⟩]
def state72 : List Endpoint := [⟨56, false, (158843/250000)⟩, ⟨135, false, (84459/125000)⟩, ⟨145, false, (53883/100000)⟩, ⟨134, false, (6971/10000)⟩, ⟨13, true, (188377/500000)⟩, ⟨123, true, (331761/1000000)⟩, ⟨17, true, (190869/1000000)⟩, ⟨145, true, (3029/10000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,1, false⟩, [41, 63, 82, 19, 52, 57], ⟨16, false, (618191/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [42, 64, 83, 20, 23, 22, 71], ⟨456, true, (138567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [58, 77, 81, 26, 34, 75, 9], ⟨156, true, (43083/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 78, 82, 27, 80, 19, 24], ⟨567, true, (13497/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [60, 79, 83, 28, 40, 19, 73], ⟨167, true, (30727/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [59, 3, 77, 80, 16, 90], ⟨36, true, (179087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 4, 78, 81, 10, 26, 40], ⟨16, true, (386393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [61, 5, 79, 82, 16, 32], ⟨236, true, (145819/1000000)⟩⟩]
def state73 : List Endpoint := [⟨236, true, (145819/1000000)⟩, ⟨16, true, (386393/1000000)⟩, ⟨36, true, (179087/1000000)⟩, ⟨167, true, (30727/250000)⟩, ⟨567, true, (13497/125000)⟩, ⟨156, true, (43083/125000)⟩, ⟨456, true, (138567/1000000)⟩, ⟨16, false, (618191/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨236, true, (145819/1000000)⟩, ⟨16, true, (386393/1000000)⟩, ⟨36, true, (179087/1000000)⟩, ⟨167, true, (30727/250000)⟩, ⟨567, true, (13497/125000)⟩, ⟨156, true, (43083/125000)⟩, ⟨456, true, (138567/1000000)⟩, ⟨16, false, (618191/1000000)⟩, ⟨56, false, (158843/250000)⟩, ⟨135, false, (84459/125000)⟩, ⟨145, false, (53883/100000)⟩, ⟨134, false, (6971/10000)⟩, ⟨13, true, (188377/500000)⟩, ⟨123, true, (331761/1000000)⟩, ⟨17, true, (190869/1000000)⟩, ⟨145, true, (3029/10000)⟩, ⟨134, true, (46117/100000)⟩, ⟨59, true, (39293/100000)⟩, ⟨34, true, (37603/100000)⟩, ⟨379, true, (9233/62500)⟩, ⟨568, true, (21141/200000)⟩, ⟨137, true, (13233/62500)⟩, ⟨357, true, (5057/31250)⟩, ⟨146, true, (10769/62500)⟩, ⟨46, true, (6497/62500)⟩, ⟨39, true, (323957/1000000)⟩, ⟨38, true, (52507/500000)⟩, ⟨345, true, (40541/125000)⟩, ⟨125, true, (9313/25000)⟩, ⟨89, true, (35721/62500)⟩, ⟨569, false, (137141/250000)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (279116055909/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 34, 36, 39, 40, 41, 59, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [32, 6, 48, 51, 13, 56, 28], ⟨126, true, (91361/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [33, 7, 49, 52, 17, 50], ⟨136, true, (97961/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [34, 8, 50, 53, 11, 12], ⟨156, false, (515011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [12, 46, 24, 25, 29, 38, 37], ⟨78, false, (711819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 47, 25, 26, 36, 15], ⟨347, false, (53009/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [14, 48, 26, 27, 32, 20], ⟨457, true, (23437/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [37, 26, 53, 54, 31, 23, 35], ⟨69, true, (7731/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [17, 50, 52, 1, 25, 68, 19], ⟨37, true, (80541/200000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (80541/200000)⟩, ⟨69, true, (7731/20000)⟩, ⟨457, true, (23437/200000)⟩, ⟨347, false, (53009/100000)⟩, ⟨78, false, (711819/1000000)⟩, ⟨156, false, (515011/1000000)⟩, ⟨136, true, (97961/500000)⟩, ⟨126, true, (91361/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,6, true⟩, [5, 11, 12, 51, 16, 15], ⟨67, false, (129259/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [39, 47, 50, 13, 37, 8, 61], ⟨127, true, (11661/62500)⟩⟩, ⟨.polynomial 40, [12, 34, 61], ⟨34, true, (376039/1000000)⟩⟩, ⟨.polynomial 0, [71, 25, 54], ⟨15, true, (376869/1000000)⟩⟩, ⟨.polynomial 42, [70, 5, 49], ⟨89, true, (11451/20000)⟩⟩, ⟨.polynomial 43, [13, 68, 64], ⟨234, true, (331819/1000000)⟩⟩, ⟨.polynomial 44, [67, 4, 57], ⟨125, true, (11643/31250)⟩⟩, ⟨.polynomial 1, [66, 63, 21], ⟨345, true, (324567/1000000)⟩⟩]
def state75 : List Endpoint := [⟨345, true, (324567/1000000)⟩, ⟨125, true, (11643/31250)⟩, ⟨234, true, (331819/1000000)⟩, ⟨89, true, (11451/20000)⟩, ⟨15, true, (376869/1000000)⟩, ⟨34, true, (376039/1000000)⟩, ⟨127, true, (11661/62500)⟩, ⟨67, false, (129259/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 74, [67, 14, 39], ⟨134, true, (230613/500000)⟩⟩, ⟨.polynomial 46, [11, 62, 60], ⟨145, true, (60637/200000)⟩⟩, ⟨.polynomial 48, [22, 59, 56], ⟨569, true, (36747/125000)⟩⟩, ⟨.polynomial 50, [5, 68, 32, 3, 30], ⟨235, true, (406589/1000000)⟩⟩, ⟨.polynomial 6, [6, 68, 0, 71, 52], ⟨236, true, (18251/125000)⟩⟩, ⟨.polynomial 7, [4, 69, 72, 70, 53], ⟨136, true, (195933/1000000)⟩⟩, ⟨.polynomial 8, [83, 4, 10, 6, 31], ⟨45, true, (83741/200000)⟩⟩, ⟨.polynomial 54, [7, 66, 45, 5, 32], ⟨457, true, (58643/500000)⟩⟩]
def state76 : List Endpoint := [⟨457, true, (58643/500000)⟩, ⟨45, true, (83741/200000)⟩, ⟨136, true, (195933/1000000)⟩, ⟨236, true, (18251/125000)⟩, ⟨235, true, (406589/1000000)⟩, ⟨569, true, (36747/125000)⟩, ⟨145, true, (60637/200000)⟩, ⟨134, true, (230613/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨457, true, (58643/500000)⟩, ⟨45, true, (83741/200000)⟩, ⟨136, true, (195933/1000000)⟩, ⟨236, true, (18251/125000)⟩, ⟨235, true, (406589/1000000)⟩, ⟨569, true, (36747/125000)⟩, ⟨145, true, (60637/200000)⟩, ⟨134, true, (230613/500000)⟩, ⟨345, true, (324567/1000000)⟩, ⟨125, true, (11643/31250)⟩, ⟨89, true, (11451/20000)⟩, ⟨15, true, (376869/1000000)⟩, ⟨34, true, (376039/1000000)⟩, ⟨67, false, (129259/250000)⟩, ⟨37, true, (80541/200000)⟩, ⟨347, false, (53009/100000)⟩, ⟨78, false, (711819/1000000)⟩, ⟨156, false, (515011/1000000)⟩, ⟨126, true, (91361/250000)⟩, ⟨16, true, (386393/1000000)⟩, ⟨156, true, (43083/125000)⟩, ⟨456, true, (138567/1000000)⟩, ⟨135, false, (84459/125000)⟩, ⟨134, false, (6971/10000)⟩, ⟨13, true, (188377/500000)⟩, ⟨17, true, (190869/1000000)⟩, ⟨379, true, (9233/62500)⟩, ⟨345, false, (470329/1000000)⟩, ⟨235, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21, 23, 25, 29, 30, 33, 35, 36, 38, 43, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 55, [24, 6, 11, 7, 22], ⟨14, true, (426313/1000000)⟩⟩, ⟨.polynomial 77, [21, 15, 3, 50, 41, 26, 23], ⟨67, true, (258661/1000000)⟩⟩, ⟨.polynomial 61, [10, 20, 8, 5, 43, 47, 25], ⟨256, true, (152157/500000)⟩⟩, ⟨.polynomial 18, [56, 24, 53, 48, 55, 46, 31], ⟨46, true, (51991/500000)⟩⟩, ⟨.polynomial 84, [16, 39, 11, 53, 28, 4, 33], ⟨357, true, (40523/250000)⟩⟩, ⟨.polynomial 86, [13, 36, 5, 44, 0, 41, 20], ⟨568, true, (105957/1000000)⟩⟩, ⟨.polynomial 21, [56, 38, 17, 32, 30, 39, 28], ⟨79, true, (207159/1000000)⟩⟩, ⟨.polynomial 67, [16, 37, 25, 40, 4, 39, 24], ⟨279, true, (188223/1000000)⟩⟩]
def state77 : List Endpoint := [⟨279, true, (188223/1000000)⟩, ⟨79, true, (207159/1000000)⟩, ⟨568, true, (105957/1000000)⟩, ⟨357, true, (40523/250000)⟩, ⟨46, true, (51991/500000)⟩, ⟨256, true, (152157/500000)⟩, ⟨67, true, (258661/1000000)⟩, ⟨14, true, (426313/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 23, [4, 55, 44], ⟨48, true, (144991/500000)⟩⟩, ⟨.polynomial 25, [58, 2, 42], ⟨59, true, (393159/1000000)⟩⟩, ⟨.polynomial 28, [13, 55, 53], ⟨234, true, (41501/125000)⟩⟩, ⟨.polynomial 30, [51, 50, 5], ⟨358, true, (291957/1000000)⟩⟩, ⟨.polynomial 72, [12, 49, 47], ⟨145, true, (151643/500000)⟩⟩, ⟨.polynomial 87, [32, 26], ⟨17, true, (38221/200000)⟩⟩, ⟨.polynomial 35, [25], ⟨13, true, (376869/1000000)⟩⟩, ⟨.polynomial 36, [2], ⟨134, false, (348357/500000)⟩⟩]
def state78 : List Endpoint := [⟨134, false, (348357/500000)⟩, ⟨13, true, (376869/1000000)⟩, ⟨17, true, (38221/200000)⟩, ⟨145, true, (151643/500000)⟩, ⟨358, true, (291957/1000000)⟩, ⟨234, true, (41501/125000)⟩, ⟨59, true, (393159/1000000)⟩, ⟨48, true, (144991/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 37, [24], ⟨135, false, (675433/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 48, 64, 15, 18, 17, 55], ⟨456, true, (69363/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [45, 0, 58, 61, 3, 17, 29], ⟨16, true, (77329/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [46, 1, 59, 62, 8, 23], ⟨236, true, (29209/200000)⟩⟩]
def state79 : List Endpoint := [⟨236, true, (29209/200000)⟩, ⟨16, true, (77329/200000)⟩, ⟨456, true, (69363/500000)⟩, ⟨135, false, (675433/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-376869/1000000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-11451/20000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-393159/1000000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-41501/125000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-406589/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-291957/1000000),[])]
def factor8 : Polynomial := [((675433/1000000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((348357/500000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((675433/1000000),[])]
def factor11 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((348357/500000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-29209/200000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-36747/125000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-77329/200000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-38221/200000),[])]
def factor19 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-207159/1000000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-188223/1000000),[])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation33
def factor33 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-144991/500000),[])]
def factor39 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-376869/1000000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (376869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((376869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (11451/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((11451/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (393159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((393159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (41501/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((41501/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (406589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((406589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨358, true, (291957/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((291957/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (324567/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((324567/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (348357/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((348357/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (675433/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((675433/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (151643/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((151643/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (29209/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((29209/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (36747/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((36747/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (77329/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((77329/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (38221/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((38221/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (207159/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((207159/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (188223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((188223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,9) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (144991/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((144991/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (376869/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((376869/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((138903/1000000),(342737/1000000)), ((65823/500000),(43483/125000)), ((583501/1000000),(159887/200000)), ((17161/31250),(365613/500000)), ((583501/1000000),(365613/500000)), ((640069/1000000),(845341/1000000)), ((335433/500000),(164423/200000)), ((113233/500000),(239779/500000)), ((8041/25000),(475223/1000000)), ((684297/1000000),(205951/250000)), ((434573/500000),1), ((138903/1000000),(211619/500000)), ((65823/500000),(145093/500000)), ((207799/250000),1)]

def box0 : Box := [((31/251),(446521/1000000)), ((31/251),(234953/500000)), ((529671/1000000),(220/251)), ((11023/25000),(220/251)), ((17877/31250),(220/251)), ((553479/1000000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(13373/31250)), ((139211/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(446521/1000000)⟩, ⟨0,5,true,(553479/1000000)⟩, ⟨1,13,true,(139211/200000)⟩, ⟨2,4,true,(17877/31250)⟩, ⟨2,12,false,(13373/31250)⟩, ⟨3,1,false,(62213/125000)⟩, ⟨3,3,true,(11023/25000)⟩, ⟨4,1,false,(234953/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(446521/1000000)), ((31/251),(234953/500000)), ((265047/500000),(220/251)), ((441819/1000000),(411843/500000)), ((17877/31250),(396343/500000)), ((553479/1000000),(220/251)), ((297649/1000000),(220/251)), ((31/251),(310533/500000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((413617/500000),1), ((31/251),(558181/1000000)), ((31/251),(13373/31250)), ((139211/200000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(265047/500000)⟩, ⟨5,3,true,(441819/1000000)⟩, ⟨5,11,false,(558181/1000000)⟩, ⟨6,10,true,(175603/250000)⟩, ⟨7,10,true,(413617/500000)⟩, ⟨8,4,false,(17181/20000)⟩, ⟨9,3,false,(411843/500000)⟩, ⟨10,4,false,(396343/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(413159/1000000)), ((31/251),(234953/500000)), ((265047/500000),(220/251)), ((441819/1000000),(401931/500000)), ((17877/31250),(396343/500000)), ((57137/100000),(26907/31250)), ((297649/1000000),(863307/1000000)), ((193953/1000000),(147023/250000)), ((8251/40000),(161721/250000)), ((34259/62500),(220/251)), ((413617/500000),1), ((31/251),(558181/1000000)), ((31/251),(13373/31250)), ((185093/250000),1)]
def cutGroup2 : List Cut := [⟨11,3,false,(401931/500000)⟩, ⟨12,5,false,(26907/31250)⟩, ⟨12,13,true,(185093/250000)⟩, ⟨13,7,true,(193953/1000000)⟩, ⟨14,6,false,(863307/1000000)⟩, ⟨15,7,false,(147023/250000)⟩, ⟨16,0,false,(413159/1000000)⟩, ⟨16,5,true,(57137/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(413159/1000000)), ((31/251),(234953/500000)), ((265047/500000),(220/251)), ((441819/1000000),(401931/500000)), ((17877/31250),(396343/500000)), ((57137/100000),(26907/31250)), ((31609/50000),(863307/1000000)), ((43301/200000),(71549/125000)), ((259119/1000000),(280447/500000)), ((116113/200000),(26907/31250)), ((413617/500000),1), ((31/251),(558181/1000000)), ((31/251),(13373/31250)), ((185093/250000),1)]
def cutGroup3 : List Cut := [⟨16,6,true,(524251/1000000)⟩, ⟨17,9,false,(26907/31250)⟩, ⟨18,8,true,(259119/1000000)⟩, ⟨19,9,true,(116113/200000)⟩, ⟨20,8,false,(280447/500000)⟩, ⟨21,7,true,(43301/200000)⟩, ⟨22,7,false,(71549/125000)⟩, ⟨23,6,true,(31609/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(51433/125000)), ((63049/500000),(234953/500000)), ((17877/31250),(863307/1000000)), ((441819/1000000),(396343/500000)), ((17877/31250),(396343/500000)), ((57137/100000),(26907/31250)), ((31609/50000),(863307/1000000)), ((43301/200000),(71549/125000)), ((19483/62500),(280447/500000)), ((116113/200000),(26907/31250)), ((413617/500000),1), ((31/251),(558181/1000000)), ((63049/500000),(13373/31250)), ((185093/250000),1)]
def cutGroup4 : List Cut := [⟨24,8,true,(300753/1000000)⟩, ⟨25,8,true,(19483/62500)⟩, ⟨26,2,true,(17877/31250)⟩, ⟨27,2,false,(863307/1000000)⟩, ⟨28,12,true,(63049/500000)⟩, ⟨29,1,true,(63049/500000)⟩, ⟨30,3,false,(396343/500000)⟩, ⟨31,0,false,(51433/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126151/1000000),(51433/125000)), ((15819/125000),(206137/500000)), ((17877/31250),(863307/1000000)), ((266553/500000),(396343/500000)), ((17877/31250),(396343/500000)), ((57137/100000),(26907/31250)), ((31609/50000),(863307/1000000)), ((43301/200000),(114393/200000)), ((19483/62500),(280447/500000)), ((116113/200000),(26907/31250)), ((413617/500000),1), ((31/251),(31419/62500)), ((63049/500000),(11219/31250)), ((185093/250000),1)]
def cutGroup5 : List Cut := [⟨32,1,false,(206137/500000)⟩, ⟨32,3,true,(266553/500000)⟩, ⟨33,12,false,(11219/31250)⟩, ⟨34,7,false,(114393/200000)⟩, ⟨35,11,false,(51183/100000)⟩, ⟨36,0,true,(126151/1000000)⟩, ⟨37,1,true,(15819/125000)⟩, ⟨38,11,false,(31419/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126151/1000000),(48199/125000)), ((15819/125000),(206137/500000)), ((17877/31250),(863307/1000000)), ((266553/500000),(396343/500000)), ((288007/500000),(396343/500000)), ((601583/1000000),(26907/31250)), ((31609/50000),(863307/1000000)), ((43301/200000),(114393/200000)), ((19483/62500),(280447/500000)), ((116113/200000),(26907/31250)), ((413617/500000),1), ((126229/1000000),(31419/62500)), ((15819/125000),(34277/100000)), ((761143/1000000),1)]
def cutGroup6 : List Cut := [⟨2,0,false,(25637/62500)⟩, ⟨2,4,true,(288007/500000)⟩, ⟨2,12,false,(34277/100000)⟩, ⟨2,13,true,(761143/1000000)⟩, ⟨39,0,false,(48199/125000)⟩, ⟨39,5,true,(601583/1000000)⟩, ⟨40,12,true,(15819/125000)⟩, ⟨41,11,true,(126229/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126151/1000000),(48199/125000)), ((15819/125000),(206137/500000)), ((17877/31250),(826669/1000000)), ((266553/500000),(766737/1000000)), ((288007/500000),(743893/1000000)), ((601583/1000000),(26907/31250)), ((31609/50000),(863307/1000000)), ((43301/200000),(114393/200000)), ((19483/62500),(280447/500000)), ((116113/200000),(26907/31250)), ((864519/1000000),1), ((126229/1000000),(473263/1000000)), ((15819/125000),(34277/100000)), ((761143/1000000),1)]
def cutGroup7 : List Cut := [⟨5,11,false,(473263/1000000)⟩, ⟨6,2,false,(860457/1000000)⟩, ⟨7,2,false,(826669/1000000)⟩, ⟨7,10,true,(864519/1000000)⟩, ⟨8,4,false,(191491/250000)⟩, ⟨9,3,false,(383939/500000)⟩, ⟨10,4,false,(743893/1000000)⟩, ⟨11,3,false,(766737/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126151/1000000),(48199/125000)), ((15819/125000),(206137/500000)), ((17877/31250),(826669/1000000)), ((266553/500000),(766737/1000000)), ((288007/500000),(743893/1000000)), ((601583/1000000),(424677/500000)), ((31609/50000),(423869/500000)), ((43301/200000),(112149/200000)), ((19483/62500),(280447/500000)), ((328087/500000),(837923/1000000)), ((864519/1000000),1), ((126229/1000000),(473263/1000000)), ((15819/125000),(34277/100000)), ((39719/50000),1)]
def cutGroup8 : List Cut := [⟨12,5,false,(424677/500000)⟩, ⟨12,13,true,(39719/50000)⟩, ⟨14,6,false,(854803/1000000)⟩, ⟨15,7,false,(112149/200000)⟩, ⟨42,6,false,(423869/500000)⟩, ⟨17,9,false,(424677/500000)⟩, ⟨43,9,false,(837923/1000000)⟩, ⟨19,9,true,(328087/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((66417/500000),(48199/125000)), ((15819/125000),(206137/500000)), ((288007/500000),(826669/1000000)), ((266553/500000),(766737/1000000)), ((288007/500000),(743893/1000000)), ((601583/1000000),(424677/500000)), ((665929/1000000),(423869/500000)), ((137/625),(526603/1000000)), ((12591/40000),(249747/500000)), ((328087/500000),(837923/1000000)), ((864519/1000000),1), ((126229/1000000),(473263/1000000)), ((15819/125000),(34277/100000)), ((39719/50000),1)]
def cutGroup9 : List Cut := [⟨20,8,false,(249747/500000)⟩, ⟨21,7,true,(137/625)⟩, ⟨22,7,false,(526603/1000000)⟩, ⟨23,6,true,(665929/1000000)⟩, ⟨24,8,true,(313823/1000000)⟩, ⟨25,8,true,(12591/40000)⟩, ⟨26,2,true,(288007/500000)⟩, ⟨44,0,true,(66417/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((66417/500000),(185067/500000)), ((64897/500000),(91367/250000)), ((288007/500000),(826669/1000000)), ((135607/250000),(743893/1000000)), ((288007/500000),(743893/1000000)), ((601583/1000000),(424677/500000)), ((665929/1000000),(423869/500000)), ((137/625),(526603/1000000)), ((12591/40000),(249747/500000)), ((328087/500000),(837923/1000000)), ((864519/1000000),1), ((66417/500000),(473263/1000000)), ((64897/500000),(332817/1000000)), ((39719/50000),1)]
def cutGroup10 : List Cut := [⟨45,11,true,(66417/500000)⟩, ⟨28,12,true,(64897/500000)⟩, ⟨29,1,true,(64897/500000)⟩, ⟨30,3,false,(743893/1000000)⟩, ⟨31,0,false,(185067/500000)⟩, ⟨32,1,false,(91367/250000)⟩, ⟨32,3,true,(135607/250000)⟩, ⟨33,12,false,(332817/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((33363/250000),(17989/50000)), ((64953/500000),(91367/250000)), ((288007/500000),(826669/1000000)), ((135607/250000),(743893/1000000)), ((583501/1000000),(743893/1000000)), ((601583/1000000),(424677/500000)), ((665929/1000000),(423869/500000)), ((137/625),(262513/500000)), ((12591/40000),(249747/500000)), ((328087/500000),(837923/1000000)), ((864519/1000000),1), ((66417/500000),(453911/1000000)), ((64897/500000),(145093/500000)), ((406581/500000),1)]
def cutGroup11 : List Cut := [⟨34,7,false,(262513/500000)⟩, ⟨36,0,true,(33363/250000)⟩, ⟨37,1,true,(64953/500000)⟩, ⟨38,11,false,(453911/1000000)⟩, ⟨2,0,false,(17989/50000)⟩, ⟨2,4,true,(583501/1000000)⟩, ⟨2,12,false,(145093/500000)⟩, ⟨2,13,true,(406581/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((33363/250000),(342737/1000000)), ((64953/500000),(91367/250000)), ((576217/1000000),(159887/200000)), ((135607/250000),(743893/1000000)), ((583501/1000000),(743893/1000000)), ((640069/1000000),(424677/500000)), ((665929/1000000),(423869/500000)), ((137/625),(262513/500000)), ((12591/40000),(249747/500000)), ((328087/500000),(837923/1000000)), ((434573/500000),1), ((66737/500000),(211619/500000)), ((64953/500000),(145093/500000)), ((406581/500000),1)]
def cutGroup12 : List Cut := [⟨39,0,false,(342737/1000000)⟩, ⟨39,5,true,(640069/1000000)⟩, ⟨40,12,true,(64953/500000)⟩, ⟨41,11,true,(66737/500000)⟩, ⟨3,2,true,(576217/1000000)⟩, ⟨5,11,false,(211619/500000)⟩, ⟨7,2,false,(159887/200000)⟩, ⟨7,10,true,(434573/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((33363/250000),(342737/1000000)), ((64953/500000),(91367/250000)), ((576217/1000000),(159887/200000)), ((135607/250000),(737147/1000000)), ((583501/1000000),(365613/500000)), ((640069/1000000),(845341/1000000)), ((665929/1000000),(164423/200000)), ((137/625),(262513/500000)), ((12591/40000),(249747/500000)), ((328087/500000),(205951/250000)), ((434573/500000),1), ((66737/500000),(211619/500000)), ((64953/500000),(145093/500000)), ((207799/250000),1)]
def cutGroup13 : List Cut := [⟨9,3,false,(369187/500000)⟩, ⟨10,4,false,(365613/500000)⟩, ⟨11,3,false,(737147/1000000)⟩, ⟨12,5,false,(845341/1000000)⟩, ⟨12,13,true,(207799/250000)⟩, ⟨14,6,false,(105743/125000)⟩, ⟨42,6,false,(164423/200000)⟩, ⟨43,9,false,(205951/250000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((33363/250000),(342737/1000000)), ((64953/500000),(91367/250000)), ((583501/1000000),(159887/200000)), ((135607/250000),(737147/1000000)), ((583501/1000000),(365613/500000)), ((640069/1000000),(845341/1000000)), ((335433/500000),(164423/200000)), ((113233/500000),(239779/500000)), ((8041/25000),(475223/1000000)), ((684297/1000000),(205951/250000)), ((434573/500000),1), ((66737/500000),(211619/500000)), ((64953/500000),(145093/500000)), ((207799/250000),1)]
def cutGroup14 : List Cut := [⟨46,7,false,(504791/1000000)⟩, ⟨19,9,true,(684297/1000000)⟩, ⟨20,8,false,(475223/1000000)⟩, ⟨21,7,true,(113233/500000)⟩, ⟨22,7,false,(239779/500000)⟩, ⟨23,6,true,(335433/500000)⟩, ⟨24,8,true,(8041/25000)⟩, ⟨26,2,true,(583501/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨44,0,true,(138903/1000000)⟩, ⟨45,11,true,(138903/1000000)⟩, ⟨28,12,true,(65823/500000)⟩, ⟨29,1,true,(65823/500000)⟩, ⟨30,3,false,(365613/500000)⟩, ⟨32,1,false,(43483/125000)⟩, ⟨32,3,true,(17161/31250)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCFP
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (2,6,8) false, Bracket.fact (1,7,8) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-136979493357/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-967307907/3125000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-156941091953/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-71996749197/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-258609581037/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-8754522149/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-42872450217/125000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-34789421501/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((6874795813/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-142761467881/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1653861191/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,7) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-14077003817/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-37851067539/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-6622441183/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,7,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-54139/500000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-12446274057/125000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((4524247931/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((631969777/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (2,6,8) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht18 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,9,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨589, false, (140416666389/250000000000)⟩, ⟨489, false, (274758099669/500000000000)⟩, ⟨379, false, (70559928983/250000000000)⟩, ⟨135, false, (755776533579/1000000000000)⟩, ⟨349, false, (74690712423/100000000000)⟩, ⟨345, false, (416499/1000000)⟩, ⟨235, false, (667789/1000000)⟩, ⟨59, false, (25814826963/50000000000)⟩, ⟨15, false, (129141458247/250000000000)⟩, ⟨49, false, (403544680073/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨456, true, (24726038559/250000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (583501/1000000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (113477353621/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨69, true, (71996749197/250000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (597711653/6250000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (82146226743/250000000000)⟩, ⟨45, true, (186594871243/500000000000)⟩, ⟨13, true, (43373379833/250000000000)⟩, ⟨35, true, (583501/1000000)⟩, ⟨34, true, (378283701749/1000000000000)⟩, ⟨25, true, (38882003013/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (140416666389/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((140416666389/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (274758099669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((274758099669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (70559928983/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((70559928983/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (755776533579/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((755776533579/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (74690712423/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((74690712423/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (416499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((416499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (667789/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((667789/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (25814826963/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((25814826963/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (129141458247/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((129141458247/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (403544680073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((403544680073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (24726038559/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-24726038559/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (583501/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-583501/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (113477353621/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-113477353621/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (71996749197/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-71996749197/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (597711653/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-597711653/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (82146226743/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-82146226743/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (186594871243/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-186594871243/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (43373379833/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-43373379833/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (583501/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-583501/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (378283701749/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-378283701749/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,5) true (38882003013/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-38882003013/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨6,3,4,5,9⟩
def clause : Clause := [[(-1,[346, 569]), (-1,[356, 469]), (1,[369, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (-1,[369, 479]), (1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 4 6 7 9
def clause : Clause := [[(1,[467, 59]), (-1,[679, 45]), (-1,[479, 56]), (-1,[469, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 9 3 4 5 6
def clause : Clause := [[(-1,[345, 679]), (1,[456, 379]), (-1,[356, 479]), (-1,[346, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 8 9 0 5 1 7
def clause : Clause := [[(-1,[15, 789]), (-1,[157, 89]), (1,[17, 589]), (-1,[57, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [33, 32, 16], ⟨15, true, (281633/1000000)⟩⟩, ⟨.polynomial 1, [31, 30, 12], ⟨89, true, (236993/500000)⟩⟩, ⟨.polynomial 2, [28, 25, 23], ⟨345, true, (35613/125000)⟩⟩, ⟨.polynomial 2, [8, 29, 26], ⟨456, false, (230499/1000000)⟩⟩, ⟨.polynomial 3, [8, 30, 23], ⟨369, false, (93727/250000)⟩⟩, ⟨.polynomial 4, [43, 28, 42, 31, 10], ⟨36, true, (53689/250000)⟩⟩, ⟨.polynomial 5, [33, 29, 32, 30, 11], ⟨136, true, (256981/1000000)⟩⟩, ⟨.polynomial 6, [33, 22, 30, 26, 3], ⟨369, true, (225137/1000000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (225137/1000000)⟩, ⟨136, true, (256981/1000000)⟩, ⟨36, true, (53689/250000)⟩, ⟨369, false, (93727/250000)⟩, ⟨456, false, (230499/1000000)⟩, ⟨345, true, (35613/125000)⟩, ⟨89, true, (236993/500000)⟩, ⟨15, true, (281633/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [34, 23, 31, 27, 3], ⟨456, true, (138417/1000000)⟩⟩, ⟨.polynomial 7, [40, 26, 7, 29, 18], ⟨189, true, (195999/1000000)⟩⟩, ⟨.polynomial 8, [35, 22, 2, 28, 12], ⟨469, true, (151431/500000)⟩⟩, ⟨.polynomial 9, [36, 21, 33, 29, 12], ⟨379, true, (16467/100000)⟩⟩, ⟨.polynomial 10, [24, 47, 30, 46, 1, 45, 19], ⟨467, true, (45241/250000)⟩⟩, ⟨.polynomial 11, [53, 4, 50, 41, 52, 39, 19], ⟨46, true, (31903/250000)⟩⟩, ⟨.polynomial 12, [51, 27, 13, 2, 50, 28, 17], ⟨79, true, (9657/62500)⟩⟩, ⟨.polynomial 13, [12, 27, 38, 33, 41, 29, 17], ⟨456, true, (77583/500000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (77583/500000)⟩, ⟨79, true, (9657/62500)⟩, ⟨46, true, (31903/250000)⟩, ⟨467, true, (45241/250000)⟩, ⟨379, true, (16467/100000)⟩, ⟨469, true, (151431/500000)⟩, ⟨189, true, (195999/1000000)⟩, ⟨456, true, (138417/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def kept2 : List Endpoint := [⟨456, true, (77583/500000)⟩, ⟨79, true, (9657/62500)⟩, ⟨46, true, (31903/250000)⟩, ⟨467, true, (45241/250000)⟩, ⟨189, true, (195999/1000000)⟩, ⟨136, true, (256981/1000000)⟩, ⟨36, true, (53689/250000)⟩, ⟨456, false, (230499/1000000)⟩, ⟨345, true, (35613/125000)⟩, ⟨89, true, (236993/500000)⟩, ⟨15, true, (281633/1000000)⟩, ⟨589, false, (140416666389/250000000000)⟩, ⟨349, false, (74690712423/100000000000)⟩, ⟨59, false, (25814826963/50000000000)⟩, ⟨15, false, (129141458247/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked2 : references state1 [0, 1, 2, 3, 6, 9, 10, 12, 13, 14, 15, 16, 20, 23, 24, 26, 28, 30, 32, 34, 39, 41, 42, 49] = some kept2 := by decide +kernel

def steps2 : List Step := [⟨.polynomial 13, [8, 16, 20, 19, 22, 17, 7], ⟨379, true, (47499/250000)⟩⟩, ⟨.polynomial 14, [11, 16, 19, 10, 24, 5, 12], ⟨17, true, (157567/1000000)⟩⟩, ⟨.polynomial 15, [8, 4, 24], ⟨34, true, (54421/125000)⟩⟩, ⟨.polynomial 16, [25, 23, 3], ⟨345, true, (170583/500000)⟩⟩, ⟨.polynomial 17, [16, 3, 23], ⟨347, false, (57989/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [19, 23, 3, 28, 11, 25, 10], ⟨367, true, (72221/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [19, 23, 7, 29, 3, 2, 27], ⟨347, true, (42169/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,7, true⟩, [2, 10, 1, 29, 2], ⟨467, false, (22647/100000)⟩⟩]
def state2 : List Endpoint := [⟨467, false, (22647/100000)⟩, ⟨347, true, (42169/100000)⟩, ⟨367, true, (72221/500000)⟩, ⟨347, false, (57989/125000)⟩, ⟨345, true, (170583/500000)⟩, ⟨34, true, (54421/125000)⟩, ⟨17, true, (157567/1000000)⟩, ⟨379, true, (47499/250000)⟩] ++ kept2
theorem checked2 : replayWithCorners facts clauses kept2 steps2 = some state2 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨349, false, (74690712423/100000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨379, true, (47499/250000)⟩, ⟨347, true, (42169/100000)⟩, ⟨367, true, (72221/500000)⟩, ⟨467, false, (22647/100000)⟩, ⟨679, true, (93/1000)⟩]
def zeroTest : BaryTest := ⟨(3,4,9),7,6,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-66737639591/829896804700000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hkept2 := retain_endpoints hstate1 retainChecked2
  have hstate2 := replayWithCorners_sound hs hx hr hkept2 checked2
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate2 (⟨349, false, (74690712423/100000000000)⟩) (by decide +kernel), hstate2 (⟨479, true, (93/1000)⟩) (by decide +kernel), hstate2 (⟨379, true, (47499/250000)⟩) (by decide +kernel), hstate2 (⟨347, true, (42169/100000)⟩) (by decide +kernel), hstate2 (⟨367, true, (72221/500000)⟩) (by decide +kernel), hstate2 (⟨467, false, (22647/100000)⟩) (by decide +kernel), hstate2 (⟨679, true, (93/1000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmmm
