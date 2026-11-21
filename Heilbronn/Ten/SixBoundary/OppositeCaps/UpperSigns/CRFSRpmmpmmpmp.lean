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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmpmmpm

/-! The scalar contradiction of the CR/FS route Rpmmpmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmpmp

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15218828103/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((2663922688889/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((11963845829/1375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-86913453/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-201771120299/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-54562252545073/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  let tb14 := (Bracket.fact (6,2,9) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb6
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb18 := (Bracket.fact (8,9,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (250848947835373/346505500000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (85077295837503/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (9110724588651/50200000000000)⟩, ⟨37, true, (15218828103/100000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (88746273/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((88746273/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52053623017/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52053623017/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (81125613/172562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((81125613/172562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141184267/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141184267/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (250848947835373/346505500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((250848947835373/346505500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52053623017/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52053623017/63001000000))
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
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109815733/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109815733/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85077295837503/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85077295837503/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283997310639/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283997310639/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (9110724588651/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-9110724588651/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (15218828103/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15218828103/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (1,[36, 357]), (-1,[37, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(-1,[356, 379]), (1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(1,[135, 579]), (-1,[357, 159]), (-1,[359, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(-1,[357, 679]), (-1,[367, 579]), (1,[379, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,3,5,6,7⟩
def clause : Clause := [[(-1,[359, 679]), (-1,[369, 579]), (1,[379, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 5 9
def clause : Clause := [[(1,[35, 269]), (-1,[359, 26]), (-1,[59, 236]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 0 4 5 6
def clause : Clause := [[(-1,[45, 369]), (-1,[456, 39]), (1,[56, 349]), (-1,[46, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 3 4 5 9
def clause : Clause := [[(-1,[345, 689]), (-1,[459, 368]), (-1,[359, 468]), (1,[349, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 7 0 2 4 6
def clause : Clause := [[(-1,[24, 367]), (-1,[246, 37]), (-1,[46, 237]), (1,[26, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 7 2 4 6 8
def clause : Clause := [[(-1,[246, 378]), (-1,[468, 237]), (1,[268, 347]), (-1,[248, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (-1,[139, 567]), (1,[359, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (1,[567, 134]), (-1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 4 1 2 3 6 7
def clause : Clause := [[(-1,[236, 147]), (-1,[367, 124]), (1,[267, 134]), (-1,[237, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 44, 29], ⟨137, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [5, 46, 40], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [6, 39, 29], ⟨357, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [7, 47, 30], ⟨379, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [80, 71, 78, 76, 25], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 4, [81, 51, 0, 66, 24], ⟨123, true, (10833/100000)⟩⟩, ⟨.polynomial 5, [82, 49, 76, 67, 25], ⟨239, true, (65703/500000)⟩⟩, ⟨.polynomial 6, [79, 48, 78, 52, 4], ⟨36, true, (111841/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (111841/1000000)⟩, ⟨239, true, (65703/500000)⟩, ⟨123, true, (10833/100000)⟩, ⟨13, true, (54497/500000)⟩, ⟨379, false, (380989/1000000)⟩, ⟨357, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨137, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [54, 49, 53, 50, 5], ⟨136, true, (129087/1000000)⟩⟩, ⟨.polynomial 8, [54, 46, 52, 50, 6], ⟨369, true, (129087/1000000)⟩⟩, ⟨.polynomial 9, [82, 45, 77, 61, 15], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 10, [55, 39, 54, 40, 16], ⟨579, true, (103239/1000000)⟩⟩, ⟨.polynomial 11, [86, 58, 79, 6, 22], ⟨13, true, (56453/500000)⟩⟩, ⟨.polynomial 12, [70, 42, 68, 44, 16], ⟨127, true, (133653/1000000)⟩⟩, ⟨.polynomial 13, [64, 43, 60, 45, 17], ⟨137, true, (187081/1000000)⟩⟩, ⟨.polynomial 14, [63, 44, 59, 46, 14], ⟨457, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (102863/1000000)⟩, ⟨137, true, (187081/1000000)⟩, ⟨127, true, (133653/1000000)⟩, ⟨13, true, (56453/500000)⟩, ⟨579, true, (103239/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨369, true, (129087/1000000)⟩, ⟨136, true, (129087/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [60, 40, 57, 4, 12], ⟨567, true, (18661/200000)⟩⟩, ⟨.polynomial 16, [87, 45, 81, 60, 32], ⟨139, true, (61683/500000)⟩⟩, ⟨.polynomial 17, [61, 42, 8, 6, 16], ⟨379, true, (137337/1000000)⟩⟩, ⟨.polynomial 18, [63, 83, 7, 6, 0, 86, 23], ⟨17, true, (4033/40000)⟩⟩, ⟨.polynomial 19, [63, 93, 85, 80, 90, 74, 39], ⟨269, true, (1914/15625)⟩⟩, ⟨.polynomial 20, [10, 11, 55, 91, 90, 64, 27], ⟨56, true, (32753/250000)⟩⟩, ⟨.polynomial 21, [68, 91, 89, 71, 9, 56, 41], ⟨146, true, (115219/1000000)⟩⟩, ⟨.polynomial 22, [61, 51, 45, 69, 59, 52, 24], ⟨379, true, (140923/1000000)⟩⟩]
def state2 : List Endpoint := [⟨379, true, (140923/1000000)⟩, ⟨146, true, (115219/1000000)⟩, ⟨56, true, (32753/250000)⟩, ⟨269, true, (1914/15625)⟩, ⟨17, true, (4033/40000)⟩, ⟨379, true, (137337/1000000)⟩, ⟨139, true, (61683/500000)⟩, ⟨567, true, (18661/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [99, 53, 81, 90, 98, 8, 41], ⟨257, true, (105139/1000000)⟩⟩, ⟨.polynomial 24, [76, 48, 57, 65, 68, 55, 31], ⟨568, true, (102473/1000000)⟩⟩, ⟨.polynomial 25, [98, 52, 93, 2, 13, 14, 31], ⟨79, true, (28589/250000)⟩⟩, ⟨.polynomial 26, [19, 96, 76], ⟨34, true, (297841/1000000)⟩⟩, ⟨.polynomial 27, [94, 8, 57], ⟨15, true, (11473/40000)⟩⟩, ⟨.polynomial 28, [74, 70, 12], ⟨357, true, (55861/200000)⟩⟩, ⟨.polynomial 29, [34, 6, 18], ⟨357, false, (508827/1000000)⟩⟩, ⟨.polynomial 30, [15, 62, 60], ⟨145, true, (288863/1000000)⟩⟩]
def state3 : List Endpoint := [⟨145, true, (288863/1000000)⟩, ⟨357, false, (508827/1000000)⟩, ⟨357, true, (55861/200000)⟩, ⟨15, true, (11473/40000)⟩, ⟨34, true, (297841/1000000)⟩, ⟨79, true, (28589/250000)⟩, ⟨568, true, (102473/1000000)⟩, ⟨257, true, (105139/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [15, 20, 56], ⟨569, true, (36193/125000)⟩⟩, ⟨.polynomial 32, [71, 2], ⟨358, true, (140229/1000000)⟩⟩, ⟨.polynomial 33, [1, 36], ⟨469, true, (156483/1000000)⟩⟩, ⟨.polynomial 34, [6], ⟨13, true, (11473/40000)⟩⟩, ⟨.polynomial 35, [4], ⟨134, false, (711137/1000000)⟩⟩, ⟨.polynomial 36, [83], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 87, 107, 30, 104, 8, 22], ⟨567, true, (23061/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 84, 17, 31, 107, 86, 72], ⟨468, true, (22547/200000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (22547/200000)⟩, ⟨567, true, (23061/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (711137/1000000)⟩, ⟨13, true, (11473/40000)⟩, ⟨469, true, (156483/1000000)⟩, ⟨358, true, (140229/1000000)⟩, ⟨569, true, (36193/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 14, 103, 18, 116, 101, 99], ⟨236, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [56, 29, 14, 107, 114, 95, 20], ⟨267, true, (24289/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [57, 30, 15, 108, 111, 76, 7], ⟨467, true, (20389/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [55, 0, 1, 99, 102, 90, 81], ⟨368, true, (58447/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,8, true⟩, [54, 73, 30, 19, 53, 52], ⟨278, false, (37213/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, true⟩, [55, 74, 31, 20, 59, 7, 8], ⟨347, false, (640957/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [1, 71, 98, 4, 104, 30, 79], ⟨456, true, (58737/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 24, 38, 96, 123, 122, 121], ⟨26, true, (126763/1000000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (126763/1000000)⟩, ⟨456, true, (58737/500000)⟩, ⟨347, false, (640957/1000000)⟩, ⟨278, false, (37213/50000)⟩, ⟨368, true, (58447/500000)⟩, ⟨467, true, (20389/200000)⟩, ⟨267, true, (24289/250000)⟩, ⟨236, true, (22547/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨26, true, (126763/1000000)⟩, ⟨456, true, (58737/500000)⟩, ⟨347, false, (640957/1000000)⟩, ⟨368, true, (58447/500000)⟩, ⟨467, true, (20389/200000)⟩, ⟨236, true, (22547/200000)⟩, ⟨468, true, (22547/200000)⟩, ⟨567, true, (23061/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (711137/1000000)⟩, ⟨13, true, (11473/40000)⟩, ⟨358, true, (140229/1000000)⟩, ⟨569, true, (36193/125000)⟩, ⟨145, true, (288863/1000000)⟩, ⟨357, false, (508827/1000000)⟩, ⟨357, true, (55861/200000)⟩, ⟨15, true, (11473/40000)⟩, ⟨34, true, (297841/1000000)⟩, ⟨379, true, (140923/1000000)⟩, ⟨139, true, (61683/500000)⟩, ⟨137, true, (187081/1000000)⟩, ⟨127, true, (133653/1000000)⟩, ⟨239, true, (65703/500000)⟩, ⟨123, true, (10833/100000)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (85077295837503/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 24, 30, 33, 34, 41, 42, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 61, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 77, 79, 81, 89, 91, 93, 94, 95, 97, 99, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 114, 117, 120, 122, 124] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [2, 4, 50, 55, 23, 61, 21], ⟨126, true, (41099/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [30, 48, 21, 16, 57, 14], ⟨457, true, (52577/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [31, 49, 22, 17, 53, 48], ⟨579, true, (12909/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [17, 10, 53, 55, 56, 23], ⟨136, true, (80519/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [18, 11, 54, 56, 55, 22], ⟨369, true, (152601/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [33, 17, 0, 57, 15, 21, 71], ⟨16, true, (206811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [34, 18, 1, 58, 34], ⟨569, false, (126847/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [35, 4, 25, 22, 17, 23, 73], ⟨17, true, (155857/1000000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (155857/1000000)⟩, ⟨569, false, (126847/250000)⟩, ⟨16, true, (206811/1000000)⟩, ⟨369, true, (152601/1000000)⟩, ⟨136, true, (80519/500000)⟩, ⟨579, true, (12909/125000)⟩, ⟨457, true, (52577/500000)⟩, ⟨126, true, (41099/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [36, 5, 26, 23, 70, 40, 39], ⟨278, false, (734141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [36, 56, 57, 7, 26, 78, 19], ⟨37, true, (328797/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [37, 57, 58, 8, 18, 19], ⟨347, false, (32911/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,3, false⟩, [4, 54, 8, 18, 74, 16, 33], ⟨237, true, (147453/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [5, 55, 9, 19, 71, 11, 69], ⟨127, true, (38153/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [6, 56, 10, 20, 66, 9, 32], ⟨137, true, (117813/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [7, 57, 11, 21, 65, 9], ⟨379, true, (19783/125000)⟩⟩, ⟨.polynomial 37, [15, 83, 75], ⟨24, true, (312763/1000000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (312763/1000000)⟩, ⟨379, true, (19783/125000)⟩, ⟨137, true, (117813/500000)⟩, ⟨127, true, (38153/250000)⟩, ⟨237, true, (147453/1000000)⟩, ⟨347, false, (32911/62500)⟩, ⟨37, true, (328797/1000000)⟩, ⟨278, false, (734141/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [84, 81, 22], ⟨48, true, (59747/200000)⟩⟩, ⟨.polynomial 39, [84, 9, 64], ⟨15, true, (341857/1000000)⟩⟩, ⟨.polynomial 40, [23, 76, 70], ⟨235, true, (59747/200000)⟩⟩, ⟨.polynomial 41, [79, 77, 20], ⟨245, true, (151737/500000)⟩⟩, ⟨.polynomial 42, [72, 70, 27], ⟨357, true, (60261/200000)⟩⟩, ⟨.polynomial 2, [49, 6, 18], ⟨357, false, (491453/1000000)⟩⟩, ⟨.polynomial 43, [72, 25, 66], ⟨378, true, (151447/500000)⟩⟩, ⟨.polynomial 44, [21, 71, 70], ⟨145, true, (145577/500000)⟩⟩]
def state8 : List Endpoint := [⟨145, true, (145577/500000)⟩, ⟨378, true, (151447/500000)⟩, ⟨357, false, (491453/1000000)⟩, ⟨357, true, (60261/200000)⟩, ⟨245, true, (151737/500000)⟩, ⟨235, true, (59747/200000)⟩, ⟨15, true, (341857/1000000)⟩, ⟨48, true, (59747/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [95, 77, 34, 5, 63], ⟨123, true, (85697/500000)⟩⟩, ⟨.polynomial 45, [94, 44, 35, 76, 54], ⟨39, true, (37707/125000)⟩⟩, ⟨.polynomial 6, [95, 76, 16, 78, 4], ⟨36, true, (40613/250000)⟩⟩, ⟨.polynomial 7, [80, 77, 79, 13, 5], ⟨136, true, (175917/1000000)⟩⟩, ⟨.polynomial 8, [80, 13, 79, 78, 6], ⟨369, true, (161277/1000000)⟩⟩, ⟨.polynomial 46, [93, 78, 9, 83, 37], ⟨248, true, (120497/1000000)⟩⟩, ⟨.polynomial 47, [99, 76, 12, 81, 59], ⟨59, true, (326879/1000000)⟩⟩, ⟨.polynomial 48, [87, 78, 10, 7, 60], ⟨457, true, (14149/125000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (14149/125000)⟩, ⟨59, true, (326879/1000000)⟩, ⟨248, true, (120497/1000000)⟩, ⟨369, true, (161277/1000000)⟩, ⟨136, true, (175917/1000000)⟩, ⟨36, true, (40613/250000)⟩, ⟨39, true, (37707/125000)⟩, ⟨123, true, (85697/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [85, 81, 43, 8, 57], ⟨345, true, (12753/100000)⟩⟩, ⟨.polynomial 50, [84, 9, 41, 57, 62], ⟨459, true, (21419/200000)⟩⟩, ⟨.polynomial 10, [13, 80, 85, 81, 63], ⟨579, true, (52803/500000)⟩⟩, ⟨.polynomial 16, [9, 81, 101, 86, 70], ⟨139, true, (140299/1000000)⟩⟩, ⟨.polynomial 17, [87, 79, 7, 1, 29], ⟨379, true, (40193/250000)⟩⟩, ⟨.polynomial 51, [4, 31, 13, 10, 90, 105, 46], ⟨56, true, (194357/1000000)⟩⟩, ⟨.polynomial 19, [89, 38, 7, 43, 12, 96, 77], ⟨269, true, (8721/50000)⟩⟩, ⟨.polynomial 52, [23, 89, 99, 29, 107, 27, 28], ⟨26, true, (139349/1000000)⟩⟩]
def state10 : List Endpoint := [⟨26, true, (139349/1000000)⟩, ⟨269, true, (8721/50000)⟩, ⟨56, true, (194357/1000000)⟩, ⟨379, true, (40193/250000)⟩, ⟨139, true, (140299/1000000)⟩, ⟨579, true, (52803/500000)⟩, ⟨459, true, (21419/200000)⟩, ⟨345, true, (12753/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨26, true, (139349/1000000)⟩, ⟨269, true, (8721/50000)⟩, ⟨56, true, (194357/1000000)⟩, ⟨379, true, (40193/250000)⟩, ⟨139, true, (140299/1000000)⟩, ⟨579, true, (52803/500000)⟩, ⟨459, true, (21419/200000)⟩, ⟨345, true, (12753/100000)⟩, ⟨457, true, (14149/125000)⟩, ⟨248, true, (120497/1000000)⟩, ⟨369, true, (161277/1000000)⟩, ⟨136, true, (175917/1000000)⟩, ⟨36, true, (40613/250000)⟩, ⟨123, true, (85697/500000)⟩, ⟨378, true, (151447/500000)⟩, ⟨357, true, (60261/200000)⟩, ⟨245, true, (151737/500000)⟩, ⟨235, true, (59747/200000)⟩, ⟨15, true, (341857/1000000)⟩, ⟨48, true, (59747/200000)⟩, ⟨24, true, (312763/1000000)⟩, ⟨137, true, (117813/500000)⟩, ⟨127, true, (38153/250000)⟩, ⟨237, true, (147453/1000000)⟩, ⟨347, false, (32911/62500)⟩, ⟨278, false, (734141/1000000)⟩, ⟨456, true, (58737/500000)⟩, ⟨368, true, (58447/500000)⟩, ⟨468, true, (22547/200000)⟩, ⟨567, true, (23061/200000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (11473/40000)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 41, 43, 46, 47, 48, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [66, 14, 28, 23, 9, 58, 24], ⟨268, true, (13293/125000)⟩⟩, ⟨.polynomial 21, [62, 73, 19, 64, 32, 27, 48], ⟨146, true, (148351/1000000)⟩⟩, ⟨.polynomial 23, [22, 57, 69, 73, 76, 10, 47], ⟨257, true, (22117/200000)⟩⟩, ⟨.polynomial 54, [64, 54, 57, 61, 7, 32, 39], ⟨167, true, (29671/250000)⟩⟩, ⟨.polynomial 24, [11, 54, 10, 31, 63, 32, 42], ⟨568, true, (15523/125000)⟩⟩, ⟨.polynomial 25, [78, 58, 23, 8, 36, 10, 42], ⟨79, true, (19183/125000)⟩⟩, ⟨.polynomial 55, [6, 78, 72], ⟨24, true, (325349/1000000)⟩⟩, ⟨.polynomial 26, [19, 79, 70], ⟨34, true, (87113/250000)⟩⟩]
def state11 : List Endpoint := [⟨34, true, (87113/250000)⟩, ⟨24, true, (325349/1000000)⟩, ⟨79, true, (19183/125000)⟩, ⟨568, true, (15523/125000)⟩, ⟨167, true, (29671/250000)⟩, ⟨257, true, (22117/200000)⟩, ⟨146, true, (148351/1000000)⟩, ⟨268, true, (13293/125000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 56, [5, 30, 63], ⟨125, true, (356197/1000000)⟩⟩, ⟨.polynomial 29, [45, 12, 14], ⟨357, false, (486611/1000000)⟩⟩, ⟨.polynomial 57, [37, 20, 60], ⟨389, true, (371171/1000000)⟩⟩, ⟨.polynomial 30, [19, 67, 66], ⟨145, true, (37399/125000)⟩⟩, ⟨.polynomial 31, [41, 17, 63], ⟨569, true, (313911/1000000)⟩⟩, ⟨.polynomial 58, [30, 55], ⟨234, true, (48621/500000)⟩⟩, ⟨.polynomial 32, [28, 4], ⟨358, true, (4963/31250)⟩⟩, ⟨.polynomial 33, [2, 49], ⟨469, true, (42413/250000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (42413/250000)⟩, ⟨358, true, (4963/31250)⟩, ⟨234, true, (48621/500000)⟩, ⟨569, true, (313911/1000000)⟩, ⟨145, true, (37399/125000)⟩, ⟨389, true, (371171/1000000)⟩, ⟨357, false, (486611/1000000)⟩, ⟨125, true, (356197/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [34], ⟨13, true, (341857/1000000)⟩⟩, ⟨.polynomial 35, [5], ⟨134, false, (87601/125000)⟩⟩, ⟨.polynomial 36, [25], ⟨135, false, (87247/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 82, 91, 31, 90, 34, 27], ⟨567, true, (3763/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 80, 22, 32, 39, 82, 77], ⟨468, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 16, 90, 23, 96, 38, 89], ⟨236, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [65, 27, 16, 93, 22, 87, 23], ⟨267, true, (111889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 28, 17, 94, 95, 49, 7], ⟨467, true, (109491/1000000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (109491/1000000)⟩, ⟨267, true, (111889/1000000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨468, true, (114829/1000000)⟩, ⟨567, true, (3763/31250)⟩, ⟨135, false, (87247/100000)⟩, ⟨134, false, (87601/125000)⟩, ⟨13, true, (341857/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 8, 25, 90, 92, 86, 13], ⟨368, true, (24503/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [50, 77, 24, 2, 41, 33, 82], ⟨456, true, (122587/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 24, 37, 89, 101, 19, 100], ⟨26, true, (37831/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [51, 3, 85, 90, 40, 94, 49], ⟨126, true, (212469/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [9, 83, 49, 43, 58, 10], ⟨347, false, (259741/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [10, 84, 50, 44, 36, 17], ⟨457, true, (116919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [11, 85, 51, 45, 89, 84], ⟨579, true, (106093/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [21, 11, 89, 91, 92, 52], ⟨136, true, (44417/250000)⟩⟩]
def state14 : List Endpoint := [⟨136, true, (44417/250000)⟩, ⟨579, true, (106093/1000000)⟩, ⟨457, true, (116919/1000000)⟩, ⟨347, false, (259741/500000)⟩, ⟨126, true, (212469/1000000)⟩, ⟨26, true, (37831/250000)⟩, ⟨456, true, (122587/1000000)⟩, ⟨368, true, (24503/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨136, true, (44417/250000)⟩, ⟨579, true, (106093/1000000)⟩, ⟨457, true, (116919/1000000)⟩, ⟨347, false, (259741/500000)⟩, ⟨126, true, (212469/1000000)⟩, ⟨26, true, (37831/250000)⟩, ⟨456, true, (122587/1000000)⟩, ⟨368, true, (24503/200000)⟩, ⟨236, true, (114829/1000000)⟩, ⟨468, true, (114829/1000000)⟩, ⟨567, true, (3763/31250)⟩, ⟨135, false, (87247/100000)⟩, ⟨134, false, (87601/125000)⟩, ⟨13, true, (341857/1000000)⟩, ⟨358, true, (4963/31250)⟩, ⟨234, true, (48621/500000)⟩, ⟨569, true, (313911/1000000)⟩, ⟨357, false, (486611/1000000)⟩, ⟨125, true, (356197/1000000)⟩, ⟨34, true, (87113/250000)⟩, ⟨79, true, (19183/125000)⟩, ⟨167, true, (29671/250000)⟩, ⟨379, true, (40193/250000)⟩, ⟨139, true, (140299/1000000)⟩, ⟨345, true, (12753/100000)⟩, ⟨123, true, (85697/500000)⟩, ⟨357, true, (60261/200000)⟩, ⟨235, true, (59747/200000)⟩, ⟨15, true, (341857/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 26, 28, 35, 36, 39, 45, 47, 49, 50, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [17, 10, 54, 56, 55, 22], ⟨369, true, (81681/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [35, 17, 0, 57, 14, 29, 67], ⟨16, true, (50147/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [36, 18, 1, 58, 13, 52], ⟨156, false, (563943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [37, 19, 2, 59, 37], ⟨569, false, (496627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 5, 26, 30, 17, 32, 70], ⟨17, true, (45299/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [39, 6, 27, 31, 69, 42, 41], ⟨278, false, (364593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 57, 58, 8, 25, 75, 19], ⟨37, true, (187/500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 28, 17, 58, 34, 32, 15], ⟨237, true, (16561/100000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (16561/100000)⟩, ⟨37, true, (187/500)⟩, ⟨278, false, (364593/500000)⟩, ⟨17, true, (45299/250000)⟩, ⟨569, false, (496627/1000000)⟩, ⟨156, false, (563943/1000000)⟩, ⟨16, true, (50147/200000)⟩, ⟨369, true, (81681/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 55, 9, 18, 26, 12, 68], ⟨127, true, (2622/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 56, 10, 19, 66, 9, 32], ⟨137, true, (251969/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 57, 11, 20, 65, 9], ⟨379, true, (164859/1000000)⟩⟩, ⟨.polynomial 37, [16, 79, 73], ⟨24, true, (84331/250000)⟩⟩, ⟨.polynomial 38, [80, 77, 21], ⟨48, true, (300829/1000000)⟩⟩, ⟨.polynomial 39, [80, 8, 64], ⟨15, true, (91799/250000)⟩⟩, ⟨.polynomial 59, [81, 34, 15], ⟨59, true, (352557/1000000)⟩⟩, ⟨.polynomial 40, [23, 76, 71], ⟨235, true, (300829/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (300829/1000000)⟩, ⟨59, true, (352557/1000000)⟩, ⟨15, true, (91799/250000)⟩, ⟨48, true, (300829/1000000)⟩, ⟨24, true, (84331/250000)⟩, ⟨379, true, (164859/1000000)⟩, ⟨137, true, (251969/1000000)⟩, ⟨127, true, (2622/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [78, 77, 22], ⟨245, true, (308587/1000000)⟩⟩, ⟨.polynomial 42, [73, 71, 27], ⟨357, true, (19151/62500)⟩⟩, ⟨.polynomial 2, [52, 7, 19], ⟨357, false, (482037/1000000)⟩⟩, ⟨.polynomial 43, [73, 26, 67], ⟨378, true, (61703/200000)⟩⟩, ⟨.polynomial 44, [22, 72, 71], ⟨145, true, (302919/1000000)⟩⟩, ⟨.polynomial 4, [92, 78, 34, 5, 65], ⟨123, true, (23871/125000)⟩⟩, ⟨.polynomial 60, [66, 34, 35, 46, 79], ⟨34, false, (822273/1000000)⟩⟩, ⟨.polynomial 45, [92, 46, 36, 78, 34], ⟨39, true, (178551/500000)⟩⟩]
def state17 : List Endpoint := [⟨39, true, (178551/500000)⟩, ⟨34, false, (822273/1000000)⟩, ⟨123, true, (23871/125000)⟩, ⟨145, true, (302919/1000000)⟩, ⟨378, true, (61703/200000)⟩, ⟨357, false, (482037/1000000)⟩, ⟨357, true, (19151/62500)⟩, ⟨245, true, (308587/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [93, 78, 17, 80, 5], ⟨36, true, (87173/500000)⟩⟩, ⟨.polynomial 7, [82, 79, 81, 15, 6], ⟨136, true, (91253/500000)⟩⟩, ⟨.polynomial 8, [82, 15, 81, 80, 7], ⟨369, true, (1657/10000)⟩⟩, ⟨.polynomial 46, [42, 80, 10, 85, 56], ⟨248, true, (6167/50000)⟩⟩, ⟨.polynomial 48, [52, 79, 10, 7, 39], ⟨457, true, (5999/50000)⟩⟩, ⟨.polynomial 49, [86, 82, 43, 8, 60], ⟨345, true, (136341/1000000)⟩⟩, ⟨.polynomial 50, [85, 9, 59, 60, 41], ⟨459, true, (116947/1000000)⟩⟩, ⟨.polynomial 10, [13, 81, 86, 82, 42], ⟨579, true, (53319/500000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (53319/500000)⟩, ⟨459, true, (116947/1000000)⟩, ⟨345, true, (136341/1000000)⟩, ⟨457, true, (5999/50000)⟩, ⟨248, true, (6167/50000)⟩, ⟨369, true, (1657/10000)⟩, ⟨136, true, (91253/500000)⟩, ⟨36, true, (87173/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 16, [8, 82, 98, 87, 72], ⟨139, true, (9257/62500)⟩⟩, ⟨.polynomial 17, [88, 80, 6, 1, 29], ⟨379, true, (8277/50000)⟩⟩, ⟨.polynomial 51, [4, 32, 13, 9, 91, 102, 46], ⟨56, true, (54059/250000)⟩⟩, ⟨.polynomial 19, [90, 40, 20, 43, 11, 96, 79], ⟨269, true, (40779/200000)⟩⟩, ⟨.polynomial 61, [24, 10, 98, 49, 104, 14, 48], ⟨26, true, (79277/500000)⟩⟩, ⟨.polynomial 53, [99, 17, 46, 29, 9, 91, 40], ⟨268, true, (113919/1000000)⟩⟩, ⟨.polynomial 21, [95, 106, 24, 97, 51, 44, 82], ⟨146, true, (16041/100000)⟩⟩, ⟨.polynomial 23, [27, 90, 102, 106, 109, 10, 81], ⟨257, true, (114457/1000000)⟩⟩]
def state19 : List Endpoint := [⟨257, true, (114457/1000000)⟩, ⟨146, true, (16041/100000)⟩, ⟨268, true, (113919/1000000)⟩, ⟨26, true, (79277/500000)⟩, ⟨269, true, (40779/200000)⟩, ⟨56, true, (54059/250000)⟩, ⟨379, true, (8277/50000)⟩, ⟨139, true, (9257/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨257, true, (114457/1000000)⟩, ⟨146, true, (16041/100000)⟩, ⟨268, true, (113919/1000000)⟩, ⟨26, true, (79277/500000)⟩, ⟨269, true, (40779/200000)⟩, ⟨56, true, (54059/250000)⟩, ⟨379, true, (8277/50000)⟩, ⟨139, true, (9257/62500)⟩, ⟨579, true, (53319/500000)⟩, ⟨459, true, (116947/1000000)⟩, ⟨345, true, (136341/1000000)⟩, ⟨457, true, (5999/50000)⟩, ⟨369, true, (1657/10000)⟩, ⟨136, true, (91253/500000)⟩, ⟨36, true, (87173/500000)⟩, ⟨34, false, (822273/1000000)⟩, ⟨123, true, (23871/125000)⟩, ⟨378, true, (61703/200000)⟩, ⟨357, true, (19151/62500)⟩, ⟨245, true, (308587/1000000)⟩, ⟨235, true, (300829/1000000)⟩, ⟨15, true, (91799/250000)⟩, ⟨48, true, (300829/1000000)⟩, ⟨137, true, (251969/1000000)⟩, ⟨127, true, (2622/15625)⟩, ⟨278, false, (364593/500000)⟩, ⟨17, true, (45299/250000)⟩, ⟨347, false, (259741/500000)⟩, ⟨456, true, (122587/1000000)⟩, ⟨368, true, (24503/200000)⟩, ⟨468, true, (114829/1000000)⟩, ⟨567, true, (3763/31250)⟩, ⟨135, false, (87247/100000)⟩, ⟨13, true, (341857/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 23, 24, 26, 27, 30, 31, 34, 35, 43, 46, 47, 49, 50, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [10, 51, 9, 29, 60, 30, 40], ⟨568, true, (129123/1000000)⟩⟩, ⟨.polynomial 25, [75, 55, 22, 7, 34, 9, 33], ⟨79, true, (83957/500000)⟩⟩, ⟨.polynomial 55, [5, 75, 69], ⟨24, true, (172277/500000)⟩⟩, ⟨.polynomial 26, [17, 76, 67], ⟨34, true, (180173/500000)⟩⟩, ⟨.polynomial 56, [4, 28, 60], ⟨125, true, (75053/200000)⟩⟩, ⟨.polynomial 29, [44, 11, 13], ⟨357, false, (480811/1000000)⟩⟩, ⟨.polynomial 57, [35, 18, 57], ⟨389, true, (76243/200000)⟩⟩, ⟨.polynomial 30, [18, 64, 63], ⟨145, true, (15299/50000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (15299/50000)⟩, ⟨389, true, (76243/200000)⟩, ⟨357, false, (480811/1000000)⟩, ⟨125, true, (75053/200000)⟩, ⟨34, true, (180173/500000)⟩, ⟨24, true, (172277/500000)⟩, ⟨79, true, (83957/500000)⟩, ⟨568, true, (129123/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [39, 16, 60], ⟨569, true, (160027/500000)⟩⟩, ⟨.polynomial 58, [29, 53], ⟨234, true, (97923/1000000)⟩⟩, ⟨.polynomial 32, [27, 4], ⟨358, true, (20439/125000)⟩⟩, ⟨.polynomial 33, [2, 48], ⟨469, true, (43243/250000)⟩⟩, ⟨.polynomial 34, [33], ⟨13, true, (91799/250000)⟩⟩, ⟨.polynomial 35, [5], ⟨134, false, (34701/50000)⟩⟩, ⟨.polynomial 36, [24], ⟨135, false, (863659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [30, 79, 88, 29, 87, 33, 26], ⟨567, true, (61429/500000)⟩⟩]
def state21 : List Endpoint := [⟨567, true, (61429/500000)⟩, ⟨135, false, (863659/1000000)⟩, ⟨134, false, (34701/50000)⟩, ⟨13, true, (91799/250000)⟩, ⟨469, true, (43243/250000)⟩, ⟨358, true, (20439/125000)⟩, ⟨234, true, (97923/1000000)⟩, ⟨569, true, (160027/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [31, 80, 89, 30, 42, 39, 73], ⟨167, true, (60477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [66, 78, 22, 31, 39, 80, 75], ⟨468, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 17, 88, 23, 94, 38, 87], ⟨236, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 27, 17, 91, 22, 85, 23], ⟨267, true, (59609/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [65, 28, 18, 92, 93, 48, 8], ⟨467, true, (27949/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 9, 25, 88, 90, 84, 14], ⟨368, true, (6179/50000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [47, 75, 24, 2, 41, 33, 80], ⟨456, true, (12471/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 24, 36, 87, 99, 20, 98], ⟨26, true, (3183/20000)⟩⟩]
def state22 : List Endpoint := [⟨26, true, (3183/20000)⟩, ⟨456, true, (12471/100000)⟩, ⟨368, true, (6179/50000)⟩, ⟨467, true, (27949/250000)⟩, ⟨267, true, (59609/500000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨468, true, (115051/1000000)⟩, ⟨167, true, (60477/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [51, 3, 83, 88, 40, 92, 48], ⟨126, true, (226787/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [10, 81, 48, 43, 59, 11], ⟨347, false, (126521/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [11, 82, 49, 44, 36, 18], ⟨457, true, (123239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [12, 83, 50, 45, 87, 82], ⟨579, true, (53863/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [22, 12, 87, 89, 90, 51], ⟨136, true, (45743/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [23, 13, 88, 90, 89, 35], ⟨369, true, (83127/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [69, 21, 0, 91, 17, 51, 101], ⟨16, true, (135043/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [70, 22, 1, 92, 16, 86], ⟨156, false, (110963/200000)⟩⟩]
def state23 : List Endpoint := [⟨156, false, (110963/200000)⟩, ⟨16, true, (135043/500000)⟩, ⟨369, true, (83127/500000)⟩, ⟨136, true, (45743/250000)⟩, ⟨579, true, (53863/500000)⟩, ⟨457, true, (123239/1000000)⟩, ⟨347, false, (126521/250000)⟩, ⟨126, true, (226787/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨156, false, (110963/200000)⟩, ⟨16, true, (135043/500000)⟩, ⟨369, true, (83127/500000)⟩, ⟨136, true, (45743/250000)⟩, ⟨579, true, (53863/500000)⟩, ⟨457, true, (123239/1000000)⟩, ⟨347, false, (126521/250000)⟩, ⟨126, true, (226787/1000000)⟩, ⟨26, true, (3183/20000)⟩, ⟨456, true, (12471/100000)⟩, ⟨368, true, (6179/50000)⟩, ⟨236, true, (115051/1000000)⟩, ⟨468, true, (115051/1000000)⟩, ⟨167, true, (60477/500000)⟩, ⟨567, true, (61429/500000)⟩, ⟨135, false, (863659/1000000)⟩, ⟨134, false, (34701/50000)⟩, ⟨13, true, (91799/250000)⟩, ⟨358, true, (20439/125000)⟩, ⟨234, true, (97923/1000000)⟩, ⟨569, true, (160027/500000)⟩, ⟨125, true, (75053/200000)⟩, ⟨34, true, (180173/500000)⟩, ⟨79, true, (83957/500000)⟩, ⟨146, true, (16041/100000)⟩, ⟨379, true, (8277/50000)⟩, ⟨139, true, (9257/62500)⟩, ⟨345, true, (136341/1000000)⟩, ⟨123, true, (23871/125000)⟩, ⟨357, true, (19151/62500)⟩, ⟨235, true, (300829/1000000)⟩, ⟨15, true, (91799/250000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 28, 30, 33, 38, 39, 42, 48, 50, 52, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [37, 20, 2, 59, 37], ⟨569, false, (98747/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 5, 26, 30, 18, 32, 69], ⟨17, true, (48127/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [39, 6, 27, 31, 68, 42, 41], ⟨278, false, (363383/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 57, 58, 8, 25, 74, 20], ⟨37, true, (194921/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 17, 18, 58, 34, 32, 15], ⟨237, true, (172363/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 55, 9, 19, 26, 12, 68], ⟨127, true, (175357/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 56, 10, 20, 66, 9, 32], ⟨137, true, (258541/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 57, 11, 21, 65, 9], ⟨379, true, (41749/250000)⟩⟩]
def state24 : List Endpoint := [⟨379, true, (41749/250000)⟩, ⟨137, true, (258541/1000000)⟩, ⟨127, true, (175357/1000000)⟩, ⟨237, true, (172363/1000000)⟩, ⟨37, true, (194921/500000)⟩, ⟨278, false, (363383/500000)⟩, ⟨17, true, (48127/250000)⟩, ⟨569, false, (98747/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [16, 78, 73], ⟨24, true, (6903/20000)⟩⟩, ⟨.polynomial 38, [79, 76, 21], ⟨48, true, (301051/1000000)⟩⟩, ⟨.polynomial 39, [79, 8, 64], ⟨15, true, (94627/250000)⟩⟩, ⟨.polynomial 59, [80, 34, 15], ⟨59, true, (1152/3125)⟩⟩, ⟨.polynomial 40, [23, 76, 71], ⟨235, true, (301051/1000000)⟩⟩, ⟨.polynomial 41, [78, 77, 22], ⟨245, true, (31071/100000)⟩⟩, ⟨.polynomial 62, [79, 21, 38], ⟨124, true, (480197/1000000)⟩⟩, ⟨.polynomial 42, [74, 72, 29], ⟨357, true, (154429/500000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (154429/500000)⟩, ⟨124, true, (480197/1000000)⟩, ⟨245, true, (31071/100000)⟩, ⟨235, true, (301051/1000000)⟩, ⟨59, true, (1152/3125)⟩, ⟨15, true, (94627/250000)⟩, ⟨48, true, (301051/1000000)⟩, ⟨24, true, (6903/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 2, [53, 8, 20], ⟨357, false, (478267/1000000)⟩⟩, ⟨.polynomial 43, [74, 27, 68], ⟨378, true, (15479/50000)⟩⟩, ⟨.polynomial 44, [23, 73, 72], ⟨145, true, (309239/1000000)⟩⟩, ⟨.polynomial 4, [92, 79, 36, 6, 66], ⟨123, true, (99879/500000)⟩⟩, ⟨.polynomial 60, [67, 36, 37, 47, 80], ⟨34, false, (402191/500000)⟩⟩, ⟨.polynomial 45, [92, 47, 38, 79, 36], ⟨39, true, (192949/500000)⟩⟩, ⟨.polynomial 6, [93, 79, 18, 81, 5], ⟨36, true, (178801/1000000)⟩⟩, ⟨.polynomial 7, [83, 80, 82, 16, 6], ⟨136, true, (185223/1000000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (185223/1000000)⟩, ⟨36, true, (178801/1000000)⟩, ⟨39, true, (192949/500000)⟩, ⟨34, false, (402191/500000)⟩, ⟨123, true, (99879/500000)⟩, ⟨145, true, (309239/1000000)⟩, ⟨378, true, (15479/50000)⟩, ⟨357, false, (478267/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [83, 16, 82, 81, 7], ⟨369, true, (83711/500000)⟩⟩, ⟨.polynomial 46, [44, 81, 11, 86, 57], ⟨248, true, (3881/31250)⟩⟩, ⟨.polynomial 48, [53, 80, 10, 7, 41], ⟨457, true, (12527/100000)⟩⟩, ⟨.polynomial 49, [87, 83, 45, 8, 61], ⟨345, true, (69657/500000)⟩⟩, ⟨.polynomial 50, [86, 9, 60, 61, 43], ⟨459, true, (123219/1000000)⟩⟩, ⟨.polynomial 10, [13, 82, 87, 83, 44], ⟨579, true, (107989/1000000)⟩⟩, ⟨.polynomial 16, [8, 83, 98, 88, 73], ⟨139, true, (152169/1000000)⟩⟩, ⟨.polynomial 17, [89, 81, 6, 1, 30], ⟨379, true, (8367/50000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (8367/50000)⟩, ⟨139, true, (152169/1000000)⟩, ⟨579, true, (107989/1000000)⟩, ⟨459, true, (123219/1000000)⟩, ⟨345, true, (69657/500000)⟩, ⟨457, true, (12527/100000)⟩, ⟨248, true, (3881/31250)⟩, ⟨369, true, (83711/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [4, 33, 13, 9, 92, 102, 48], ⟨56, true, (113441/500000)⟩⟩, ⟨.polynomial 19, [91, 41, 21, 44, 11, 97, 80], ⟨269, true, (215347/1000000)⟩⟩, ⟨.polynomial 61, [25, 10, 99, 51, 104, 14, 50], ⟨26, true, (21011/125000)⟩⟩, ⟨.polynomial 53, [100, 17, 47, 30, 9, 92, 41], ⟨268, true, (23779/200000)⟩⟩, ⟨.polynomial 63, [95, 91, 93, 17, 20, 60, 52], ⟨567, true, (125287/1000000)⟩⟩, ⟨.polynomial 21, [97, 107, 26, 99, 54, 46, 84], ⟨146, true, (166043/1000000)⟩⟩, ⟨.polynomial 23, [29, 92, 23, 107, 110, 11, 83], ⟨257, true, (3669/31250)⟩⟩, ⟨.polynomial 24, [11, 88, 10, 49, 97, 51, 77], ⟨568, true, (130733/1000000)⟩⟩]
def state28 : List Endpoint := [⟨568, true, (130733/1000000)⟩, ⟨257, true, (3669/31250)⟩, ⟨146, true, (166043/1000000)⟩, ⟨567, true, (125287/1000000)⟩, ⟨268, true, (23779/200000)⟩, ⟨26, true, (21011/125000)⟩, ⟨269, true, (215347/1000000)⟩, ⟨56, true, (113441/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨568, true, (130733/1000000)⟩, ⟨257, true, (3669/31250)⟩, ⟨146, true, (166043/1000000)⟩, ⟨567, true, (125287/1000000)⟩, ⟨268, true, (23779/200000)⟩, ⟨26, true, (21011/125000)⟩, ⟨269, true, (215347/1000000)⟩, ⟨56, true, (113441/500000)⟩, ⟨379, true, (8367/50000)⟩, ⟨139, true, (152169/1000000)⟩, ⟨579, true, (107989/1000000)⟩, ⟨345, true, (69657/500000)⟩, ⟨457, true, (12527/100000)⟩, ⟨369, true, (83711/500000)⟩, ⟨136, true, (185223/1000000)⟩, ⟨36, true, (178801/1000000)⟩, ⟨34, false, (402191/500000)⟩, ⟨123, true, (99879/500000)⟩, ⟨378, true, (15479/50000)⟩, ⟨245, true, (31071/100000)⟩, ⟨235, true, (301051/1000000)⟩, ⟨15, true, (94627/250000)⟩, ⟨48, true, (301051/1000000)⟩, ⟨137, true, (258541/1000000)⟩, ⟨127, true, (175357/1000000)⟩, ⟨278, false, (363383/500000)⟩, ⟨17, true, (48127/250000)⟩, ⟨347, false, (126521/250000)⟩, ⟨126, true, (226787/1000000)⟩, ⟨456, true, (12471/100000)⟩, ⟨368, true, (6179/50000)⟩, ⟨135, false, (863659/1000000)⟩, ⟨13, true, (91799/250000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22, 26, 27, 29, 30, 33, 34, 37, 38, 46, 47, 49, 50, 55, 57, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 25, [71, 52, 21, 8, 32, 10, 31], ⟨79, true, (176287/1000000)⟩⟩, ⟨.polynomial 55, [6, 71, 66], ⟨24, true, (44261/125000)⟩⟩, ⟨.polynomial 26, [17, 72, 64], ⟨34, true, (364801/1000000)⟩⟩, ⟨.polynomial 64, [68, 31, 5], ⟨124, true, (48583/100000)⟩⟩, ⟨.polynomial 56, [5, 28, 58], ⟨125, true, (77153/200000)⟩⟩, ⟨.polynomial 65, [67, 19, 7], ⟨134, true, (222133/500000)⟩⟩, ⟨.polynomial 28, [65, 63, 9], ⟨357, true, (311287/1000000)⟩⟩, ⟨.polynomial 29, [44, 15, 17], ⟨357, false, (23883/50000)⟩⟩]
def state29 : List Endpoint := [⟨357, false, (23883/50000)⟩, ⟨357, true, (311287/1000000)⟩, ⟨134, true, (222133/500000)⟩, ⟨125, true, (77153/200000)⟩, ⟨124, true, (48583/100000)⟩, ⟨34, true, (364801/1000000)⟩, ⟨24, true, (44261/125000)⟩, ⟨79, true, (176287/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 57, [38, 21, 57], ⟨389, true, (192001/500000)⟩⟩, ⟨.polynomial 30, [21, 64, 63], ⟨145, true, (31127/100000)⟩⟩, ⟨.polynomial 31, [13, 20, 60], ⟨569, true, (81569/250000)⟩⟩, ⟨.polynomial 58, [31, 53], ⟨234, true, (24499/250000)⟩⟩, ⟨.polynomial 32, [30, 4], ⟨358, true, (16503/100000)⟩⟩, ⟨.polynomial 33, [2, 49], ⟨469, true, (88167/500000)⟩⟩, ⟨.polynomial 34, [35], ⟨13, true, (94627/250000)⟩⟩, ⟨.polynomial 35, [5], ⟨134, false, (68873/100000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (68873/100000)⟩, ⟨13, true, (94627/250000)⟩, ⟨469, true, (88167/500000)⟩, ⟨358, true, (16503/100000)⟩, ⟨234, true, (24499/250000)⟩, ⟨569, true, (81569/250000)⟩, ⟨145, true, (31127/100000)⟩, ⟨389, true, (192001/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [10], ⟨145, false, (277867/500000)⟩⟩, ⟨.polynomial 36, [28], ⟨135, false, (430343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [34, 80, 88, 33, 87, 11, 30], ⟨567, true, (12541/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [35, 81, 89, 34, 45, 42, 74], ⟨167, true, (30911/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 79, 27, 35, 42, 81, 76], ⟨468, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 21, 88, 28, 94, 41, 87], ⟨236, true, (4603/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [65, 32, 21, 91, 27, 86, 28], ⟨267, true, (61263/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [66, 33, 22, 92, 93, 52, 9], ⟨467, true, (28303/250000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (28303/250000)⟩, ⟨267, true, (61263/500000)⟩, ⟨236, true, (4603/40000)⟩, ⟨468, true, (4603/40000)⟩, ⟨167, true, (30911/250000)⟩, ⟨567, true, (12541/100000)⟩, ⟨135, false, (430343/500000)⟩, ⟨145, false, (277867/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 10, 30, 89, 90, 85, 15], ⟨368, true, (30969/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [50, 76, 29, 2, 44, 37, 81], ⟨456, true, (63069/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [53, 2, 83, 88, 43, 22, 50], ⟨126, true, (237869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [9, 81, 50, 20, 60, 11], ⟨347, false, (499343/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [10, 82, 51, 21, 39, 18], ⟨457, true, (127631/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [11, 83, 52, 22, 87, 82], ⟨579, true, (6789/62500)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [22, 11, 87, 89, 90, 53], ⟨136, true, (92729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [23, 12, 88, 90, 89, 39], ⟨369, true, (83851/500000)⟩⟩]
def state32 : List Endpoint := [⟨369, true, (83851/500000)⟩, ⟨136, true, (92729/500000)⟩, ⟨579, true, (6789/62500)⟩, ⟨457, true, (127631/1000000)⟩, ⟨347, false, (499343/1000000)⟩, ⟨126, true, (237869/1000000)⟩, ⟨456, true, (63069/500000)⟩, ⟨368, true, (30969/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨369, true, (83851/500000)⟩, ⟨136, true, (92729/500000)⟩, ⟨579, true, (6789/62500)⟩, ⟨457, true, (127631/1000000)⟩, ⟨347, false, (499343/1000000)⟩, ⟨126, true, (237869/1000000)⟩, ⟨456, true, (63069/500000)⟩, ⟨368, true, (30969/250000)⟩, ⟨236, true, (4603/40000)⟩, ⟨468, true, (4603/40000)⟩, ⟨167, true, (30911/250000)⟩, ⟨567, true, (12541/100000)⟩, ⟨135, false, (430343/500000)⟩, ⟨145, false, (277867/500000)⟩, ⟨134, false, (68873/100000)⟩, ⟨13, true, (94627/250000)⟩, ⟨358, true, (16503/100000)⟩, ⟨234, true, (24499/250000)⟩, ⟨569, true, (81569/250000)⟩, ⟨357, true, (311287/1000000)⟩, ⟨125, true, (77153/200000)⟩, ⟨34, true, (364801/1000000)⟩, ⟨24, true, (44261/125000)⟩, ⟨79, true, (176287/1000000)⟩, ⟨146, true, (166043/1000000)⟩, ⟨26, true, (21011/125000)⟩, ⟨379, true, (8367/50000)⟩, ⟨139, true, (152169/1000000)⟩, ⟨345, true, (69657/500000)⟩, ⟨123, true, (99879/500000)⟩, ⟨235, true, (301051/1000000)⟩, ⟨15, true, (94627/250000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (88746273/251000000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 25, 27, 29, 30, 31, 34, 37, 40, 41, 43, 49, 52, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [36, 18, 0, 58, 15, 31, 67], ⟨16, true, (2803/10000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [37, 19, 1, 59, 13, 53], ⟨156, false, (551211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [38, 20, 2, 60, 38], ⟨569, false, (492287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 5, 29, 22, 18, 34, 70], ⟨17, true, (49409/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [40, 6, 30, 23, 69, 43, 42], ⟨278, false, (72549/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 58, 59, 8, 26, 75, 20], ⟨37, true, (395539/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 16, 17, 59, 36, 35, 14], ⟨237, true, (88029/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 56, 9, 18, 27, 12, 69], ⟨127, true, (180273/1000000)⟩⟩]
def state33 : List Endpoint := [⟨127, true, (180273/1000000)⟩, ⟨237, true, (88029/500000)⟩, ⟨37, true, (395539/1000000)⟩, ⟨278, false, (72549/100000)⟩, ⟨17, true, (49409/250000)⟩, ⟨569, false, (492287/1000000)⟩, ⟨156, false, (551211/1000000)⟩, ⟨16, true, (2803/10000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 57, 10, 19, 67, 9, 35], ⟨137, true, (261873/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 58, 11, 20, 66, 9], ⟨379, true, (16811/100000)⟩⟩, ⟨.polynomial 38, [79, 76, 19], ⟨48, true, (12043/40000)⟩⟩, ⟨.polynomial 39, [79, 7, 64], ⟨15, true, (95909/250000)⟩⟩, ⟨.polynomial 59, [80, 35, 14], ⟨59, true, (377911/1000000)⟩⟩, ⟨.polynomial 40, [21, 76, 71], ⟨235, true, (12043/40000)⟩⟩, ⟨.polynomial 41, [78, 77, 20], ⟨245, true, (156069/500000)⟩⟩, ⟨.polynomial 62, [79, 20, 39], ⟨124, true, (31057/62500)⟩⟩]
def state34 : List Endpoint := [⟨124, true, (31057/62500)⟩, ⟨245, true, (156069/500000)⟩, ⟨235, true, (12043/40000)⟩, ⟨59, true, (377911/1000000)⟩, ⟨15, true, (95909/250000)⟩, ⟨48, true, (12043/40000)⟩, ⟨379, true, (16811/100000)⟩, ⟨137, true, (261873/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [77, 17, 40], ⟨134, true, (444501/1000000)⟩⟩, ⟨.polynomial 42, [75, 73, 28], ⟨357, true, (31141/100000)⟩⟩, ⟨.polynomial 2, [54, 8, 20], ⟨357, false, (95251/200000)⟩⟩, ⟨.polynomial 43, [75, 26, 69], ⟨378, true, (77469/250000)⟩⟩, ⟨.polynomial 44, [23, 74, 73], ⟨145, true, (313631/1000000)⟩⟩, ⟨.polynomial 4, [93, 80, 36, 7, 67], ⟨123, true, (203653/1000000)⟩⟩, ⟨.polynomial 60, [68, 36, 37, 50, 81], ⟨34, false, (793857/1000000)⟩⟩, ⟨.polynomial 45, [93, 50, 38, 80, 35], ⟨39, true, (398849/1000000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (398849/1000000)⟩, ⟨34, false, (793857/1000000)⟩, ⟨123, true, (203653/1000000)⟩, ⟨145, true, (313631/1000000)⟩, ⟨378, true, (77469/250000)⟩, ⟨357, false, (95251/200000)⟩, ⟨357, true, (31141/100000)⟩, ⟨134, true, (444501/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 6, [94, 80, 18, 82, 5], ⟨36, true, (180669/1000000)⟩⟩, ⟨.polynomial 7, [84, 81, 83, 16, 6], ⟨136, true, (5833/31250)⟩⟩, ⟨.polynomial 8, [84, 16, 83, 82, 7], ⟨369, true, (168347/1000000)⟩⟩, ⟨.polynomial 46, [44, 82, 12, 87, 59], ⟨248, true, (15581/125000)⟩⟩, ⟨.polynomial 67, [11, 83, 88, 7, 60], ⟨148, true, (57603/250000)⟩⟩, ⟨.polynomial 48, [57, 82, 11, 8, 41], ⟨457, true, (12853/100000)⟩⟩, ⟨.polynomial 49, [89, 85, 46, 9, 64], ⟨345, true, (140759/1000000)⟩⟩, ⟨.polynomial 50, [88, 10, 63, 64, 43], ⟨459, true, (63593/500000)⟩⟩]
def state36 : List Endpoint := [⟨459, true, (63593/500000)⟩, ⟨345, true, (140759/1000000)⟩, ⟨457, true, (12853/100000)⟩, ⟨148, true, (57603/250000)⟩, ⟨248, true, (15581/125000)⟩, ⟨369, true, (168347/1000000)⟩, ⟨136, true, (5833/31250)⟩, ⟨36, true, (180669/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 10, [14, 84, 89, 85, 44], ⟨579, true, (108637/1000000)⟩⟩, ⟨.polynomial 16, [9, 85, 100, 90, 75], ⟨139, true, (76997/500000)⟩⟩, ⟨.polynomial 17, [91, 83, 7, 1, 31], ⟨379, true, (2629/15625)⟩⟩, ⟨.polynomial 51, [4, 34, 14, 10, 94, 104, 49], ⟨56, true, (23327/100000)⟩⟩, ⟨.polynomial 19, [93, 61, 23, 44, 12, 99, 82], ⟨269, true, (112513/500000)⟩⟩, ⟨.polynomial 61, [59, 11, 101, 52, 106, 15, 51], ⟨26, true, (43643/250000)⟩⟩, ⟨.polynomial 68, [17, 45, 9, 96, 93, 12, 72], ⟨346, true, (46983/500000)⟩⟩, ⟨.polynomial 53, [103, 19, 48, 32, 11, 95, 43], ⟨268, true, (243/2000)⟩⟩]
def state37 : List Endpoint := [⟨268, true, (243/2000)⟩, ⟨346, true, (46983/500000)⟩, ⟨26, true, (43643/250000)⟩, ⟨269, true, (112513/500000)⟩, ⟨56, true, (23327/100000)⟩, ⟨379, true, (2629/15625)⟩, ⟨139, true, (76997/500000)⟩, ⟨579, true, (108637/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨268, true, (243/2000)⟩, ⟨346, true, (46983/500000)⟩, ⟨26, true, (43643/250000)⟩, ⟨269, true, (112513/500000)⟩, ⟨56, true, (23327/100000)⟩, ⟨379, true, (2629/15625)⟩, ⟨139, true, (76997/500000)⟩, ⟨579, true, (108637/1000000)⟩, ⟨459, true, (63593/500000)⟩, ⟨345, true, (140759/1000000)⟩, ⟨457, true, (12853/100000)⟩, ⟨369, true, (168347/1000000)⟩, ⟨136, true, (5833/31250)⟩, ⟨36, true, (180669/1000000)⟩, ⟨34, false, (793857/1000000)⟩, ⟨123, true, (203653/1000000)⟩, ⟨145, true, (313631/1000000)⟩, ⟨378, true, (77469/250000)⟩, ⟨357, true, (31141/100000)⟩, ⟨124, true, (31057/62500)⟩, ⟨245, true, (156069/500000)⟩, ⟨235, true, (12043/40000)⟩, ⟨15, true, (95909/250000)⟩, ⟨48, true, (12043/40000)⟩, ⟨137, true, (261873/1000000)⟩, ⟨127, true, (180273/1000000)⟩, ⟨237, true, (88029/500000)⟩, ⟨278, false, (72549/100000)⟩, ⟨17, true, (49409/250000)⟩, ⟨347, false, (499343/1000000)⟩, ⟨126, true, (237869/1000000)⟩, ⟨456, true, (63069/500000)⟩, ⟨368, true, (30969/250000)⟩, ⟨236, true, (4603/40000)⟩, ⟨468, true, (4603/40000)⟩, ⟨135, false, (430343/500000)⟩, ⟨134, false, (68873/100000)⟩, ⟨13, true, (94627/250000)⟩, ⟨24, true, (44261/125000)⟩, ⟨146, true, (166043/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 31, 32, 33, 35, 36, 44, 45, 46, 47, 48, 49, 52, 54, 55, 62, 64, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 69, [33, 61, 63, 19, 26, 39, 36], ⟨267, true, (62541/500000)⟩⟩, ⟨.polynomial 63, [66, 62, 64, 17, 19, 40, 37], ⟨567, true, (2031/15625)⟩⟩, ⟨.polynomial 21, [68, 77, 24, 3, 39, 33, 55], ⟨146, true, (42309/250000)⟩⟩, ⟨.polynomial 23, [41, 63, 22, 77, 80, 13, 54], ⟨257, true, (120979/1000000)⟩⟩, ⟨.polynomial 24, [13, 59, 12, 36, 68, 38, 48], ⟨568, true, (26311/200000)⟩⟩, ⟨.polynomial 25, [81, 63, 27, 10, 42, 12, 40], ⟨79, true, (36001/200000)⟩⟩, ⟨.polynomial 55, [8, 81, 76], ⟨24, true, (90143/250000)⟩⟩, ⟨.polynomial 26, [20, 82, 8], ⟨34, true, (73527/200000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (73527/200000)⟩, ⟨24, true, (90143/250000)⟩, ⟨79, true, (36001/200000)⟩, ⟨568, true, (26311/200000)⟩, ⟨257, true, (120979/1000000)⟩, ⟨146, true, (42309/250000)⟩, ⟨567, true, (2031/15625)⟩, ⟨267, true, (62541/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 64, [78, 38, 5], ⟨124, true, (100021/200000)⟩⟩, ⟨.polynomial 56, [5, 34, 69], ⟨125, true, (98563/250000)⟩⟩, ⟨.polynomial 65, [11, 22, 7], ⟨134, true, (224929/500000)⟩⟩, ⟨.polynomial 28, [76, 74, 9], ⟨357, true, (19749/62500)⟩⟩, ⟨.polynomial 29, [55, 17, 19], ⟨357, false, (7439/15625)⟩⟩, ⟨.polynomial 57, [45, 24, 68], ⟨389, true, (385223/1000000)⟩⟩, ⟨.polynomial 30, [24, 75, 74], ⟨145, true, (31453/100000)⟩⟩, ⟨.polynomial 31, [13, 22, 71], ⟨569, true, (331621/1000000)⟩⟩]
def state39 : List Endpoint := [⟨569, true, (331621/1000000)⟩, ⟨145, true, (31453/100000)⟩, ⟨389, true, (385223/1000000)⟩, ⟨357, false, (7439/15625)⟩, ⟨357, true, (19749/62500)⟩, ⟨134, true, (224929/500000)⟩, ⟨125, true, (98563/250000)⟩, ⟨124, true, (100021/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [37, 64], ⟨234, true, (98003/1000000)⟩⟩, ⟨.polynomial 32, [34, 4], ⟨358, true, (82831/500000)⟩⟩, ⟨.polynomial 33, [2, 60], ⟨469, true, (179223/1000000)⟩⟩, ⟨.polynomial 34, [41], ⟨13, true, (95909/250000)⟩⟩, ⟨.polynomial 35, [5], ⟨134, false, (68547/100000)⟩⟩, ⟨.polynomial 35, [10], ⟨145, false, (275071/500000)⟩⟩, ⟨.polynomial 36, [31], ⟨135, false, (859241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [37, 24, 98, 36, 51, 47, 84], ⟨167, true, (7823/62500)⟩⟩]
def state40 : List Endpoint := [⟨167, true, (7823/62500)⟩, ⟨135, false, (859241/1000000)⟩, ⟨145, false, (275071/500000)⟩, ⟨134, false, (68547/100000)⟩, ⟨13, true, (95909/250000)⟩, ⟨469, true, (179223/1000000)⟩, ⟨358, true, (82831/500000)⟩, ⟨234, true, (98003/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 89, 28, 37, 47, 91, 86], ⟨468, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [75, 20, 97, 29, 103, 46, 96], ⟨236, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [75, 33, 20, 100, 101, 57, 7], ⟨467, true, (114187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [74, 8, 30, 97, 98, 94, 13], ⟨368, true, (62003/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [55, 85, 28, 27, 48, 38, 90], ⟨456, true, (127041/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [58, 2, 92, 30, 44, 20, 54], ⟨126, true, (122593/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [7, 90, 54, 18, 70, 9], ⟨347, false, (495627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [8, 91, 55, 19, 40, 16], ⟨457, true, (65451/500000)⟩⟩]
def state41 : List Endpoint := [⟨457, true, (65451/500000)⟩, ⟨347, false, (495627/1000000)⟩, ⟨126, true, (122593/500000)⟩, ⟨456, true, (127041/1000000)⟩, ⟨368, true, (62003/500000)⟩, ⟨467, true, (114187/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨457, true, (65451/500000)⟩, ⟨347, false, (495627/1000000)⟩, ⟨126, true, (122593/500000)⟩, ⟨456, true, (127041/1000000)⟩, ⟨368, true, (62003/500000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨167, true, (7823/62500)⟩, ⟨135, false, (859241/1000000)⟩, ⟨145, false, (275071/500000)⟩, ⟨134, false, (68547/100000)⟩, ⟨13, true, (95909/250000)⟩, ⟨358, true, (82831/500000)⟩, ⟨234, true, (98003/1000000)⟩, ⟨569, true, (331621/1000000)⟩, ⟨357, false, (7439/15625)⟩, ⟨357, true, (19749/62500)⟩, ⟨125, true, (98563/250000)⟩, ⟨34, true, (73527/200000)⟩, ⟨24, true, (90143/250000)⟩, ⟨79, true, (36001/200000)⟩, ⟨146, true, (42309/250000)⟩, ⟨567, true, (2031/15625)⟩, ⟨346, true, (46983/500000)⟩, ⟨26, true, (43643/250000)⟩, ⟨379, true, (2629/15625)⟩, ⟨139, true, (76997/500000)⟩, ⟨345, true, (140759/1000000)⟩, ⟨123, true, (203653/1000000)⟩, ⟨235, true, (12043/40000)⟩, ⟨15, true, (95909/250000)⟩, ⟨137, true, (261873/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 24, 25, 26, 29, 30, 33, 34, 37, 38, 41, 47, 53, 54, 56, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [8, 50, 31, 16, 54, 49], ⟨579, true, (21863/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [16, 23, 54, 56, 57, 32], ⟨136, true, (186719/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [17, 24, 55, 57, 56, 27], ⟨369, true, (10527/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [38, 17, 0, 58, 11, 52], ⟨156, false, (549433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [39, 18, 1, 59, 39], ⟨569, false, (491557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [40, 4, 30, 21, 16, 35, 68], ⟨17, true, (40027/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [41, 5, 31, 22, 67, 43, 42], ⟨278, false, (724539/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [16, 57, 58, 7, 25, 73, 18], ⟨37, true, (199417/500000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (199417/500000)⟩, ⟨278, false, (724539/1000000)⟩, ⟨17, true, (40027/200000)⟩, ⟨569, false, (491557/1000000)⟩, ⟨156, false, (549433/1000000)⟩, ⟨369, true, (10527/62500)⟩, ⟨136, true, (186719/1000000)⟩, ⟨579, true, (21863/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 15, 30, 58, 37, 36, 13], ⟨237, true, (44601/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 55, 8, 31, 26, 11, 67], ⟨127, true, (183839/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 56, 9, 32, 66, 8, 36], ⟨137, true, (263437/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 57, 10, 33, 65, 8], ⟨379, true, (168757/1000000)⟩⟩, ⟨.polynomial 38, [77, 74, 18], ⟨48, true, (301077/1000000)⟩⟩, ⟨.polynomial 39, [77, 7, 63], ⟨15, true, (77227/200000)⟩⟩, ⟨.polynomial 59, [78, 34, 13], ⟨59, true, (4779/12500)⟩⟩, ⟨.polynomial 40, [20, 74, 70], ⟨235, true, (301077/1000000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (301077/1000000)⟩, ⟨59, true, (4779/12500)⟩, ⟨15, true, (77227/200000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨379, true, (168757/1000000)⟩, ⟨137, true, (263437/1000000)⟩, ⟨127, true, (183839/1000000)⟩, ⟨237, true, (44601/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [76, 75, 19], ⟨245, true, (313041/1000000)⟩⟩, ⟨.polynomial 62, [77, 19, 38], ⟨124, true, (253711/500000)⟩⟩, ⟨.polynomial 66, [41, 16, 39], ⟨134, true, (449921/1000000)⟩⟩, ⟨.polynomial 2, [54, 7, 18], ⟨357, false, (474917/1000000)⟩⟩, ⟨.polynomial 43, [73, 24, 67], ⟨378, true, (155003/500000)⟩⟩, ⟨.polynomial 44, [21, 72, 71], ⟨145, true, (158451/500000)⟩⟩, ⟨.polynomial 4, [90, 78, 33, 6, 65], ⟨123, true, (25677/125000)⟩⟩, ⟨.polynomial 60, [66, 33, 34, 50, 79], ⟨34, false, (787911/1000000)⟩⟩]
def state44 : List Endpoint := [⟨34, false, (787911/1000000)⟩, ⟨123, true, (25677/125000)⟩, ⟨145, true, (158451/500000)⟩, ⟨378, true, (155003/500000)⟩, ⟨357, false, (474917/1000000)⟩, ⟨134, true, (449921/1000000)⟩, ⟨124, true, (253711/500000)⟩, ⟨245, true, (313041/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [90, 50, 35, 78, 32], ⟨39, true, (202393/500000)⟩⟩, ⟨.polynomial 6, [91, 78, 17, 80, 5], ⟨36, true, (181823/1000000)⟩⟩, ⟨.polynomial 7, [82, 79, 81, 15, 6], ⟨136, true, (5859/31250)⟩⟩, ⟨.polynomial 8, [82, 15, 81, 80, 7], ⟨369, true, (42237/250000)⟩⟩, ⟨.polynomial 46, [41, 80, 11, 85, 60], ⟨248, true, (4997/40000)⟩⟩, ⟨.polynomial 67, [10, 81, 86, 7, 61], ⟨148, true, (116527/500000)⟩⟩, ⟨.polynomial 48, [57, 80, 46, 8, 38], ⟨457, true, (5271/40000)⟩⟩, ⟨.polynomial 49, [87, 83, 43, 9, 64], ⟨345, true, (28331/200000)⟩⟩]
def state45 : List Endpoint := [⟨345, true, (28331/200000)⟩, ⟨457, true, (5271/40000)⟩, ⟨148, true, (116527/500000)⟩, ⟨248, true, (4997/40000)⟩, ⟨369, true, (42237/250000)⟩, ⟨136, true, (5859/31250)⟩, ⟨36, true, (181823/1000000)⟩, ⟨39, true, (202393/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 16, [7, 81, 95, 86, 72], ⟨139, true, (154831/1000000)⟩⟩, ⟨.polynomial 17, [87, 79, 5, 32, 28], ⟨379, true, (21109/125000)⟩⟩, ⟨.polynomial 19, [88, 58, 19, 39, 9, 93, 77], ⟨269, true, (231369/1000000)⟩⟩, ⟨.polynomial 61, [54, 8, 95, 46, 100, 12, 45], ⟨26, true, (178541/1000000)⟩⟩, ⟨.polynomial 68, [14, 40, 6, 91, 88, 9, 69], ⟨346, true, (47449/500000)⟩⟩, ⟨.polynomial 53, [97, 16, 43, 28, 8, 90, 38], ⟨268, true, (123033/1000000)⟩⟩, ⟨.polynomial 69, [43, 89, 91, 20, 29, 59, 48], ⟨267, true, (64251/500000)⟩⟩, ⟨.polynomial 63, [94, 90, 92, 17, 55, 60, 49], ⟨567, true, (66813/500000)⟩⟩]
def state46 : List Endpoint := [⟨567, true, (66813/500000)⟩, ⟨267, true, (64251/500000)⟩, ⟨268, true, (123033/1000000)⟩, ⟨346, true, (47449/500000)⟩, ⟨26, true, (178541/1000000)⟩, ⟨269, true, (231369/1000000)⟩, ⟨379, true, (21109/125000)⟩, ⟨139, true, (154831/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨567, true, (66813/500000)⟩, ⟨267, true, (64251/500000)⟩, ⟨268, true, (123033/1000000)⟩, ⟨346, true, (47449/500000)⟩, ⟨26, true, (178541/1000000)⟩, ⟨269, true, (231369/1000000)⟩, ⟨379, true, (21109/125000)⟩, ⟨139, true, (154831/1000000)⟩, ⟨345, true, (28331/200000)⟩, ⟨457, true, (5271/40000)⟩, ⟨369, true, (42237/250000)⟩, ⟨136, true, (5859/31250)⟩, ⟨36, true, (181823/1000000)⟩, ⟨34, false, (787911/1000000)⟩, ⟨123, true, (25677/125000)⟩, ⟨378, true, (155003/500000)⟩, ⟨124, true, (253711/500000)⟩, ⟨245, true, (313041/1000000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨15, true, (77227/200000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨137, true, (263437/1000000)⟩, ⟨127, true, (183839/1000000)⟩, ⟨278, false, (724539/1000000)⟩, ⟨17, true, (40027/200000)⟩, ⟨579, true, (21863/200000)⟩, ⟨347, false, (495627/1000000)⟩, ⟨126, true, (122593/500000)⟩, ⟨456, true, (127041/1000000)⟩, ⟨368, true, (62003/500000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨135, false, (859241/1000000)⟩, ⟨13, true, (95909/250000)⟩, ⟨24, true, (90143/250000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 19, 22, 23, 24, 26, 27, 29, 30, 33, 34, 39, 41, 42, 43, 44, 45, 46, 48, 51, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 21, [59, 68, 19, 3, 33, 28, 46], ⟨146, true, (21381/125000)⟩⟩, ⟨.polynomial 23, [35, 54, 17, 68, 71, 10, 45], ⟨257, true, (123479/1000000)⟩⟩, ⟨.polynomial 25, [71, 53, 21, 8, 35, 27, 34], ⟨79, true, (7281/40000)⟩⟩, ⟨.polynomial 55, [7, 71, 66], ⟨24, true, (364541/1000000)⟩⟩, ⟨.polynomial 26, [16, 72, 7], ⟨34, true, (369721/1000000)⟩⟩, ⟨.polynomial 64, [68, 32, 4], ⟨124, true, (254617/500000)⟩⟩, ⟨.polynomial 56, [4, 28, 59], ⟨125, true, (200159/500000)⟩⟩, ⟨.polynomial 65, [10, 18, 6], ⟨134, true, (226717/500000)⟩⟩]
def state47 : List Endpoint := [⟨134, true, (226717/500000)⟩, ⟨125, true, (200159/500000)⟩, ⟨124, true, (254617/500000)⟩, ⟨34, true, (369721/1000000)⟩, ⟨24, true, (364541/1000000)⟩, ⟨79, true, (7281/40000)⟩, ⟨257, true, (123479/1000000)⟩, ⟨146, true, (21381/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 28, [66, 64, 8], ⟨357, true, (159813/500000)⟩⟩, ⟨.polynomial 29, [47, 15, 34], ⟨357, false, (237401/500000)⟩⟩, ⟨.polynomial 57, [39, 20, 58], ⟨389, true, (192977/500000)⟩⟩, ⟨.polynomial 30, [20, 65, 64], ⟨145, true, (12711/40000)⟩⟩, ⟨.polynomial 31, [12, 37, 61], ⟨569, true, (335941/1000000)⟩⟩, ⟨.polynomial 58, [31, 55], ⟨234, true, (24501/250000)⟩⟩, ⟨.polynomial 32, [29, 4], ⟨358, true, (166123/1000000)⟩⟩, ⟨.polynomial 33, [2, 52], ⟨469, true, (90779/500000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (90779/500000)⟩, ⟨358, true, (166123/1000000)⟩, ⟨234, true, (24501/250000)⟩, ⟨569, true, (335941/1000000)⟩, ⟨145, true, (12711/40000)⟩, ⟨389, true, (192977/500000)⟩, ⟨357, false, (237401/500000)⟩, ⟨357, true, (159813/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 34, [35], ⟨13, true, (77227/200000)⟩⟩, ⟨.polynomial 35, [5], ⟨134, false, (27289/40000)⟩⟩, ⟨.polynomial 35, [10], ⟨145, false, (273283/500000)⟩⟩, ⟨.polynomial 36, [27], ⟨135, false, (171669/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [33, 23, 88, 32, 44, 41, 74], ⟨167, true, (6301/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [64, 46, 18, 88, 89, 49, 5], ⟨467, true, (114867/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 6, 27, 85, 86, 82, 11], ⟨368, true, (124083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [46, 73, 25, 24, 40, 32, 78], ⟨456, true, (31957/250000)⟩⟩]
def state49 : List Endpoint := [⟨456, true, (31957/250000)⟩, ⟨368, true, (124083/1000000)⟩, ⟨467, true, (114867/1000000)⟩, ⟨167, true, (6301/50000)⟩, ⟨135, false, (171669/200000)⟩, ⟨145, false, (273283/500000)⟩, ⟨134, false, (27289/40000)⟩, ⟨13, true, (77227/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [50, 2, 80, 27, 38, 18, 46], ⟨126, true, (249897/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [5, 78, 46, 16, 60, 7], ⟨347, false, (12321/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [6, 79, 47, 17, 34, 14], ⟨457, true, (133679/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [7, 80, 48, 18, 84, 79], ⟨579, true, (1716/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [18, 28, 84, 86, 87, 49], ⟨136, true, (93767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [19, 29, 85, 87, 86, 35], ⟨369, true, (169011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [68, 17, 0, 88, 10, 82], ⟨156, false, (137047/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [69, 18, 1, 89, 69], ⟨569, false, (245489/500000)⟩⟩]
def state50 : List Endpoint := [⟨569, false, (245489/500000)⟩, ⟨156, false, (137047/250000)⟩, ⟨369, true, (169011/1000000)⟩, ⟨136, true, (93767/500000)⟩, ⟨579, true, (1716/15625)⟩, ⟨457, true, (133679/1000000)⟩, ⟨347, false, (12321/25000)⟩, ⟨126, true, (249897/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨569, false, (245489/500000)⟩, ⟨156, false, (137047/250000)⟩, ⟨369, true, (169011/1000000)⟩, ⟨136, true, (93767/500000)⟩, ⟨579, true, (1716/15625)⟩, ⟨457, true, (133679/1000000)⟩, ⟨347, false, (12321/25000)⟩, ⟨126, true, (249897/1000000)⟩, ⟨456, true, (31957/250000)⟩, ⟨368, true, (124083/1000000)⟩, ⟨167, true, (6301/50000)⟩, ⟨135, false, (171669/200000)⟩, ⟨145, false, (273283/500000)⟩, ⟨134, false, (27289/40000)⟩, ⟨13, true, (77227/200000)⟩, ⟨358, true, (166123/1000000)⟩, ⟨234, true, (24501/250000)⟩, ⟨357, true, (159813/500000)⟩, ⟨125, true, (200159/500000)⟩, ⟨34, true, (369721/1000000)⟩, ⟨24, true, (364541/1000000)⟩, ⟨79, true, (7281/40000)⟩, ⟨146, true, (21381/125000)⟩, ⟨567, true, (66813/500000)⟩, ⟨346, true, (47449/500000)⟩, ⟨26, true, (178541/1000000)⟩, ⟨379, true, (21109/125000)⟩, ⟨139, true, (154831/1000000)⟩, ⟨345, true, (28331/200000)⟩, ⟨123, true, (25677/125000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨15, true, (77227/200000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 23, 25, 27, 28, 29, 31, 32, 35, 36, 38, 39, 40, 46, 50, 51, 52, 62, 63, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 4, 26, 17, 14, 31, 64], ⟨17, true, (40299/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [39, 5, 27, 18, 63, 41, 40], ⟨278, false, (723843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 53, 54, 7, 21, 69, 16], ⟨37, true, (400951/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 13, 26, 54, 33, 32, 36], ⟨237, true, (11241/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [4, 51, 8, 27, 22, 11, 63], ⟨127, true, (93153/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [5, 52, 9, 28, 62, 8, 32], ⟨137, true, (132137/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [6, 53, 10, 29, 61, 8], ⟨379, true, (169261/1000000)⟩⟩, ⟨.polynomial 39, [72, 6, 58], ⟨15, true, (77499/200000)⟩⟩]
def state51 : List Endpoint := [⟨15, true, (77499/200000)⟩, ⟨379, true, (169261/1000000)⟩, ⟨137, true, (132137/500000)⟩, ⟨127, true, (93153/500000)⟩, ⟨237, true, (11241/62500)⟩, ⟨37, true, (400951/1000000)⟩, ⟨278, false, (723843/1000000)⟩, ⟨17, true, (40299/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [73, 29, 12], ⟨59, true, (384849/1000000)⟩⟩, ⟨.polynomial 41, [70, 69, 17], ⟨245, true, (78457/250000)⟩⟩, ⟨.polynomial 62, [71, 17, 32], ⟨124, true, (102789/200000)⟩⟩, ⟨.polynomial 66, [35, 14, 33], ⟨134, true, (11337/25000)⟩⟩, ⟨.polynomial 2, [50, 5, 16], ⟨357, false, (29619/62500)⟩⟩, ⟨.polynomial 43, [67, 22, 61], ⟨378, true, (310083/1000000)⟩⟩, ⟨.polynomial 44, [19, 66, 65], ⟨145, true, (319679/1000000)⟩⟩, ⟨.polynomial 4, [84, 72, 29, 45, 59], ⟨123, true, (103137/500000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (103137/500000)⟩, ⟨145, true, (319679/1000000)⟩, ⟨378, true, (310083/1000000)⟩, ⟨357, false, (29619/62500)⟩, ⟨134, true, (11337/25000)⟩, ⟨124, true, (102789/200000)⟩, ⟨245, true, (78457/250000)⟩, ⟨59, true, (384849/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 60, [60, 29, 30, 44, 73], ⟨34, false, (97851/125000)⟩⟩, ⟨.polynomial 45, [84, 44, 31, 72, 28], ⟨39, true, (203873/500000)⟩⟩, ⟨.polynomial 6, [85, 72, 15, 74, 5], ⟨36, true, (182627/1000000)⟩⟩, ⟨.polynomial 7, [76, 73, 75, 13, 6], ⟨136, true, (188053/1000000)⟩⟩, ⟨.polynomial 8, [76, 13, 75, 74, 7], ⟨369, true, (2647/15625)⟩⟩, ⟨.polynomial 46, [37, 74, 11, 79, 56], ⟨248, true, (31291/250000)⟩⟩, ⟨.polynomial 67, [10, 75, 80, 7, 57], ⟨148, true, (234979/1000000)⟩⟩, ⟨.polynomial 48, [51, 74, 40, 8, 34], ⟨457, true, (33597/250000)⟩⟩]
def state53 : List Endpoint := [⟨457, true, (33597/250000)⟩, ⟨148, true, (234979/1000000)⟩, ⟨248, true, (31291/250000)⟩, ⟨369, true, (2647/15625)⟩, ⟨136, true, (188053/1000000)⟩, ⟨36, true, (182627/1000000)⟩, ⟨39, true, (203873/500000)⟩, ⟨34, false, (97851/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 49, [81, 77, 39, 9, 60], ⟨345, true, (14239/100000)⟩⟩, ⟨.polynomial 16, [7, 75, 89, 80, 67], ⟨139, true, (9703/62500)⟩⟩, ⟨.polynomial 17, [81, 73, 5, 30, 26], ⟨379, true, (169349/1000000)⟩⟩, ⟨.polynomial 19, [82, 52, 18, 60, 9, 87, 71], ⟨269, true, (117579/500000)⟩⟩, ⟨.polynomial 61, [48, 8, 89, 42, 94, 12, 41], ⟨26, true, (4531/25000)⟩⟩, ⟨.polynomial 68, [14, 38, 6, 85, 82, 9, 65], ⟨346, true, (11953/125000)⟩⟩, ⟨.polynomial 53, [91, 16, 64, 26, 8, 84, 36], ⟨268, true, (3879/31250)⟩⟩, ⟨.polynomial 69, [64, 83, 85, 20, 27, 53, 44], ⟨267, true, (130841/1000000)⟩⟩]
def state54 : List Endpoint := [⟨267, true, (130841/1000000)⟩, ⟨268, true, (3879/31250)⟩, ⟨346, true, (11953/125000)⟩, ⟨26, true, (4531/25000)⟩, ⟨269, true, (117579/500000)⟩, ⟨379, true, (169349/1000000)⟩, ⟨139, true, (9703/62500)⟩, ⟨345, true, (14239/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 63, [88, 84, 86, 17, 49, 54, 45], ⟨567, true, (17049/125000)⟩⟩, ⟨.polynomial 21, [90, 99, 25, 3, 47, 41, 77], ⟨146, true, (6889/40000)⟩⟩, ⟨.polynomial 25, [101, 83, 26, 7, 48, 38, 45], ⟨79, true, (36649/200000)⟩⟩, ⟨.polynomial 55, [6, 101, 96], ⟨24, true, (9181/25000)⟩⟩, ⟨.polynomial 26, [17, 102, 6], ⟨34, true, (371251/1000000)⟩⟩, ⟨.polynomial 64, [98, 44, 3], ⟨124, true, (257561/500000)⟩⟩, ⟨.polynomial 65, [8, 18, 4], ⟨134, true, (227951/500000)⟩⟩, ⟨.polynomial 28, [95, 93, 6], ⟨357, true, (40299/125000)⟩⟩]
def state55 : List Endpoint := [⟨357, true, (40299/125000)⟩, ⟨134, true, (227951/500000)⟩, ⟨124, true, (257561/500000)⟩, ⟨34, true, (371251/1000000)⟩, ⟨24, true, (9181/25000)⟩, ⟨79, true, (36649/200000)⟩, ⟨146, true, (6889/40000)⟩, ⟨567, true, (17049/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨357, true, (40299/125000)⟩, ⟨134, true, (227951/500000)⟩, ⟨124, true, (257561/500000)⟩, ⟨34, true, (371251/1000000)⟩, ⟨24, true, (9181/25000)⟩, ⟨79, true, (36649/200000)⟩, ⟨146, true, (6889/40000)⟩, ⟨567, true, (17049/125000)⟩, ⟨267, true, (130841/1000000)⟩, ⟨268, true, (3879/31250)⟩, ⟨346, true, (11953/125000)⟩, ⟨26, true, (4531/25000)⟩, ⟨269, true, (117579/500000)⟩, ⟨379, true, (169349/1000000)⟩, ⟨139, true, (9703/62500)⟩, ⟨345, true, (14239/100000)⟩, ⟨457, true, (33597/250000)⟩, ⟨369, true, (2647/15625)⟩, ⟨36, true, (182627/1000000)⟩, ⟨34, false, (97851/125000)⟩, ⟨123, true, (103137/500000)⟩, ⟨378, true, (310083/1000000)⟩, ⟨245, true, (78457/250000)⟩, ⟨15, true, (77499/200000)⟩, ⟨137, true, (132137/500000)⟩, ⟨127, true, (93153/500000)⟩, ⟨278, false, (723843/1000000)⟩, ⟨17, true, (40299/200000)⟩, ⟨579, true, (1716/15625)⟩, ⟨347, false, (12321/25000)⟩, ⟨456, true, (31957/250000)⟩, ⟨368, true, (124083/1000000)⟩, ⟨234, true, (24501/250000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 23, 24, 26, 30, 32, 34, 35, 38, 39, 44, 46, 48, 49, 56, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 29, [40, 13, 28], ⟨357, false, (59227/125000)⟩⟩, ⟨.polynomial 57, [32, 18, 49], ⟨389, true, (386491/1000000)⟩⟩, ⟨.polynomial 30, [18, 56, 55], ⟨145, true, (80097/250000)⟩⟩, ⟨.polynomial 31, [10, 31, 52], ⟨569, true, (21201/62500)⟩⟩, ⟨.polynomial 32, [25, 3], ⟨358, true, (166463/1000000)⟩⟩, ⟨.polynomial 33, [1, 44], ⟨469, true, (5729/31250)⟩⟩, ⟨.polynomial 34, [29], ⟨13, true, (77499/200000)⟩⟩, ⟨.polynomial 35, [4], ⟨134, false, (169903/250000)⟩⟩]
def state56 : List Endpoint := [⟨134, false, (169903/250000)⟩, ⟨13, true, (77499/200000)⟩, ⟨469, true, (5729/31250)⟩, ⟨358, true, (166463/1000000)⟩, ⟨569, true, (21201/62500)⟩, ⟨145, true, (80097/250000)⟩, ⟨389, true, (386491/1000000)⟩, ⟨357, false, (59227/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [9], ⟨145, false, (272049/500000)⟩⟩, ⟨.polynomial 36, [24], ⟨135, false, (85761/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [29, 20, 77, 28, 37, 34, 64], ⟨167, true, (126601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [55, 39, 16, 77, 78, 41, 5], ⟨467, true, (57699/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [55, 6, 24, 74, 75, 72, 10], ⟨368, true, (6207/50000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [39, 63, 22, 21, 35, 29, 68], ⟨456, true, (128469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [43, 2, 70, 24, 34, 16, 39], ⟨126, true, (253029/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [5, 68, 39, 15, 52, 7], ⟨347, false, (245393/500000)⟩⟩]
def state57 : List Endpoint := [⟨347, false, (245393/500000)⟩, ⟨126, true, (253029/1000000)⟩, ⟨456, true, (128469/1000000)⟩, ⟨368, true, (6207/50000)⟩, ⟨467, true, (57699/500000)⟩, ⟨167, true, (126601/1000000)⟩, ⟨135, false, (85761/100000)⟩, ⟨145, false, (272049/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [6, 69, 40, 16, 31, 13], ⟨457, true, (3397/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [7, 70, 41, 17, 74, 69], ⟨579, true, (55109/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [17, 25, 74, 76, 77, 42], ⟨136, true, (23511/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [18, 26, 75, 77, 76, 32], ⟨369, true, (169457/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [60, 16, 0, 78, 10, 72], ⟨156, false, (547201/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [61, 17, 1, 79, 61], ⟨569, false, (122633/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [62, 4, 35, 22, 15, 45, 87], ⟨17, true, (202339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,8, true⟩, [63, 5, 36, 23, 86, 65, 64], ⟨278, false, (90413/125000)⟩⟩]
def state58 : List Endpoint := [⟨278, false, (90413/125000)⟩, ⟨17, true, (202339/1000000)⟩, ⟨569, false, (122633/250000)⟩, ⟨156, false, (547201/1000000)⟩, ⟨369, true, (169457/1000000)⟩, ⟨136, true, (23511/125000)⟩, ⟨579, true, (55109/500000)⟩, ⟨457, true, (3397/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [15, 77, 78, 7, 27, 92, 17], ⟨37, true, (80477/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [4, 14, 32, 78, 58, 45, 60], ⟨237, true, (180841/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [4, 75, 8, 33, 85, 7, 40], ⟨137, true, (4137/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [5, 76, 9, 34, 84, 7], ⟨379, true, (3393/20000)⟩⟩, ⟨.polynomial 39, [94, 5, 81], ⟨15, true, (388339/1000000)⟩⟩, ⟨.polynomial 59, [95, 34, 11], ⟨59, true, (386463/1000000)⟩⟩, ⟨.polynomial 41, [92, 91, 16], ⟨245, true, (314469/1000000)⟩⟩, ⟨.polynomial 62, [93, 16, 37], ⟨124, true, (259127/500000)⟩⟩]
def state59 : List Endpoint := [⟨124, true, (259127/500000)⟩, ⟨245, true, (314469/1000000)⟩, ⟨59, true, (386463/1000000)⟩, ⟨15, true, (388339/1000000)⟩, ⟨379, true, (3393/20000)⟩, ⟨137, true, (4137/15625)⟩, ⟨237, true, (180841/1000000)⟩, ⟨37, true, (80477/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨124, true, (259127/500000)⟩, ⟨245, true, (314469/1000000)⟩, ⟨59, true, (386463/1000000)⟩, ⟨15, true, (388339/1000000)⟩, ⟨379, true, (3393/20000)⟩, ⟨137, true, (4137/15625)⟩, ⟨237, true, (180841/1000000)⟩, ⟨37, true, (80477/200000)⟩, ⟨278, false, (90413/125000)⟩, ⟨569, false, (122633/250000)⟩, ⟨136, true, (23511/125000)⟩, ⟨579, true, (55109/500000)⟩, ⟨457, true, (3397/25000)⟩, ⟨347, false, (245393/500000)⟩, ⟨456, true, (128469/1000000)⟩, ⟨368, true, (6207/50000)⟩, ⟨135, false, (85761/100000)⟩, ⟨134, false, (169903/250000)⟩, ⟨13, true, (77499/200000)⟩, ⟨358, true, (166463/1000000)⟩, ⟨357, true, (40299/125000)⟩, ⟨24, true, (9181/25000)⟩, ⟨146, true, (6889/40000)⟩, ⟨346, true, (11953/125000)⟩, ⟨26, true, (4531/25000)⟩, ⟨139, true, (9703/62500)⟩, ⟨345, true, (14239/100000)⟩, ⟨234, true, (24501/250000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 18, 19, 22, 24, 25, 27, 32, 36, 38, 42, 43, 46, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [23, 10, 22], ⟨134, true, (455937/1000000)⟩⟩, ⟨.polynomial 2, [36, 5, 12], ⟨357, false, (473121/1000000)⟩⟩, ⟨.polynomial 43, [51, 17, 45], ⟨378, true, (15507/50000)⟩⟩, ⟨.polynomial 44, [15, 50, 49], ⟨145, true, (8047/25000)⟩⟩, ⟨.polynomial 4, [67, 56, 22, 32, 43], ⟨123, true, (206741/1000000)⟩⟩, ⟨.polynomial 45, [66, 30, 23, 55, 21], ⟨39, true, (204727/500000)⟩⟩, ⟨.polynomial 6, [67, 55, 13, 57, 4], ⟨36, true, (183211/1000000)⟩⟩, ⟨.polynomial 7, [59, 56, 58, 12, 5], ⟨136, true, (94231/500000)⟩⟩]
def state60 : List Endpoint := [⟨136, true, (94231/500000)⟩, ⟨36, true, (183211/1000000)⟩, ⟨39, true, (204727/500000)⟩, ⟨123, true, (206741/1000000)⟩, ⟨145, true, (8047/25000)⟩, ⟨378, true, (15507/50000)⟩, ⟨357, false, (473121/1000000)⟩, ⟨134, true, (455937/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 8, [59, 12, 58, 57, 6], ⟨369, true, (33953/200000)⟩⟩, ⟨.polynomial 46, [36, 57, 10, 62, 41], ⟨248, true, (125359/1000000)⟩⟩, ⟨.polynomial 67, [9, 58, 63, 6, 42], ⟨148, true, (47279/200000)⟩⟩, ⟨.polynomial 48, [37, 57, 31, 7, 27], ⟨457, true, (136441/1000000)⟩⟩, ⟨.polynomial 49, [64, 60, 31, 8, 45], ⟨345, true, (28593/200000)⟩⟩, ⟨.polynomial 16, [7, 58, 71, 63, 50], ⟨139, true, (155489/1000000)⟩⟩, ⟨.polynomial 17, [64, 56, 5, 25, 23], ⟨379, true, (4243/25000)⟩⟩, ⟨.polynomial 19, [65, 39, 17, 45, 9, 69, 54], ⟨269, true, (29711/125000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (29711/125000)⟩, ⟨379, true, (4243/25000)⟩, ⟨139, true, (155489/1000000)⟩, ⟨345, true, (28593/200000)⟩, ⟨457, true, (136441/1000000)⟩, ⟨148, true, (47279/200000)⟩, ⟨248, true, (125359/1000000)⟩, ⟨369, true, (33953/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 61, [37, 8, 71, 34, 76, 11, 33], ⟨26, true, (36631/200000)⟩⟩, ⟨.polynomial 68, [13, 32, 6, 68, 65, 9, 50], ⟨346, true, (96183/1000000)⟩⟩, ⟨.polynomial 53, [73, 15, 49, 24, 8, 67, 31], ⟨268, true, (62463/500000)⟩⟩, ⟨.polynomial 69, [49, 66, 68, 19, 25, 41, 36], ⟨267, true, (66247/500000)⟩⟩, ⟨.polynomial 63, [71, 67, 69, 16, 40, 42, 37], ⟨567, true, (17309/125000)⟩⟩, ⟨.polynomial 21, [73, 81, 24, 3, 39, 35, 60], ⟨146, true, (173047/1000000)⟩⟩, ⟨.polynomial 25, [83, 66, 25, 7, 40, 33, 38], ⟨79, true, (184089/1000000)⟩⟩, ⟨.polynomial 26, [16, 83, 5], ⟨34, true, (186197/500000)⟩⟩]
def state62 : List Endpoint := [⟨34, true, (186197/500000)⟩, ⟨79, true, (184089/1000000)⟩, ⟨146, true, (173047/1000000)⟩, ⟨567, true, (17309/125000)⟩, ⟨267, true, (66247/500000)⟩, ⟨268, true, (62463/500000)⟩, ⟨346, true, (96183/1000000)⟩, ⟨26, true, (36631/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 65, [6, 16, 2], ⟨134, true, (114423/250000)⟩⟩, ⟨.polynomial 28, [76, 74, 4], ⟨357, true, (40559/125000)⟩⟩, ⟨.polynomial 29, [61, 11, 37], ⟨357, false, (473051/1000000)⟩⟩, ⟨.polynomial 57, [42, 18, 68], ⟨389, true, (77381/200000)⟩⟩, ⟨.polynomial 30, [16, 75, 74], ⟨145, true, (322441/1000000)⟩⟩, ⟨.polynomial 31, [8, 40, 71], ⟨569, true, (34169/100000)⟩⟩, ⟨.polynomial 32, [27, 3], ⟨358, true, (83363/500000)⟩⟩, ⟨.polynomial 33, [1, 65], ⟨469, true, (36933/200000)⟩⟩]
def state63 : List Endpoint := [⟨469, true, (36933/200000)⟩, ⟨358, true, (83363/500000)⟩, ⟨569, true, (34169/100000)⟩, ⟨145, true, (322441/1000000)⟩, ⟨389, true, (77381/200000)⟩, ⟨357, false, (473051/1000000)⟩, ⟨357, true, (40559/125000)⟩, ⟨134, true, (114423/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨469, true, (36933/200000)⟩, ⟨358, true, (83363/500000)⟩, ⟨569, true, (34169/100000)⟩, ⟨145, true, (322441/1000000)⟩, ⟨389, true, (77381/200000)⟩, ⟨357, false, (473051/1000000)⟩, ⟨357, true, (40559/125000)⟩, ⟨134, true, (114423/250000)⟩, ⟨34, true, (186197/500000)⟩, ⟨79, true, (184089/1000000)⟩, ⟨146, true, (173047/1000000)⟩, ⟨567, true, (17309/125000)⟩, ⟨267, true, (66247/500000)⟩, ⟨268, true, (62463/500000)⟩, ⟨346, true, (96183/1000000)⟩, ⟨26, true, (36631/200000)⟩, ⟨269, true, (29711/125000)⟩, ⟨379, true, (4243/25000)⟩, ⟨139, true, (155489/1000000)⟩, ⟨345, true, (28593/200000)⟩, ⟨457, true, (136441/1000000)⟩, ⟨245, true, (314469/1000000)⟩, ⟨15, true, (388339/1000000)⟩, ⟨137, true, (4137/15625)⟩, ⟨278, false, (90413/125000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨236, true, (115077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 33, 35, 37, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 34, [22], ⟨13, true, (388339/1000000)⟩⟩, ⟨.polynomial 35, [4], ⟨134, false, (677559/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨145, false, (135577/250000)⟩⟩, ⟨.polynomial 36, [22], ⟨135, false, (171407/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [37, 4, 20, 56, 57, 54, 8], ⟨368, true, (15523/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [29, 45, 18, 17, 26, 25, 50], ⟨456, true, (64489/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [2, 49, 29, 12, 25, 9], ⟨457, true, (137589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [3, 50, 30, 13, 54, 49], ⟨579, true, (55259/500000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (55259/500000)⟩, ⟨457, true, (137589/1000000)⟩, ⟨456, true, (64489/500000)⟩, ⟨368, true, (15523/125000)⟩, ⟨135, false, (171407/200000)⟩, ⟨145, false, (135577/250000)⟩, ⟨134, false, (677559/1000000)⟩, ⟨13, true, (388339/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [13, 19, 54, 56, 57, 31], ⟨136, true, (18849/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [14, 20, 55, 57, 56, 26], ⟨369, true, (42451/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [42, 12, 0, 58, 42], ⟨569, false, (98037/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 3, 28, 17, 10, 33, 66], ⟨17, true, (40583/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [9, 55, 56, 5, 20, 70, 11], ⟨37, true, (40341/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [2, 52, 5, 24, 62, 4, 31], ⟨137, true, (132549/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [3, 53, 6, 25, 61, 4], ⟨379, true, (5311/31250)⟩⟩, ⟨.polynomial 39, [71, 3, 58], ⟨15, true, (77783/200000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (77783/200000)⟩, ⟨379, true, (5311/31250)⟩, ⟨137, true, (132549/500000)⟩, ⟨37, true, (40341/100000)⟩, ⟨17, true, (40583/200000)⟩, ⟨569, false, (98037/200000)⟩, ⟨369, true, (42451/250000)⟩, ⟨136, true, (18849/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 59, [72, 25, 8], ⟨59, true, (387607/1000000)⟩⟩, ⟨.polynomial 66, [31, 8, 27], ⟨134, true, (11443/25000)⟩⟩, ⟨.polynomial 2, [50, 3, 10], ⟨357, false, (472519/1000000)⟩⟩, ⟨.polynomial 43, [65, 14, 59], ⟨378, true, (38773/125000)⟩⟩, ⟨.polynomial 44, [13, 64, 63], ⟨145, true, (323589/1000000)⟩⟩, ⟨.polynomial 45, [79, 39, 20, 68, 17], ⟨39, true, (410561/1000000)⟩⟩, ⟨.polynomial 6, [80, 68, 9, 70, 3], ⟨36, true, (91823/500000)⟩⟩, ⟨.polynomial 7, [72, 69, 71, 9, 4], ⟨136, true, (188767/1000000)⟩⟩]
def state66 : List Endpoint := [⟨136, true, (188767/1000000)⟩, ⟨36, true, (91823/500000)⟩, ⟨39, true, (410561/1000000)⟩, ⟨145, true, (323589/1000000)⟩, ⟨378, true, (38773/125000)⟩, ⟨357, false, (472519/1000000)⟩, ⟨134, true, (11443/25000)⟩, ⟨59, true, (387607/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 8, [72, 9, 71, 70, 5], ⟨369, true, (4251/25000)⟩⟩, ⟨.polynomial 67, [7, 70, 75, 4, 54], ⟨148, true, (14841/62500)⟩⟩, ⟨.polynomial 48, [45, 69, 32, 5, 22], ⟨457, true, (138023/1000000)⟩⟩, ⟨.polynomial 49, [76, 72, 28, 6, 57], ⟨345, true, (35853/250000)⟩⟩, ⟨.polynomial 16, [6, 70, 83, 75, 62], ⟨139, true, (31129/200000)⟩⟩, ⟨.polynomial 17, [76, 68, 4, 21, 18], ⟨379, true, (85003/500000)⟩⟩, ⟨.polynomial 19, [77, 45, 13, 57, 8, 81, 66], ⟨269, true, (14967/62500)⟩⟩, ⟨.polynomial 68, [10, 26, 5, 79, 76, 7, 61], ⟨346, true, (9661/100000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (9661/100000)⟩, ⟨269, true, (14967/62500)⟩, ⟨379, true, (85003/500000)⟩, ⟨139, true, (31129/200000)⟩, ⟨345, true, (35853/250000)⟩, ⟨457, true, (138023/1000000)⟩, ⟨148, true, (14841/62500)⟩, ⟨369, true, (4251/25000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨346, true, (9661/100000)⟩, ⟨269, true, (14967/62500)⟩, ⟨379, true, (85003/500000)⟩, ⟨139, true, (31129/200000)⟩, ⟨345, true, (35853/250000)⟩, ⟨457, true, (138023/1000000)⟩, ⟨369, true, (4251/25000)⟩, ⟨136, true, (188767/1000000)⟩, ⟨36, true, (91823/500000)⟩, ⟨145, true, (323589/1000000)⟩, ⟨378, true, (38773/125000)⟩, ⟨15, true, (77783/200000)⟩, ⟨137, true, (132549/500000)⟩, ⟨579, true, (55259/500000)⟩, ⟨456, true, (64489/500000)⟩, ⟨368, true, (15523/125000)⟩, ⟨134, false, (677559/1000000)⟩, ⟨13, true, (388339/1000000)⟩, ⟨357, true, (40559/125000)⟩, ⟨146, true, (173047/1000000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨359, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 16, 18, 24, 26, 27, 30, 31, 38, 42, 57, 58, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 63, [41, 37, 39, 9, 18, 19, 16], ⟨567, true, (140049/1000000)⟩⟩, ⟨.polynomial 21, [43, 50, 12, 1, 18, 15, 30], ⟨146, true, (10853/62500)⟩⟩, ⟨.polynomial 26, [10, 51, 2], ⟨34, true, (46657/125000)⟩⟩, ⟨.polynomial 65, [3, 10, 1], ⟨134, true, (18361/40000)⟩⟩, ⟨.polynomial 28, [45, 43, 3], ⟨357, true, (326049/1000000)⟩⟩, ⟨.polynomial 29, [31, 7, 18], ⟨357, false, (94493/200000)⟩⟩, ⟨.polynomial 57, [21, 12, 37], ⟨389, true, (48403/125000)⟩⟩, ⟨.polynomial 30, [12, 44, 43], ⟨145, true, (324023/1000000)⟩⟩]
def state68 : List Endpoint := [⟨145, true, (324023/1000000)⟩, ⟨389, true, (48403/125000)⟩, ⟨357, false, (94493/200000)⟩, ⟨357, true, (326049/1000000)⟩, ⟨134, true, (18361/40000)⟩, ⟨34, true, (46657/125000)⟩, ⟨146, true, (10853/62500)⟩, ⟨567, true, (140049/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 31, [7, 21, 40], ⟨569, true, (343567/1000000)⟩⟩, ⟨.polynomial 32, [19, 3], ⟨358, true, (166927/1000000)⟩⟩, ⟨.polynomial 33, [1, 35], ⟨469, true, (185679/1000000)⟩⟩, ⟨.polynomial 34, [22], ⟨13, true, (77783/200000)⟩⟩, ⟨.polynomial 35, [4], ⟨134, false, (675977/1000000)⟩⟩, ⟨.polynomial 35, [9], ⟨145, false, (21639/40000)⟩⟩, ⟨.polynomial 36, [18], ⟨135, false, (214147/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [42, 4, 16, 59, 60, 58, 8], ⟨368, true, (62109/500000)⟩⟩]
def state69 : List Endpoint := [⟨368, true, (62109/500000)⟩, ⟨135, false, (214147/250000)⟩, ⟨145, false, (21639/40000)⟩, ⟨134, false, (675977/1000000)⟩, ⟨13, true, (77783/200000)⟩, ⟨469, true, (185679/1000000)⟩, ⟨358, true, (166927/1000000)⟩, ⟨569, true, (343567/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [1, 52, 28, 11, 20, 8], ⟨457, true, (27781/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [2, 53, 29, 12, 57, 52], ⟨579, true, (110747/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [12, 17, 57, 59, 60, 30], ⟨136, true, (47197/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [13, 18, 58, 60, 59, 21], ⟨369, true, (17007/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,9, true⟩, [46, 11, 0, 61, 46], ⟨569, false, (489919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 3, 23, 16, 9, 32, 68], ⟨17, true, (50833/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [48, 4, 24, 17, 48], ⟨379, false, (316193/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [9, 59, 60, 6, 20, 73, 11], ⟨37, true, (202083/500000)⟩⟩]
def state70 : List Endpoint := [⟨37, true, (202083/500000)⟩, ⟨379, false, (316193/1000000)⟩, ⟨17, true, (50833/250000)⟩, ⟨569, false, (489919/1000000)⟩, ⟨369, true, (17007/100000)⟩, ⟨136, true, (47197/250000)⟩, ⟨579, true, (110747/1000000)⟩, ⟨457, true, (27781/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [3, 56, 6, 23, 66, 5, 27], ⟨137, true, (265331/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,9, true⟩, [4, 57, 7, 24, 65, 5], ⟨379, true, (21273/125000)⟩⟩, ⟨.polynomial 39, [74, 4, 62], ⟨15, true, (97333/250000)⟩⟩, ⟨.polynomial 66, [27, 8, 25], ⟨134, true, (229523/500000)⟩⟩, ⟨.polynomial 2, [54, 2, 10], ⟨357, false, (236029/500000)⟩⟩, ⟨.polynomial 43, [68, 13, 62], ⟨378, true, (155109/500000)⟩⟩, ⟨.polynomial 44, [13, 67, 66], ⟨145, true, (64981/200000)⟩⟩, ⟨.polynomial 60, [60, 18, 19, 35, 73], ⟨34, false, (154673/200000)⟩⟩]
def state71 : List Endpoint := [⟨34, false, (154673/200000)⟩, ⟨145, true, (64981/200000)⟩, ⟨378, true, (155109/500000)⟩, ⟨357, false, (236029/500000)⟩, ⟨134, true, (229523/500000)⟩, ⟨15, true, (97333/250000)⟩, ⟨379, true, (21273/125000)⟩, ⟨137, true, (265331/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨34, false, (154673/200000)⟩, ⟨145, true, (64981/200000)⟩, ⟨378, true, (155109/500000)⟩, ⟨357, false, (236029/500000)⟩, ⟨134, true, (229523/500000)⟩, ⟨15, true, (97333/250000)⟩, ⟨379, true, (21273/125000)⟩, ⟨137, true, (265331/1000000)⟩, ⟨37, true, (202083/500000)⟩, ⟨379, false, (316193/1000000)⟩, ⟨17, true, (50833/250000)⟩, ⟨569, false, (489919/1000000)⟩, ⟨579, true, (110747/1000000)⟩, ⟨368, true, (62109/500000)⟩, ⟨135, false, (214147/250000)⟩, ⟨134, false, (675977/1000000)⟩, ⟨13, true, (77783/200000)⟩, ⟨358, true, (166927/1000000)⟩, ⟨357, true, (326049/1000000)⟩, ⟨146, true, (10853/62500)⟩, ⟨345, true, (35853/250000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 19, 20, 22, 27, 30, 36, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 6, [47, 37, 8, 39, 3], ⟨36, true, (91987/500000)⟩⟩, ⟨.polynomial 7, [41, 38, 40, 8, 4], ⟨136, true, (188997/1000000)⟩⟩, ⟨.polynomial 8, [41, 8, 40, 39, 5], ⟨369, true, (42563/250000)⟩⟩, ⟨.polynomial 67, [7, 39, 44, 4, 27], ⟨148, true, (238259/1000000)⟩⟩, ⟨.polynomial 48, [24, 38, 22, 5, 18], ⟨457, true, (139241/1000000)⟩⟩, ⟨.polynomial 49, [45, 41, 22, 6, 30], ⟨345, true, (143757/1000000)⟩⟩, ⟨.polynomial 70, [24, 35, 8, 18, 15], ⟨578, true, (204553/1000000)⟩⟩, ⟨.polynomial 17, [45, 38, 4, 19, 18], ⟨379, true, (6809/40000)⟩⟩]
def state72 : List Endpoint := [⟨379, true, (6809/40000)⟩, ⟨578, true, (204553/1000000)⟩, ⟨345, true, (143757/1000000)⟩, ⟨457, true, (139241/1000000)⟩, ⟨148, true, (238259/1000000)⟩, ⟨369, true, (42563/250000)⟩, ⟨136, true, (188997/1000000)⟩, ⟨36, true, (91987/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 68, [9, 21, 4, 47, 44, 6, 33], ⟨346, true, (48469/500000)⟩⟩, ⟨.polynomial 63, [48, 44, 46, 10, 27, 28, 24], ⟨567, true, (141251/1000000)⟩⟩, ⟨.polynomial 25, [57, 42, 15, 2, 26, 22, 24], ⟨79, true, (92579/500000)⟩⟩, ⟨.polynomial 71, [56, 0, 23], ⟨59, true, (77781/200000)⟩⟩, ⟨.polynomial 28, [51, 49, 2], ⟨357, true, (327251/1000000)⟩⟩, ⟨.polynomial 29, [39, 5, 25], ⟨357, false, (472017/1000000)⟩⟩, ⟨.polynomial 57, [27, 11, 44], ⟨389, true, (38747/100000)⟩⟩, ⟨.polynomial 30, [10, 50, 49], ⟨145, true, (325241/1000000)⟩⟩]
def state73 : List Endpoint := [⟨145, true, (325241/1000000)⟩, ⟨389, true, (38747/100000)⟩, ⟨357, false, (472017/1000000)⟩, ⟨357, true, (327251/1000000)⟩, ⟨59, true, (77781/200000)⟩, ⟨79, true, (92579/500000)⟩, ⟨567, true, (141251/1000000)⟩, ⟨346, true, (48469/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 31, [6, 28, 47], ⟨569, true, (172499/500000)⟩⟩, ⟨.polynomial 72, [10, 29, 46], ⟨589, true, (4083/10000)⟩⟩, ⟨.polynomial 34, [23], ⟨13, true, (97333/250000)⟩⟩, ⟨.polynomial 35, [3], ⟨134, false, (674759/1000000)⟩⟩, ⟨.polynomial 36, [14], ⟨135, false, (856243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [21, 12, 67, 20, 26, 61, 5], ⟨156, true, (377619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [22, 13, 68, 21, 32, 29, 57], ⟨167, true, (127553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, true⟩, [2, 1, 21, 62, 51, 50], ⟨36, false, (466429/1000000)⟩⟩]
def state74 : List Endpoint := [⟨36, false, (466429/1000000)⟩, ⟨167, true, (127553/1000000)⟩, ⟨156, true, (377619/1000000)⟩, ⟨135, false, (856243/1000000)⟩, ⟨134, false, (674759/1000000)⟩, ⟨13, true, (97333/250000)⟩, ⟨589, true, (4083/10000)⟩, ⟨569, true, (172499/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨36, false, (466429/1000000)⟩, ⟨167, true, (127553/1000000)⟩, ⟨135, false, (856243/1000000)⟩, ⟨134, false, (674759/1000000)⟩, ⟨13, true, (97333/250000)⟩, ⟨589, true, (4083/10000)⟩, ⟨569, true, (172499/500000)⟩, ⟨145, true, (325241/1000000)⟩, ⟨389, true, (38747/100000)⟩, ⟨357, false, (472017/1000000)⟩, ⟨357, true, (327251/1000000)⟩, ⟨59, true, (77781/200000)⟩, ⟨79, true, (92579/500000)⟩, ⟨567, true, (141251/1000000)⟩, ⟨379, true, (6809/40000)⟩, ⟨148, true, (238259/1000000)⟩, ⟨378, true, (155109/500000)⟩, ⟨15, true, (97333/250000)⟩, ⟨137, true, (265331/1000000)⟩, ⟨235, true, (301077/1000000)⟩, ⟨48, true, (301077/1000000)⟩, ⟨468, true, (115077/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 20, 26, 29, 31, 45, 46, 47, 50, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 72, 73] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [2, 24, 18, 10, 28, 23], ⟨579, true, (55461/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,9, true⟩, [10, 14, 28, 30, 29, 15], ⟨369, true, (6811/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [24, 8, 0, 31, 6, 19, 35], ⟨16, true, (295781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [25, 2, 17, 13, 7, 20, 36], ⟨17, true, (101821/500000)⟩⟩]
def state75 : List Endpoint := [⟨17, true, (101821/500000)⟩, ⟨16, true, (295781/1000000)⟩, ⟨369, true, (6811/40000)⟩, ⟨579, true, (55461/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-97333/250000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-301077/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-77781/200000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-301077/1000000),[])]
def factor4 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((674759/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-238259/1000000),[])]
def factor7 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-4083/10000),[])]
def factor8 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((674759/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-115077/1000000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-172499/500000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-295781/1000000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-155109/500000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-55461/500000),[])]
def factor15 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-101821/500000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-6811/40000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-327251/1000000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-92579/500000),[])]
def factor24 : Polynomial := [(1,[2]),(-1,[4])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,8,5,9) [6, 7] false
end CoordinateRelation31
def factor31 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (1,[4, 13]), (-1,[2, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (3,6,7,1,0) true (7745089/6250000)
end CoordinateRelation33
def factor33 : Polynomial := [((-19319631/25000000),[2, 5]), ((19319631/25000000),[0, 2]), ((-7745089/6250000),[0, 6]), ((7745089/6250000),[5, 6])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (3481/2500)
end CoordinateRelation34
def factor34 : Polynomial := [((856243/1000000),[2, 11]), ((-536157/1000000),[5, 10]), ((536157/1000000),[2, 5]), ((-3481/2500),[4, 11]), ((3481/2500),[10]), ((-3481/2500),[2])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-38747/100000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (97333/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((97333/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (77781/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((77781/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (301077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((301077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (674759/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((674759/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (238259/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((238259/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (4083/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((4083/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (325241/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((325241/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (115077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((115077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (172499/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((172499/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (295781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((295781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (155109/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((155109/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (55461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((55461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (101821/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((101821/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (6811/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((6811/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (327251/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((327251/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (92579/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((92579/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.simple_cap_costs.1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,5,9) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 3 6 7 1 0 true (3049/10000) (3571/10000) (282/625) (7745089/6250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,6,7) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨367, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,7,1) true (3571/10000) (127553/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨167, true, (127553/1000000)⟩) (by decide +kernel)))
      (square_floor hs (7,1,0) true (282/625) (101821/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨17, true, (101821/500000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨36, false, (466429/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,6)) ≤ (((466429/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,1)) :=
      Bracket.read_sound (b := (0,3,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (2851/5000) (3481/2500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (2851/5000) (325241/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (325241/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (856243/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((856243/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (38747/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((38747/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((130089/1000000),(721/2000)), ((125673/1000000),(117669/250000)), ((15851/20000),(837553/1000000)), ((578591/1000000),(702783/1000000)), ((15851/20000),(26233/31250)), ((159923/250000),(870103/1000000)), ((494241/1000000),(156699/200000)), ((41951/200000),(541829/1000000)), ((273883/1000000),(137311/250000)), ((646357/1000000),(852691/1000000)), ((48167/50000),1), ((130291/1000000),(254483/1000000)), ((125673/1000000),(36499/200000)), ((734717/1000000),1)]

def box0 : Box := [((31/251),(216151/500000)), ((31/251),(287709/500000)), ((529671/1000000),(220/251)), ((23343/55000),(384913/500000)), ((15851/20000),(220/251)), ((283849/500000),(220/251)), ((63621/200000),(220/251)), ((42497/250000),(310533/500000)), ((22789/100000),(161721/250000)), ((554857/1000000),(220/251)), ((702049/1000000),1), ((31/251),(287709/500000)), ((31/251),(432789/1000000)), ((87839/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(216151/500000)⟩, ⟨0,5,true,(283849/500000)⟩, ⟨1,11,false,(287709/500000)⟩, ⟨2,4,true,(567211/1000000)⟩, ⟨2,12,false,(432789/1000000)⟩, ⟨3,1,false,(287709/500000)⟩, ⟨4,3,false,(384913/500000)⟩, ⟨5,4,true,(15851/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(216151/500000)), ((31/251),(287709/500000)), ((529671/1000000),(220/251)), ((23343/55000),(702783/1000000)), ((15851/20000),(220/251)), ((283849/500000),(220/251)), ((392809/1000000),(406143/500000)), ((42497/250000),(541829/1000000)), ((22789/100000),(161721/250000)), ((554857/1000000),(220/251)), ((702049/1000000),1), ((31/251),(253261/500000)), ((31/251),(36499/200000)), ((734717/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,false,(36499/200000)⟩, ⟨6,11,false,(563349/1000000)⟩, ⟨7,11,false,(253261/500000)⟩, ⟨8,3,false,(702783/1000000)⟩, ⟨9,13,true,(734717/1000000)⟩, ⟨10,6,false,(406143/500000)⟩, ⟨11,7,false,(541829/1000000)⟩, ⟨12,6,true,(392809/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(216151/500000)), ((31/251),(287709/500000)), ((529671/1000000),(220/251)), ((23343/55000),(702783/1000000)), ((15851/20000),(220/251)), ((283849/500000),(220/251)), ((461893/1000000),(406143/500000)), ((41951/200000),(541829/1000000)), ((54089/200000),(623081/1000000)), ((142003/250000),(852691/1000000)), ((709203/1000000),1), ((31/251),(253261/500000)), ((31/251),(36499/200000)), ((734717/1000000),1)]
def cutGroup2 : List Cut := [⟨13,10,true,(709203/1000000)⟩, ⟨14,9,false,(852691/1000000)⟩, ⟨15,8,true,(54089/200000)⟩, ⟨16,6,true,(222071/500000)⟩, ⟨17,6,true,(461893/1000000)⟩, ⟨18,9,true,(142003/250000)⟩, ⟨19,8,false,(623081/1000000)⟩, ⟨20,7,true,(41951/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(216151/500000)), ((31/251),(287709/500000)), ((15851/20000),(26233/31250)), ((285903/500000),(702783/1000000)), ((15851/20000),(26233/31250)), ((283849/500000),(220/251)), ((461893/1000000),(156699/200000)), ((41951/200000),(541829/1000000)), ((273883/1000000),(137311/250000)), ((142003/250000),(852691/1000000)), ((709203/1000000),1), ((31/251),(254483/1000000)), ((31/251),(36499/200000)), ((734717/1000000),1)]
def cutGroup3 : List Cut := [⟨21,6,false,(156699/200000)⟩, ⟨22,8,false,(137311/250000)⟩, ⟨23,8,true,(273883/1000000)⟩, ⟨24,2,true,(15851/20000)⟩, ⟨25,2,false,(26233/31250)⟩, ⟨25,3,true,(285903/500000)⟩, ⟨25,11,false,(254483/1000000)⟩, ⟨26,4,false,(26233/31250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(721/2000)), ((24913/200000),(117669/250000)), ((15851/20000),(26233/31250)), ((285903/500000),(702783/1000000)), ((15851/20000),(26233/31250)), ((158277/250000),(870103/1000000)), ((461893/1000000),(156699/200000)), ((41951/200000),(541829/1000000)), ((273883/1000000),(137311/250000)), ((646357/1000000),(852691/1000000)), ((206863/250000),1), ((31/251),(254483/1000000)), ((24913/200000),(36499/200000)), ((734717/1000000),1)]
def cutGroup4 : List Cut := [⟨27,5,false,(870103/1000000)⟩, ⟨28,0,false,(721/2000)⟩, ⟨28,5,true,(158277/250000)⟩, ⟨28,12,true,(24913/200000)⟩, ⟨29,1,true,(24913/200000)⟩, ⟨30,1,false,(117669/250000)⟩, ⟨31,10,true,(206863/250000)⟩, ⟨32,9,true,(646357/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((130089/1000000),(721/2000)), ((125673/1000000),(117669/250000)), ((15851/20000),(837553/1000000)), ((285903/500000),(702783/1000000)), ((15851/20000),(26233/31250)), ((159923/250000),(870103/1000000)), ((494241/1000000),(156699/200000)), ((41951/200000),(541829/1000000)), ((273883/1000000),(137311/250000)), ((646357/1000000),(852691/1000000)), ((105299/125000),1), ((130291/1000000),(254483/1000000)), ((125673/1000000),(36499/200000)), ((734717/1000000),1)]
def cutGroup5 : List Cut := [⟨33,6,true,(494241/1000000)⟩, ⟨34,10,true,(105299/125000)⟩, ⟨35,0,true,(130089/1000000)⟩, ⟨36,1,true,(125673/1000000)⟩, ⟨37,5,true,(159923/250000)⟩, ⟨37,12,true,(125673/1000000)⟩, ⟨38,11,true,(130291/1000000)⟩, ⟨39,2,false,(837553/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨39,3,true,(578591/1000000)⟩, ⟨39,10,true,(48167/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor40.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor40 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCFP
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
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  exact coordinate_false p hbox hs hstate75


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmpmp
