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

/-! The scalar contradiction of the CR/FS route Rpmmpmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmpmm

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

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 3, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩]) ht6 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (5486649741/7875125000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (85077295837503/251000000000000)⟩, ⟨249, true, (511602223/1575025000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (9110724588651/50200000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (5486649741/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((5486649741/7875125000))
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((470329/1000000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (470329/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((470329/1000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (43056657/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((43056657/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (141184267/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((141184267/251000000))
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
    cap_seed hs (0,2,7) true (33757897521397/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((33757897521397/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109815733/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109815733/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (85077295837503/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-85077295837503/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (511602223/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-511602223/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283997310639/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283997310639/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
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
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,4,5,8,9⟩
def clause : Clause := [[(-1,[456, 689]), (-1,[468, 569]), (1,[469, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 4 5 6 8 9
def clause : Clause := [[(1,[568, 349]), (-1,[689, 345]), (-1,[589, 346]), (-1,[569, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (-1,[46, 235]), (1,[26, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (-1,[146, 235]), (1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 2 4 6 8
def clause : Clause := [[(-1,[246, 358]), (-1,[468, 235]), (1,[268, 345]), (-1,[248, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 2 4 6 9
def clause : Clause := [[(-1,[246, 359]), (-1,[469, 235]), (1,[269, 345]), (-1,[249, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (-1,[356, 124]), (1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 1 2 7 8 9
def clause : Clause := [[(-1,[278, 159]), (-1,[789, 125]), (-1,[289, 157]), (1,[279, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (0,3,4,9,1) true (1857769/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (8,4,5,1,0) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(-1,[356, 389]), (1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(1,[467, 358]), (-1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 9 0 3 5 6
def clause : Clause := [[(-1,[35, 679]), (-1,[356, 79]), (1,[56, 379]), (-1,[36, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.supportPent (0,2,3,8,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C79

namespace C80
def terms : SignedPoly := earSupportTerms (2,0,1,5,4) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 7 3 5 1 6
def clause : Clause := [[(1,[135, 67]), (-1,[156, 37]), (-1,[136, 57]), (-1,[356, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 4 6 8 9
def clause : Clause := [[(-1,[468, 359]), (-1,[689, 345]), (-1,[489, 356]), (1,[469, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 5 1 2 6 7 9
def clause : Clause := [[(-1,[267, 159]), (-1,[679, 125]), (1,[279, 156]), (-1,[269, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 1 7 0 2 4 5
def clause : Clause := [[(-1,[24, 157]), (-1,[245, 17]), (1,[45, 127]), (-1,[25, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 6 8 3 4 5 7
def clause : Clause := [[(-1,[345, 678]), (-1,[457, 368]), (-1,[357, 468]), (1,[347, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 6 3 4 7 8
def clause : Clause := [[(1,[347, 268]), (-1,[478, 236]), (-1,[378, 246]), (-1,[348, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 6 9 0 4 5 8
def clause : Clause := [[(-1,[45, 689]), (-1,[458, 69]), (1,[58, 469]), (-1,[48, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,2,5,1,6⟩
def clause : Clause := [[(1,[235, 136]), (-1,[123, 356]), (-1,[236, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.2
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 4 9 1 true (531/1000) (66/125) (38/125) (1857769/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (531/1000) (3905302593403/13805000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 4 5 1 0 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,6) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 0 1 5 4 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 61, 58], ⟨456, false, (284329/1000000)⟩⟩, ⟨.polynomial 1, [7, 59, 56], ⟨568, false, (284329/1000000)⟩⟩, ⟨.polynomial 2, [93, 85, 91, 89, 33], ⟨13, true, (54497/500000)⟩⟩, ⟨.polynomial 3, [94, 60, 90, 76, 21], ⟨38, true, (99877/1000000)⟩⟩, ⟨.polynomial 3, [95, 61, 91, 77, 30], ⟨235, true, (133703/1000000)⟩⟩, ⟨.polynomial 4, [93, 63, 92, 66, 15], ⟨36, true, (16067/100000)⟩⟩, ⟨.polynomial 5, [68, 64, 67, 65, 16], ⟨136, true, (38249/200000)⟩⟩, ⟨.polynomial 6, [69, 56, 67, 59, 17], ⟨148, true, (70839/500000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (70839/500000)⟩, ⟨136, true, (38249/200000)⟩, ⟨36, true, (16067/100000)⟩, ⟨235, true, (133703/1000000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨13, true, (54497/500000)⟩, ⟨568, false, (284329/1000000)⟩, ⟨456, false, (284329/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [95, 60, 91, 71, 15], ⟨45, true, (257411/1000000)⟩⟩, ⟨.polynomial 8, [96, 53, 91, 68, 32], ⟨357, true, (149273/1000000)⟩⟩, ⟨.polynomial 9, [97, 52, 91, 68, 15], ⟨56, true, (115357/500000)⟩⟩, ⟨.polynomial 10, [100, 63, 94, 82, 25], ⟨14, true, (23369/125000)⟩⟩, ⟨.polynomial 11, [83, 56, 79, 59, 15], ⟨127, true, (133653/1000000)⟩⟩, ⟨.polynomial 12, [75, 57, 72, 60, 16], ⟨137, true, (159911/1000000)⟩⟩, ⟨.polynomial 13, [75, 56, 72, 59, 13], ⟨369, true, (4867/40000)⟩⟩, ⟨.polynomial 14, [66, 49, 61, 57, 13], ⟨469, true, (4867/40000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (4867/40000)⟩, ⟨369, true, (4867/40000)⟩, ⟨137, true, (159911/1000000)⟩, ⟨127, true, (133653/1000000)⟩, ⟨14, true, (23369/125000)⟩, ⟨56, true, (115357/500000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (257411/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [50, 79, 55, 77, 58, 76, 24], ⟨568, true, (471/5000)⟩⟩, ⟨.polynomial 16, [107, 75, 87, 104, 102, 12, 27], ⟨26, true, (186339/1000000)⟩⟩, ⟨.polynomial 17, [54, 105, 95, 76, 96, 8, 24], ⟨67, true, (94709/500000)⟩⟩, ⟨.polynomial 18, [97, 75, 53, 106, 95, 77, 25], ⟨69, true, (215069/1000000)⟩⟩, ⟨.polynomial 19, [91, 78, 68, 15, 90, 79, 30], ⟨126, true, (223991/1000000)⟩⟩, ⟨.polynomial 20, [91, 78, 67, 16, 90, 79, 31], ⟨268, true, (49997/500000)⟩⟩, ⟨.polynomial 21, [92, 78, 6, 17, 90, 80, 32], ⟨269, true, (30797/200000)⟩⟩, ⟨.polynomial 22, [56, 82, 60, 13, 61, 80, 28], ⟨178, true, (118313/1000000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (118313/1000000)⟩, ⟨269, true, (30797/200000)⟩, ⟨268, true, (49997/500000)⟩, ⟨126, true, (223991/1000000)⟩, ⟨69, true, (215069/1000000)⟩, ⟨67, true, (94709/500000)⟩, ⟨26, true, (186339/1000000)⟩, ⟨568, true, (471/5000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [19, 72, 82, 95, 98, 76, 33], ⟨256, true, (23399/250000)⟩⟩, ⟨.polynomial 24, [84, 110, 108, 86, 22, 76, 52], ⟨146, true, (12171/125000)⟩⟩, ⟨.polynomial 25, [91, 69, 59, 93, 90, 70, 27], ⟨279, true, (100959/1000000)⟩⟩, ⟨.polynomial 26, [81, 70, 60, 86, 80, 71, 28], ⟨379, true, (61213/500000)⟩⟩, ⟨.polynomial 27, [118, 72, 99, 110, 117, 78, 52], ⟨257, true, (103921/1000000)⟩⟩, ⟨.polynomial 28, [116, 67, 112, 1, 26, 69, 36], ⟨79, true, (21347/200000)⟩⟩, ⟨.polynomial 29, [12, 115, 100], ⟨24, true, (372339/1000000)⟩⟩, ⟨.polynomial 30, [25, 116, 92], ⟨34, true, (34667/100000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (34667/100000)⟩, ⟨24, true, (372339/1000000)⟩, ⟨79, true, (21347/200000)⟩, ⟨257, true, (103921/1000000)⟩, ⟨379, true, (61213/500000)⟩, ⟨279, true, (100959/1000000)⟩, ⟨146, true, (12171/125000)⟩, ⟨256, true, (23399/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [21, 110, 15], ⟨58, true, (208957/500000)⟩⟩, ⟨.polynomial 32, [115, 3, 73], ⟨59, true, (58547/200000)⟩⟩, ⟨.polynomial 33, [15, 112, 70], ⟨78, true, (187709/500000)⟩⟩, ⟨.polynomial 34, [113, 15, 69], ⟨89, true, (401069/1000000)⟩⟩, ⟨.polynomial 35, [106, 11, 87], ⟨245, true, (69899/250000)⟩⟩, ⟨.polynomial 36, [8, 10, 77], ⟨259, true, (7447/25000)⟩⟩, ⟨.polynomial 37, [16, 15, 72], ⟨289, true, (346979/1000000)⟩⟩, ⟨.polynomial 38, [97, 94, 22], ⟨358, true, (1401/5000)⟩⟩]
def state4 : List Endpoint := [⟨358, true, (1401/5000)⟩, ⟨289, true, (346979/1000000)⟩, ⟨259, true, (7447/25000)⟩, ⟨245, true, (69899/250000)⟩, ⟨89, true, (401069/1000000)⟩, ⟨78, true, (187709/500000)⟩, ⟨59, true, (58547/200000)⟩, ⟨58, true, (208957/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [30, 12, 80], ⟨359, true, (364699/1000000)⟩⟩, ⟨.polynomial 40, [96, 26, 75], ⟨389, true, (12307/40000)⟩⟩, ⟨.polynomial 41, [86, 83, 18], ⟨158, true, (304313/1000000)⟩⟩, ⟨.polynomial 42, [85, 45], ⟨469, true, (2356/15625)⟩⟩, ⟨.polynomial 43, [127], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 44, [97], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 45, [109], ⟨135, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, false⟩, [79, 117, 132, 29, 77, 71], ⟨16, false, (24337/40000)⟩⟩]
def state5 : List Endpoint := [⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨469, true, (2356/15625)⟩, ⟨158, true, (304313/1000000)⟩, ⟨389, true, (12307/40000)⟩, ⟨359, true, (364699/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨469, true, (2356/15625)⟩, ⟨158, true, (304313/1000000)⟩, ⟨389, true, (12307/40000)⟩, ⟨359, true, (364699/1000000)⟩, ⟨358, true, (1401/5000)⟩, ⟨289, true, (346979/1000000)⟩, ⟨259, true, (7447/25000)⟩, ⟨245, true, (69899/250000)⟩, ⟨89, true, (401069/1000000)⟩, ⟨78, true, (187709/500000)⟩, ⟨59, true, (58547/200000)⟩, ⟨58, true, (208957/500000)⟩, ⟨34, true, (34667/100000)⟩, ⟨24, true, (372339/1000000)⟩, ⟨79, true, (21347/200000)⟩, ⟨257, true, (103921/1000000)⟩, ⟨146, true, (12171/125000)⟩, ⟨256, true, (23399/250000)⟩, ⟨178, true, (118313/1000000)⟩, ⟨269, true, (30797/200000)⟩, ⟨268, true, (49997/500000)⟩, ⟨126, true, (223991/1000000)⟩, ⟨67, true, (94709/500000)⟩, ⟨26, true, (186339/1000000)⟩, ⟨568, true, (471/5000)⟩, ⟨137, true, (159911/1000000)⟩, ⟨127, true, (133653/1000000)⟩, ⟨14, true, (23369/125000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨45, true, (257411/1000000)⟩, ⟨148, true, (70839/500000)⟩, ⟨136, true, (38249/200000)⟩, ⟨36, true, (16067/100000)⟩, ⟨235, true, (133703/1000000)⟩, ⟨38, true, (99877/1000000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨459, false, (81125613/172562500)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨345, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (85077295837503/251000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (9110724588651/50200000000000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 88, 91, 92, 94, 95, 97, 98, 100, 106, 107, 108, 109, 110, 111, 114, 115, 117, 118, 119, 120, 121, 123, 126, 127, 128, 130, 131, 132, 133, 134, 135, 137, 139] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 85, 102, 36, 100, 83, 81], ⟨156, true, (61443/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 86, 103, 37, 100, 33, 81], ⟨567, true, (49667/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [62, 78, 100, 101, 61, 59], ⟨78, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [63, 79, 101, 102, 61, 100], ⟨79, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 80, 102, 103, 21, 15, 96], ⟨247, true, (79853/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 81, 103, 104, 32, 26, 30], ⟨267, true, (62519/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [66, 82, 104, 105, 9, 7], ⟨137, false, (119623/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [67, 83, 105, 106, 43, 89, 42], ⟨367, true, (116379/1000000)⟩⟩]
def state6 : List Endpoint := [⟨367, true, (116379/1000000)⟩, ⟨137, false, (119623/250000)⟩, ⟨267, true, (62519/500000)⟩, ⟨247, true, (79853/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨78, false, (735583/1000000)⟩, ⟨567, true, (49667/500000)⟩, ⟨156, true, (61443/200000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [68, 84, 106, 107, 109, 87, 42], ⟨478, true, (31517/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [69, 85, 107, 108, 24, 14], ⟨578, true, (101769/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,3, false⟩, [68, 84, 28, 109, 116, 47, 103], ⟨237, true, (49791/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [8, 83, 107, 37, 44, 91, 90], ⟨456, true, (56893/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [66, 0, 33, 103, 106, 96, 20], ⟨368, true, (118231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,5, false⟩, [65, 17, 36, 104, 80, 75, 27], ⟨56, false, (9152/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,8, true⟩, [65, 90, 44, 33, 64, 63], ⟨278, false, (37213/50000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [0, 87, 39, 9, 26, 95, 94], ⟨456, true, (29079/250000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (29079/250000)⟩, ⟨278, false, (37213/50000)⟩, ⟨56, false, (9152/15625)⟩, ⟨368, true, (118231/1000000)⟩, ⟨456, true, (56893/500000)⟩, ⟨237, true, (49791/500000)⟩, ⟨578, true, (101769/1000000)⟩, ⟨478, true, (31517/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [63, 0, 98, 101, 32, 120], ⟨36, true, (86641/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [64, 1, 99, 102, 20, 48, 117], ⟨16, true, (227917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [65, 2, 100, 103, 7, 13, 37], ⟨267, true, (143907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [66, 3, 101, 104, 20, 61], ⟨156, false, (547091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [67, 4, 102, 105, 64, 61], ⟨569, false, (109633/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [22, 97, 50, 53, 59, 80, 78], ⟨78, false, (144997/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [23, 98, 51, 54, 67, 65], ⟨378, false, (276139/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [24, 99, 52, 55, 110, 104], ⟨457, true, (3/32)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (3/32)⟩, ⟨378, false, (276139/500000)⟩, ⟨78, false, (144997/200000)⟩, ⟨569, false, (109633/200000)⟩, ⟨156, false, (547091/1000000)⟩, ⟨267, true, (143907/1000000)⟩, ⟨16, true, (227917/1000000)⟩, ⟨36, true, (86641/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [69, 52, 11, 106, 127, 38, 36], ⟨69, true, (31609/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [70, 53, 12, 107, 118, 35, 34], ⟨269, true, (97361/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [71, 54, 13, 108, 33, 32], ⟨369, true, (30503/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [4, 99, 14, 19, 114, 3, 106], ⟨456, true, (124481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [70, 104, 106, 4, 44, 132, 31], ⟨37, true, (331633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, true⟩, [71, 105, 107, 5, 83, 82], ⟨247, false, (700743/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [9, 101, 104, 28, 130, 12, 127], ⟨17, true, (29489/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [10, 102, 105, 29, 120, 56, 119], ⟨127, true, (156951/1000000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (156951/1000000)⟩, ⟨17, true, (29489/200000)⟩, ⟨247, false, (700743/1000000)⟩, ⟨37, true, (331633/1000000)⟩, ⟨456, true, (124481/1000000)⟩, ⟨369, true, (30503/200000)⟩, ⟨269, true, (97361/500000)⟩, ⟨69, true, (31609/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, true, (156951/1000000)⟩, ⟨17, true, (29489/200000)⟩, ⟨247, false, (700743/1000000)⟩, ⟨37, true, (331633/1000000)⟩, ⟨456, true, (124481/1000000)⟩, ⟨369, true, (30503/200000)⟩, ⟨269, true, (97361/500000)⟩, ⟨69, true, (31609/125000)⟩, ⟨457, true, (3/32)⟩, ⟨78, false, (144997/200000)⟩, ⟨156, false, (547091/1000000)⟩, ⟨267, true, (143907/1000000)⟩, ⟨36, true, (86641/500000)⟩, ⟨56, false, (9152/15625)⟩, ⟨368, true, (118231/1000000)⟩, ⟨578, true, (101769/1000000)⟩, ⟨478, true, (31517/250000)⟩, ⟨367, true, (116379/1000000)⟩, ⟨137, false, (119623/250000)⟩, ⟨79, false, (92177/200000)⟩, ⟨567, true, (49667/500000)⟩, ⟨156, true, (61443/200000)⟩, ⟨16, false, (24337/40000)⟩, ⟨135, false, (721/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨469, true, (2356/15625)⟩, ⟨359, true, (364699/1000000)⟩, ⟨78, true, (187709/500000)⟩, ⟨24, true, (372339/1000000)⟩, ⟨257, true, (103921/1000000)⟩, ⟨146, true, (12171/125000)⟩, ⟨178, true, (118313/1000000)⟩, ⟨268, true, (49997/500000)⟩, ⟨568, true, (471/5000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨235, true, (133703/1000000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨158, false, (52053623017/63001000000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 18, 19, 22, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 39, 45, 49, 51, 52, 54, 56, 60, 64, 67, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 120, 122, 123, 124, 126, 127, 128, 129, 131, 133, 134, 136, 137, 138] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 46, [25, 53], ⟨39, true, (56869/250000)⟩⟩, ⟨.polynomial 47, [92, 55], ⟨148, true, (20677/125000)⟩⟩, ⟨.polynomial 48, [14, 94, 82], ⟨34, true, (179641/500000)⟩⟩, ⟨.polynomial 49, [93, 4, 76], ⟨15, true, (66689/200000)⟩⟩, ⟨.polynomial 50, [92, 11, 71], ⟨89, true, (54859/125000)⟩⟩, ⟨.polynomial 51, [89, 11, 31], ⟨249, true, (219253/500000)⟩⟩, ⟨.polynomial 52, [36, 6, 79], ⟨125, true, (22117/62500)⟩⟩, ⟨.polynomial 53, [18, 40, 76], ⟨278, true, (336901/1000000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (336901/1000000)⟩, ⟨125, true, (22117/62500)⟩, ⟨249, true, (219253/500000)⟩, ⟨89, true, (54859/125000)⟩, ⟨15, true, (66689/200000)⟩, ⟨34, true, (179641/500000)⟩, ⟨148, true, (20677/125000)⟩, ⟨39, true, (56869/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [41, 14, 75], ⟨289, true, (96929/250000)⟩⟩, ⟨.polynomial 0, [89, 86, 13], ⟨345, true, (310481/1000000)⟩⟩, ⟨.polynomial 1, [87, 24, 44], ⟨358, true, (305431/1000000)⟩⟩, ⟨.polynomial 55, [28, 25, 80], ⟨378, true, (32761/100000)⟩⟩, ⟨.polynomial 56, [26, 17, 79], ⟨389, true, (181873/500000)⟩⟩, ⟨.polynomial 57, [21, 88, 86], ⟨145, true, (1119/4000)⟩⟩, ⟨.polynomial 58, [87, 29, 46], ⟨158, true, (156541/500000)⟩⟩, ⟨.polynomial 59, [35, 86, 83], ⟨569, true, (142667/500000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (142667/500000)⟩, ⟨158, true, (156541/500000)⟩, ⟨145, true, (1119/4000)⟩, ⟨389, true, (181873/500000)⟩, ⟨378, true, (32761/100000)⟩, ⟨358, true, (305431/1000000)⟩, ⟨345, true, (310481/1000000)⟩, ⟨289, true, (96929/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [31, 87, 82], ⟨589, true, (287769/1000000)⟩⟩, ⟨.polynomial 61, [112, 95, 42, 54, 78], ⟨123, true, (98759/1000000)⟩⟩, ⟨.polynomial 3, [113, 7, 111, 104, 70], ⟨38, true, (103141/1000000)⟩⟩, ⟨.polynomial 3, [114, 8, 112, 105, 79], ⟨235, true, (138073/1000000)⟩⟩, ⟨.polynomial 62, [115, 8, 23, 106, 80], ⟨237, true, (108997/1000000)⟩⟩, ⟨.polynomial 63, [116, 8, 20, 107, 81], ⟨239, true, (391/4000)⟩⟩, ⟨.polynomial 4, [19, 99, 115, 102, 67], ⟨36, true, (5493/31250)⟩⟩, ⟨.polynomial 64, [100, 10, 50, 37, 66], ⟨369, true, (81801/500000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (81801/500000)⟩, ⟨36, true, (5493/31250)⟩, ⟨239, true, (391/4000)⟩, ⟨237, true, (108997/1000000)⟩, ⟨235, true, (138073/1000000)⟩, ⟨38, true, (103141/1000000)⟩, ⟨123, true, (98759/1000000)⟩, ⟨589, true, (287769/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [117, 10, 20, 14, 47], ⟨45, true, (349103/1000000)⟩⟩, ⟨.polynomial 65, [118, 46, 21, 102, 48], ⟨56, true, (2687/10000)⟩⟩, ⟨.polynomial 66, [16, 99, 61, 12, 49], ⟨457, true, (48983/500000)⟩⟩, ⟨.polynomial 67, [62, 12, 16, 100, 50], ⟨578, true, (13027/125000)⟩⟩, ⟨.polynomial 68, [53, 14, 24, 109, 51], ⟨14, true, (310591/1000000)⟩⟩, ⟨.polynomial 69, [54, 101, 118, 107, 86], ⟨139, true, (2279/20000)⟩⟩, ⟨.polynomial 70, [111, 100, 0, 105, 48], ⟨149, true, (53591/500000)⟩⟩, ⟨.polynomial 71, [120, 97, 26, 101, 50], ⟨189, true, (26831/250000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (26831/250000)⟩, ⟨149, true, (53591/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (310591/1000000)⟩, ⟨578, true, (13027/125000)⟩, ⟨457, true, (48983/500000)⟩, ⟨56, true, (2687/10000)⟩, ⟨45, true, (349103/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [99, 22, 15, 112, 16, 111, 76], ⟨568, true, (99443/1000000)⟩⟩, ⟨.polynomial 16, [62, 110, 117, 126, 125, 13, 78], ⟨26, true, (205659/1000000)⟩⟩, ⟨.polynomial 17, [103, 127, 62, 111, 122, 69, 77], ⟨67, true, (208483/1000000)⟩⟩, ⟨.polynomial 18, [123, 62, 102, 128, 30, 112, 78], ⟨69, true, (263627/1000000)⟩⟩, ⟨.polynomial 19, [121, 113, 67, 16, 120, 114, 81], ⟨126, true, (226137/1000000)⟩⟩, ⟨.polynomial 20, [121, 26, 111, 17, 120, 114, 82], ⟨268, true, (21217/200000)⟩⟩, ⟨.polynomial 21, [122, 65, 64, 18, 32, 115, 83], ⟨269, true, (101543/500000)⟩⟩, ⟨.polynomial 72, [108, 29, 55, 116, 113, 74, 82], ⟨467, true, (28959/250000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (28959/250000)⟩, ⟨269, true, (101543/500000)⟩, ⟨268, true, (21217/200000)⟩, ⟨126, true, (226137/1000000)⟩, ⟨69, true, (263627/1000000)⟩, ⟨67, true, (208483/1000000)⟩, ⟨26, true, (205659/1000000)⟩, ⟨568, true, (99443/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [106, 118, 8, 75, 110, 29, 82], ⟨178, true, (124417/1000000)⟩⟩, ⟨.polynomial 24, [119, 133, 37, 121, 66, 45, 102], ⟨146, true, (32801/250000)⟩⟩, ⟨.polynomial 25, [34, 114, 108, 35, 33, 115, 81], ⟨279, true, (121393/1000000)⟩⟩, ⟨.polynomial 73, [60, 115, 111, 121, 19, 116, 53], ⟨379, true, (4301/31250)⟩⟩, ⟨.polynomial 74, [131, 65, 129, 121, 26, 48, 68], ⟨256, true, (58613/500000)⟩⟩, ⟨.polynomial 27, [74, 118, 130, 135, 139, 18, 103], ⟨257, true, (116063/1000000)⟩⟩, ⟨.polynomial 75, [43, 119, 36, 47, 139, 121, 105], ⟨137, true, (186161/1000000)⟩⟩, ⟨.polynomial 28, [140, 117, 43, 3, 72, 118, 70], ⟨79, true, (167959/1000000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (167959/1000000)⟩, ⟨137, true, (186161/1000000)⟩, ⟨257, true, (116063/1000000)⟩, ⟨256, true, (58613/500000)⟩, ⟨379, true, (4301/31250)⟩, ⟨279, true, (121393/1000000)⟩, ⟨146, true, (32801/250000)⟩, ⟨178, true, (124417/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨79, true, (167959/1000000)⟩, ⟨137, true, (186161/1000000)⟩, ⟨257, true, (116063/1000000)⟩, ⟨256, true, (58613/500000)⟩, ⟨279, true, (121393/1000000)⟩, ⟨146, true, (32801/250000)⟩, ⟨178, true, (124417/1000000)⟩, ⟨467, true, (28959/250000)⟩, ⟨269, true, (101543/500000)⟩, ⟨268, true, (21217/200000)⟩, ⟨126, true, (226137/1000000)⟩, ⟨69, true, (263627/1000000)⟩, ⟨67, true, (208483/1000000)⟩, ⟨26, true, (205659/1000000)⟩, ⟨568, true, (99443/1000000)⟩, ⟨149, true, (53591/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨14, true, (310591/1000000)⟩, ⟨578, true, (13027/125000)⟩, ⟨457, true, (48983/500000)⟩, ⟨56, true, (2687/10000)⟩, ⟨45, true, (349103/1000000)⟩, ⟨369, true, (81801/500000)⟩, ⟨36, true, (5493/31250)⟩, ⟨239, true, (391/4000)⟩, ⟨237, true, (108997/1000000)⟩, ⟨235, true, (138073/1000000)⟩, ⟨38, true, (103141/1000000)⟩, ⟨378, true, (32761/100000)⟩, ⟨345, true, (310481/1000000)⟩, ⟨15, true, (66689/200000)⟩, ⟨148, true, (20677/125000)⟩, ⟨39, true, (56869/250000)⟩, ⟨127, true, (156951/1000000)⟩, ⟨17, true, (29489/200000)⟩, ⟨247, false, (700743/1000000)⟩, ⟨456, true, (124481/1000000)⟩, ⟨78, false, (144997/200000)⟩, ⟨56, false, (9152/15625)⟩, ⟨368, true, (118231/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 36, 38, 44, 46, 47, 48, 49, 50, 52, 57, 61, 62, 70, 83, 84, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 76, [95, 70, 79, 0, 23, 73, 38], ⟨379, true, (34669/250000)⟩⟩, ⟨.polynomial 29, [14, 95, 87], ⟨24, true, (391659/1000000)⟩⟩, ⟨.polynomial 30, [25, 96, 84], ⟨34, true, (22611/62500)⟩⟩, ⟨.polynomial 32, [95, 3, 76], ⟨59, true, (353959/1000000)⟩⟩, ⟨.polynomial 33, [16, 94, 75], ⟨78, true, (394483/1000000)⟩⟩, ⟨.polynomial 33, [17, 42, 76], ⟨68, false, (211751/500000)⟩⟩, ⟨.polynomial 34, [96, 17, 75], ⟨89, true, (449627/1000000)⟩⟩, ⟨.polynomial 35, [93, 10, 43], ⟨245, true, (334707/1000000)⟩⟩]
def state16 : List Endpoint := [⟨245, true, (334707/1000000)⟩, ⟨89, true, (449627/1000000)⟩, ⟨68, false, (211751/500000)⟩, ⟨78, true, (394483/1000000)⟩, ⟨59, true, (353959/1000000)⟩, ⟨34, true, (22611/62500)⟩, ⟨24, true, (391659/1000000)⟩, ⟨379, true, (34669/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 77, [10, 41, 83], ⟨125, true, (183007/500000)⟩⟩, ⟨.polynomial 36, [11, 13, 82], ⟨259, true, (41307/125000)⟩⟩, ⟨.polynomial 37, [19, 18, 79], ⟨289, true, (402171/1000000)⟩⟩, ⟨.polynomial 38, [90, 50, 25], ⟨358, true, (155337/500000)⟩⟩, ⟨.polynomial 39, [53, 11, 85], ⟨359, true, (380949/1000000)⟩⟩, ⟨.polynomial 40, [52, 35, 82], ⟨389, true, (374833/1000000)⟩⟩, ⟨.polynomial 78, [33, 91, 89], ⟨145, true, (141983/500000)⟩⟩, ⟨.polynomial 41, [90, 33, 21], ⟨158, true, (321633/1000000)⟩⟩]
def state17 : List Endpoint := [⟨158, true, (321633/1000000)⟩, ⟨145, true, (141983/500000)⟩, ⟨389, true, (374833/1000000)⟩, ⟨359, true, (380949/1000000)⟩, ⟨358, true, (155337/500000)⟩, ⟨289, true, (402171/1000000)⟩, ⟨259, true, (41307/125000)⟩, ⟨125, true, (183007/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 79, [29, 10], ⟨28, true, (3013/25000)⟩⟩, ⟨.polynomial 43, [47], ⟨13, true, (66689/200000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (358017/500000)⟩⟩, ⟨.polynomial 45, [48], ⟨135, false, (689519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [84, 102, 114, 43, 50, 100, 5], ⟨156, true, (317191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [85, 103, 115, 44, 113, 62, 40], ⟨567, true, (10039/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [81, 97, 56, 114, 20, 14, 109], ⟨247, true, (180857/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [82, 98, 57, 115, 36, 26, 33], ⟨267, true, (72517/500000)⟩⟩]
def state18 : List Endpoint := [⟨267, true, (72517/500000)⟩, ⟨247, true, (180857/500000)⟩, ⟨567, true, (10039/100000)⟩, ⟨156, true, (317191/1000000)⟩, ⟨135, false, (689519/1000000)⟩, ⟨134, false, (358017/500000)⟩, ⟨13, true, (66689/200000)⟩, ⟨28, true, (3013/25000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [83, 99, 58, 116, 47, 103, 66], ⟨367, true, (118507/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [84, 100, 59, 117, 118, 103, 56], ⟨478, true, (129413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 40, 116, 46, 123, 52, 114], ⟨236, true, (48891/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [64, 98, 117, 39, 48, 46, 105], ⟨456, true, (126489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [63, 35, 4, 114, 116, 109, 56], ⟨368, true, (15517/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [77, 1, 108, 111, 26, 124], ⟨36, true, (176269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [78, 2, 109, 112, 12, 47, 60], ⟨16, true, (40157/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [79, 3, 110, 113, 56, 8, 33], ⟨267, true, (40091/250000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (40091/250000)⟩, ⟨16, true, (40157/125000)⟩, ⟨36, true, (176269/1000000)⟩, ⟨368, true, (15517/125000)⟩, ⟨456, true, (126489/1000000)⟩, ⟨236, true, (48891/500000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨367, true, (118507/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨267, true, (40091/250000)⟩, ⟨16, true, (40157/125000)⟩, ⟨36, true, (176269/1000000)⟩, ⟨368, true, (15517/125000)⟩, ⟨456, true, (126489/1000000)⟩, ⟨236, true, (48891/500000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨367, true, (118507/1000000)⟩, ⟨567, true, (10039/100000)⟩, ⟨156, true, (317191/1000000)⟩, ⟨135, false, (689519/1000000)⟩, ⟨134, false, (358017/500000)⟩, ⟨13, true, (66689/200000)⟩, ⟨28, true, (3013/25000)⟩, ⟨158, true, (321633/1000000)⟩, ⟨145, true, (141983/500000)⟩, ⟨389, true, (374833/1000000)⟩, ⟨359, true, (380949/1000000)⟩, ⟨358, true, (155337/500000)⟩, ⟨289, true, (402171/1000000)⟩, ⟨259, true, (41307/125000)⟩, ⟨125, true, (183007/500000)⟩, ⟨89, true, (449627/1000000)⟩, ⟨78, true, (394483/1000000)⟩, ⟨59, true, (353959/1000000)⟩, ⟨34, true, (22611/62500)⟩, ⟨24, true, (391659/1000000)⟩, ⟨137, true, (186161/1000000)⟩, ⟨257, true, (116063/1000000)⟩, ⟨256, true, (58613/500000)⟩, ⟨146, true, (32801/250000)⟩, ⟨126, true, (226137/1000000)⟩, ⟨568, true, (99443/1000000)⟩, ⟨149, true, (53591/500000)⟩, ⟨139, true, (2279/20000)⟩, ⟨239, true, (391/4000)⟩, ⟨38, true, (103141/1000000)⟩, ⟨345, true, (310481/1000000)⟩, ⟨15, true, (66689/200000)⟩, ⟨39, true, (56869/250000)⟩, ⟨16, false, (24337/40000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨258, false, (52059629949/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨129, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 33, 34, 35, 37, 42, 46, 47, 48, 56, 59, 61, 62, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [48, 4, 79, 82, 10, 44], ⟨156, false, (26403/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 1,9, true⟩, [49, 5, 80, 83, 35, 34, 75], ⟨169, true, (50719/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [12, 77, 29, 43, 38, 60, 58], ⟨78, false, (717627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [13, 78, 30, 44, 92, 57, 56], ⟨247, false, (347691/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,8, true⟩, [14, 79, 31, 45, 92, 55, 54], ⟨278, false, (710071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 80, 32, 46, 53, 16], ⟨347, false, (553121/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 81, 33, 47, 53, 51], ⟨378, false, (537627/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 82, 34, 48, 44, 22], ⟨457, true, (12919/125000)⟩⟩]
def state20 : List Endpoint := [⟨457, true, (12919/125000)⟩, ⟨378, false, (537627/1000000)⟩, ⟨347, false, (553121/1000000)⟩, ⟨278, false, (710071/1000000)⟩, ⟨247, false, (347691/500000)⟩, ⟨78, false, (717627/1000000)⟩, ⟨169, true, (50719/500000)⟩, ⟨156, false, (26403/50000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [18, 83, 35, 49, 26, 22], ⟨578, true, (27883/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [56, 41, 12, 88, 48, 33, 31], ⟨69, true, (152393/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [57, 42, 13, 89, 45, 30, 29], ⟨269, true, (219363/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [58, 43, 14, 90, 28, 27], ⟨369, true, (87331/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [59, 44, 15, 91, 58, 55], ⟨569, false, (6789/12500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [6, 84, 16, 20, 50, 5, 91], ⟨456, true, (13301/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 89, 91, 6, 39, 109, 26], ⟨37, true, (92643/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 85, 88, 23, 53, 16, 106], ⟨17, true, (173257/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (173257/1000000)⟩, ⟨37, true, (92643/250000)⟩, ⟨456, true, (13301/100000)⟩, ⟨569, false, (6789/12500)⟩, ⟨369, true, (87331/500000)⟩, ⟨269, true, (219363/1000000)⟩, ⟨69, true, (152393/500000)⟩, ⟨578, true, (27883/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [3, 86, 89, 24, 37, 47, 100], ⟨127, true, (81273/500000)⟩⟩, ⟨.polynomial 80, [43, 71], ⟨25, true, (245549/1000000)⟩⟩, ⟨.polynomial 46, [30, 73], ⟨39, true, (135933/500000)⟩⟩, ⟨.polynomial 48, [21, 113, 101], ⟨34, true, (362269/1000000)⟩⟩, ⟨.polynomial 49, [112, 4, 95], ⟨15, true, (359257/1000000)⟩⟩, ⟨.polynomial 50, [111, 11, 90], ⟨89, true, (245393/500000)⟩⟩, ⟨.polynomial 81, [108, 51, 8], ⟨245, true, (85809/250000)⟩⟩, ⟨.polynomial 52, [51, 6, 98], ⟨125, true, (371609/1000000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (371609/1000000)⟩, ⟨245, true, (85809/250000)⟩, ⟨89, true, (245393/500000)⟩, ⟨15, true, (359257/1000000)⟩, ⟨34, true, (362269/1000000)⟩, ⟨39, true, (135933/500000)⟩, ⟨25, true, (245549/1000000)⟩, ⟨127, true, (81273/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [106, 103, 10], ⟨345, true, (31901/100000)⟩⟩, ⟨.polynomial 1, [104, 28, 57], ⟨358, true, (316579/1000000)⟩⟩, ⟨.polynomial 55, [33, 29, 97], ⟨378, true, (335643/1000000)⟩⟩, ⟨.polynomial 56, [30, 15, 96], ⟨389, true, (195899/500000)⟩⟩, ⟨.polynomial 57, [20, 105, 103], ⟨145, true, (36169/125000)⟩⟩, ⟨.polynomial 59, [37, 102, 99], ⟨569, true, (28639/100000)⟩⟩, ⟨.polynomial 60, [21, 103, 98], ⟨589, true, (74383/250000)⟩⟩, ⟨.polynomial 3, [128, 5, 126, 119, 93], ⟨235, true, (34979/250000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (34979/250000)⟩, ⟨589, true, (74383/250000)⟩, ⟨569, true, (28639/100000)⟩, ⟨145, true, (36169/125000)⟩, ⟨389, true, (195899/500000)⟩, ⟨378, true, (335643/1000000)⟩, ⟨358, true, (316579/1000000)⟩, ⟨345, true, (31901/100000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨235, true, (34979/250000)⟩, ⟨589, true, (74383/250000)⟩, ⟨569, true, (28639/100000)⟩, ⟨145, true, (36169/125000)⟩, ⟨389, true, (195899/500000)⟩, ⟨378, true, (335643/1000000)⟩, ⟨358, true, (316579/1000000)⟩, ⟨345, true, (31901/100000)⟩, ⟨125, true, (371609/1000000)⟩, ⟨245, true, (85809/250000)⟩, ⟨89, true, (245393/500000)⟩, ⟨15, true, (359257/1000000)⟩, ⟨34, true, (362269/1000000)⟩, ⟨39, true, (135933/500000)⟩, ⟨25, true, (245549/1000000)⟩, ⟨17, true, (173257/1000000)⟩, ⟨37, true, (92643/250000)⟩, ⟨456, true, (13301/100000)⟩, ⟨269, true, (219363/1000000)⟩, ⟨347, false, (553121/1000000)⟩, ⟨278, false, (710071/1000000)⟩, ⟨247, false, (347691/500000)⟩, ⟨78, false, (717627/1000000)⟩, ⟨169, true, (50719/500000)⟩, ⟨156, false, (26403/50000)⟩, ⟨267, true, (40091/250000)⟩, ⟨368, true, (15517/125000)⟩, ⟨236, true, (48891/500000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨367, true, (118507/1000000)⟩, ⟨156, true, (317191/1000000)⟩, ⟨135, false, (689519/1000000)⟩, ⟨134, false, (358017/500000)⟩, ⟨13, true, (66689/200000)⟩, ⟨28, true, (3013/25000)⟩, ⟨359, true, (380949/1000000)⟩, ⟨78, true, (394483/1000000)⟩, ⟨24, true, (391659/1000000)⟩, ⟨146, true, (32801/250000)⟩, ⟨16, false, (24337/40000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (283997310639/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 39, 41, 42, 43, 44, 45, 49, 55, 58, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [93, 5, 16, 84, 59], ⟨237, true, (116763/1000000)⟩⟩, ⟨.polynomial 63, [94, 5, 14, 85, 60], ⟨239, true, (3429/31250)⟩⟩, ⟨.polynomial 4, [14, 78, 93, 81, 49], ⟨36, true, (88183/500000)⟩⟩, ⟨.polynomial 64, [79, 7, 38, 29, 49], ⟨369, true, (178017/1000000)⟩⟩, ⟨.polynomial 65, [95, 34, 15, 80, 35], ⟨56, true, (292113/1000000)⟩⟩, ⟨.polynomial 66, [12, 77, 45, 8, 36], ⟨457, true, (26417/250000)⟩⟩, ⟨.polynomial 68, [39, 9, 17, 86, 37], ⟨14, true, (367883/1000000)⟩⟩, ⟨.polynomial 69, [40, 78, 94, 84, 63], ⟨139, true, (60811/500000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (60811/500000)⟩, ⟨14, true, (367883/1000000)⟩, ⟨457, true, (26417/250000)⟩, ⟨56, true, (292113/1000000)⟩, ⟨369, true, (178017/1000000)⟩, ⟨36, true, (88183/500000)⟩, ⟨239, true, (3429/31250)⟩, ⟨237, true, (116763/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 82, [42, 13, 44, 92, 28], ⟨38, true, (21727/200000)⟩⟩, ⟨.polynomial 83, [98, 10, 19, 84, 64], ⟨489, true, (146783/1000000)⟩⟩, ⟨.polynomial 84, [40, 26, 51, 98, 86, 25, 41], ⟨67, true, (13727/62500)⟩⟩, ⟨.polynomial 16, [48, 87, 93, 102, 101, 11, 58], ⟨26, true, (52461/250000)⟩⟩, ⟨.polynomial 19, [95, 88, 50, 12, 94, 89, 59], ⟨126, true, (29573/125000)⟩⟩, ⟨.polynomial 20, [95, 19, 86, 13, 94, 89, 60], ⟨268, true, (108653/1000000)⟩⟩, ⟨.polynomial 72, [82, 21, 42, 90, 87, 54, 60], ⟨467, true, (14773/125000)⟩⟩, ⟨.polynomial 85, [88, 50, 81, 22, 5, 91, 61], ⟨469, true, (167429/1000000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (167429/1000000)⟩, ⟨467, true, (14773/125000)⟩, ⟨268, true, (108653/1000000)⟩, ⟨126, true, (29573/125000)⟩, ⟨26, true, (52461/250000)⟩, ⟨67, true, (13727/62500)⟩, ⟨489, true, (146783/1000000)⟩, ⟨38, true, (21727/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [16, 54, 92, 99, 43, 19, 48], ⟨256, true, (3153/25000)⟩⟩, ⟨.polynomial 24, [94, 107, 28, 96, 50, 34, 77], ⟨146, true, (3623/25000)⟩⟩, ⟨.polynomial 86, [43, 89, 85, 26, 36, 90, 42], ⟨279, true, (66161/500000)⟩⟩, ⟨.polynomial 73, [48, 90, 86, 96, 15, 91, 43], ⟨379, true, (72753/500000)⟩⟩, ⟨.polynomial 27, [57, 92, 103, 108, 112, 14, 77], ⟨257, true, (597/5000)⟩⟩, ⟨.polynomial 87, [58, 93, 30, 36, 35, 95, 79], ⟨127, true, (17207/100000)⟩⟩, ⟨.polynomial 75, [34, 94, 29, 37, 113, 96, 80], ⟨137, true, (626/3125)⟩⟩, ⟨.polynomial 88, [30, 91, 17, 49, 63, 96, 42], ⟨568, true, (2049/20000)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (2049/20000)⟩, ⟨137, true, (626/3125)⟩, ⟨127, true, (17207/100000)⟩, ⟨257, true, (597/5000)⟩, ⟨379, true, (72753/500000)⟩, ⟨279, true, (66161/500000)⟩, ⟨146, true, (3623/25000)⟩, ⟨256, true, (3153/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 89, [115, 47, 35, 20, 57, 26, 55], ⟨69, true, (309169/1000000)⟩⟩, ⟨.polynomial 28, [116, 94, 36, 5, 58, 95, 56], ⟨79, true, (96113/500000)⟩⟩, ⟨.polynomial 29, [14, 116, 108], ⟨24, true, (98961/250000)⟩⟩, ⟨.polynomial 30, [24, 117, 106], ⟨34, true, (181183/500000)⟩⟩, ⟨.polynomial 32, [116, 2, 98], ⟨59, true, (189113/500000)⟩⟩, ⟨.polynomial 33, [18, 51, 97], ⟨68, false, (80999/200000)⟩⟩, ⟨.polynomial 34, [116, 5, 96], ⟨89, true, (495169/1000000)⟩⟩, ⟨.polynomial 35, [113, 14, 48], ⟨245, true, (35213/100000)⟩⟩]
def state27 : List Endpoint := [⟨245, true, (35213/100000)⟩, ⟨89, true, (495169/1000000)⟩, ⟨68, false, (80999/200000)⟩, ⟨59, true, (189113/500000)⟩, ⟨34, true, (181183/500000)⟩, ⟨24, true, (98961/250000)⟩, ⟨79, true, (96113/500000)⟩, ⟨69, true, (309169/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨245, true, (35213/100000)⟩, ⟨89, true, (495169/1000000)⟩, ⟨68, false, (80999/200000)⟩, ⟨59, true, (189113/500000)⟩, ⟨34, true, (181183/500000)⟩, ⟨24, true, (98961/250000)⟩, ⟨79, true, (96113/500000)⟩, ⟨568, true, (2049/20000)⟩, ⟨137, true, (626/3125)⟩, ⟨127, true, (17207/100000)⟩, ⟨257, true, (597/5000)⟩, ⟨379, true, (72753/500000)⟩, ⟨279, true, (66161/500000)⟩, ⟨146, true, (3623/25000)⟩, ⟨256, true, (3153/25000)⟩, ⟨469, true, (167429/1000000)⟩, ⟨467, true, (14773/125000)⟩, ⟨268, true, (108653/1000000)⟩, ⟨126, true, (29573/125000)⟩, ⟨26, true, (52461/250000)⟩, ⟨38, true, (21727/200000)⟩, ⟨139, true, (60811/500000)⟩, ⟨14, true, (367883/1000000)⟩, ⟨457, true, (26417/250000)⟩, ⟨56, true, (292113/1000000)⟩, ⟨369, true, (178017/1000000)⟩, ⟨36, true, (88183/500000)⟩, ⟨239, true, (3429/31250)⟩, ⟨237, true, (116763/1000000)⟩, ⟨235, true, (34979/250000)⟩, ⟨378, true, (335643/1000000)⟩, ⟨345, true, (31901/100000)⟩, ⟨15, true, (359257/1000000)⟩, ⟨39, true, (135933/500000)⟩, ⟨17, true, (173257/1000000)⟩, ⟨456, true, (13301/100000)⟩, ⟨269, true, (219363/1000000)⟩, ⟨247, false, (347691/500000)⟩, ⟨267, true, (40091/250000)⟩, ⟨368, true, (15517/125000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨16, false, (24337/40000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 39, 43, 45, 47, 49, 50, 53, 57, 58, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 90, [83, 18, 13], ⟨124, true, (59313/125000)⟩⟩, ⟨.polynomial 91, [84, 37, 16], ⟨249, true, (29987/62500)⟩⟩, ⟨.polynomial 77, [12, 11, 76], ⟨125, true, (38447/100000)⟩⟩, ⟨.polynomial 36, [13, 15, 75], ⟨259, true, (172361/500000)⟩⟩, ⟨.polynomial 37, [21, 40, 72], ⟨289, true, (52627/125000)⟩⟩, ⟨.polynomial 39, [47, 16, 77], ⟨359, true, (387779/1000000)⟩⟩, ⟨.polynomial 40, [45, 31, 74], ⟨389, true, (395153/1000000)⟩⟩, ⟨.polynomial 78, [30, 83, 81], ⟨145, true, (72917/250000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (72917/250000)⟩, ⟨389, true, (395153/1000000)⟩, ⟨359, true, (387779/1000000)⟩, ⟨289, true, (52627/125000)⟩, ⟨259, true, (172361/500000)⟩, ⟨125, true, (38447/100000)⟩, ⟨249, true, (29987/62500)⟩, ⟨124, true, (59313/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 79, [27, 10], ⟨28, true, (7923/62500)⟩⟩, ⟨.polynomial 43, [41], ⟨13, true, (359257/1000000)⟩⟩, ⟨.polynomial 44, [2], ⟨134, false, (177083/250000)⟩⟩, ⟨.polynomial 45, [42], ⟨135, false, (68099/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 93, 102, 38, 44, 91, 4], ⟨156, true, (65213/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 94, 103, 39, 101, 55, 36], ⟨567, true, (51019/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [72, 88, 48, 102, 40, 92, 57], ⟨367, true, (118591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 22, 101, 39, 108, 44, 99], ⟨236, true, (48989/500000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (48989/500000)⟩, ⟨367, true, (118591/1000000)⟩, ⟨567, true, (51019/500000)⟩, ⟨156, true, (65213/200000)⟩, ⟨135, false, (68099/100000)⟩, ⟨134, false, (177083/250000)⟩, ⟨13, true, (359257/1000000)⟩, ⟨28, true, (7923/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [72, 88, 22, 104, 21, 16, 14], ⟨247, true, (188139/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 33, 55, 100, 101, 97, 47], ⟨368, true, (2509/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,5, false⟩, [69, 33, 54, 101, 83, 78, 21], ⟨56, false, (576657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [68, 54, 97, 100, 23, 110], ⟨36, true, (35277/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [69, 55, 98, 101, 10, 42, 52], ⟨16, true, (180481/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [70, 56, 99, 102, 49, 4, 31], ⟨267, true, (168599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [71, 57, 100, 103, 10, 67], ⟨156, false, (65363/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [11, 97, 31, 65, 27, 83, 82], ⟨47, false, (582141/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, false, (582141/1000000)⟩, ⟨156, false, (65363/125000)⟩, ⟨267, true, (168599/1000000)⟩, ⟨16, true, (180481/500000)⟩, ⟨36, true, (35277/200000)⟩, ⟨56, false, (576657/1000000)⟩, ⟨368, true, (2509/20000)⟩, ⟨247, true, (188139/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,6, true⟩, [12, 98, 32, 66, 4, 5, 65], ⟨67, false, (245951/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [13, 99, 33, 67, 45, 82, 80], ⟨78, false, (714887/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [14, 100, 34, 68, 111, 79, 78], ⟨247, false, (172309/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 101, 35, 69, 76, 16], ⟨347, false, (135397/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 102, 36, 70, 76, 74], ⟨378, false, (33197/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 103, 37, 71, 60, 21], ⟨457, true, (107499/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [78, 37, 12, 108, 63, 33, 31], ⟨69, true, (344389/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [79, 38, 13, 109, 58, 27, 26], ⟨269, true, (233959/1000000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (233959/1000000)⟩, ⟨69, true, (344389/1000000)⟩, ⟨457, true, (107499/1000000)⟩, ⟨378, false, (33197/62500)⟩, ⟨347, false, (135397/250000)⟩, ⟨247, false, (172309/250000)⟩, ⟨78, false, (714887/1000000)⟩, ⟨67, false, (245951/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨269, true, (233959/1000000)⟩, ⟨69, true, (344389/1000000)⟩, ⟨457, true, (107499/1000000)⟩, ⟨378, false, (33197/62500)⟩, ⟨347, false, (135397/250000)⟩, ⟨247, false, (172309/250000)⟩, ⟨78, false, (714887/1000000)⟩, ⟨67, false, (245951/500000)⟩, ⟨47, false, (582141/1000000)⟩, ⟨156, false, (65363/125000)⟩, ⟨267, true, (168599/1000000)⟩, ⟨16, true, (180481/500000)⟩, ⟨36, true, (35277/200000)⟩, ⟨368, true, (2509/20000)⟩, ⟨236, true, (48989/500000)⟩, ⟨367, true, (118591/1000000)⟩, ⟨567, true, (51019/500000)⟩, ⟨156, true, (65213/200000)⟩, ⟨135, false, (68099/100000)⟩, ⟨134, false, (177083/250000)⟩, ⟨13, true, (359257/1000000)⟩, ⟨28, true, (7923/62500)⟩, ⟨389, true, (395153/1000000)⟩, ⟨359, true, (387779/1000000)⟩, ⟨125, true, (38447/100000)⟩, ⟨124, true, (59313/125000)⟩, ⟨34, true, (181183/500000)⟩, ⟨24, true, (98961/250000)⟩, ⟨568, true, (2049/20000)⟩, ⟨146, true, (3623/25000)⟩, ⟨256, true, (3153/25000)⟩, ⟨139, true, (60811/500000)⟩, ⟨14, true, (367883/1000000)⟩, ⟨235, true, (34979/250000)⟩, ⟨345, true, (31901/100000)⟩, ⟨15, true, (359257/1000000)⟩, ⟨478, true, (129413/1000000)⟩, ⟨357, true, (149273/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 36, 37, 39, 45, 46, 53, 54, 61, 63, 64, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [43, 28, 13, 72, 23, 22], ⟨369, true, (90783/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [44, 29, 14, 73, 43, 40], ⟨569, false, (541017/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [5, 66, 15, 17, 36, 4, 73], ⟨456, true, (33999/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [43, 71, 73, 5, 29, 88, 23], ⟨37, true, (193973/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 67, 70, 20, 39, 15, 85], ⟨17, true, (184831/1000000)⟩⟩, ⟨.polynomial 80, [32, 53], ⟨25, true, (62043/250000)⟩⟩, ⟨.polynomial 46, [26, 55], ⟨39, true, (292911/1000000)⟩⟩, ⟨.polynomial 48, [19, 91, 82], ⟨34, true, (72477/200000)⟩⟩]
def state32 : List Endpoint := [⟨34, true, (72477/200000)⟩, ⟨39, true, (292911/1000000)⟩, ⟨25, true, (62043/250000)⟩, ⟨17, true, (184831/1000000)⟩, ⟨37, true, (193973/500000)⟩, ⟨456, true, (33999/250000)⟩, ⟨569, false, (541017/1000000)⟩, ⟨369, true, (90783/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [90, 3, 76], ⟨15, true, (370831/1000000)⟩⟩, ⟨.polynomial 50, [89, 10, 71], ⟨89, true, (530389/1000000)⟩⟩, ⟨.polynomial 81, [87, 40, 7], ⟨245, true, (88779/250000)⟩⟩, ⟨.polynomial 0, [86, 83, 8], ⟨345, true, (80499/250000)⟩⟩, ⟨.polynomial 1, [84, 25, 40], ⟨358, true, (3209/10000)⟩⟩, ⟨.polynomial 55, [28, 26, 77], ⟨378, true, (337041/1000000)⟩⟩, ⟨.polynomial 56, [27, 13, 76], ⟨389, true, (25001/62500)⟩⟩, ⟨.polynomial 57, [17, 85, 83], ⟨145, true, (293499/1000000)⟩⟩]
def state33 : List Endpoint := [⟨145, true, (293499/1000000)⟩, ⟨389, true, (25001/62500)⟩, ⟨378, true, (337041/1000000)⟩, ⟨358, true, (3209/10000)⟩, ⟨345, true, (80499/250000)⟩, ⟨245, true, (88779/250000)⟩, ⟨89, true, (530389/1000000)⟩, ⟨15, true, (370831/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 59, [32, 82, 79], ⟨569, true, (144019/500000)⟩⟩, ⟨.polynomial 61, [104, 90, 37, 50, 74], ⟨123, true, (113549/1000000)⟩⟩, ⟨.polynomial 3, [105, 5, 103, 96, 74], ⟨235, true, (14063/100000)⟩⟩, ⟨.polynomial 62, [106, 5, 15, 97, 75], ⟨237, true, (119867/1000000)⟩⟩, ⟨.polynomial 63, [107, 5, 13, 98, 76], ⟨239, true, (57283/500000)⟩⟩, ⟨.polynomial 4, [13, 93, 106, 96, 65], ⟨36, true, (176389/1000000)⟩⟩, ⟨.polynomial 92, [107, 53, 42, 45, 40], ⟨39, true, (29917/100000)⟩⟩, ⟨.polynomial 64, [95, 8, 46, 36, 66], ⟨369, true, (2852/15625)⟩⟩]
def state34 : List Endpoint := [⟨369, true, (2852/15625)⟩, ⟨39, true, (29917/100000)⟩, ⟨36, true, (176389/1000000)⟩, ⟨239, true, (57283/500000)⟩, ⟨237, true, (119867/1000000)⟩, ⟨235, true, (14063/100000)⟩, ⟨123, true, (113549/1000000)⟩, ⟨569, true, (144019/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 93, [56, 95, 107, 8, 79], ⟨148, true, (168259/1000000)⟩⟩, ⟨.polynomial 7, [110, 9, 16, 13, 43], ⟨45, true, (50453/125000)⟩⟩, ⟨.polynomial 66, [14, 94, 63, 10, 44], ⟨457, true, (27077/250000)⟩⟩, ⟨.polynomial 68, [47, 11, 18, 103, 45], ⟨14, true, (393081/1000000)⟩⟩, ⟨.polynomial 69, [48, 95, 109, 101, 81], ⟨139, true, (6263/50000)⟩⟩, ⟨.polynomial 94, [50, 14, 19, 107, 74], ⟨38, true, (114131/1000000)⟩⟩, ⟨.polynomial 95, [18, 41, 14, 8, 103, 114, 49], ⟨56, true, (306717/1000000)⟩⟩, ⟨.polynomial 84, [48, 27, 69, 113, 103, 26, 49], ⟨67, true, (237111/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (237111/1000000)⟩, ⟨56, true, (306717/1000000)⟩, ⟨38, true, (114131/1000000)⟩, ⟨139, true, (6263/50000)⟩, ⟨14, true, (393081/1000000)⟩, ⟨457, true, (27077/250000)⟩, ⟨45, true, (50453/125000)⟩, ⟨148, true, (168259/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 96, [68, 46, 18, 109, 106, 42, 36], ⟨268, true, (110239/1000000)⟩⟩, ⟨.polynomial 16, [60, 105, 110, 118, 117, 14, 77], ⟨26, true, (210813/1000000)⟩⟩, ⟨.polynomial 19, [59, 106, 63, 15, 111, 107, 78], ⟨126, true, (241891/1000000)⟩⟩, ⟨.polynomial 72, [99, 23, 71, 107, 104, 72, 78], ⟨467, true, (4751/40000)⟩⟩, ⟨.polynomial 23, [17, 65, 108, 61, 50, 20, 55], ⟨256, true, (131669/1000000)⟩⟩, ⟨.polynomial 24, [110, 121, 28, 112, 57, 34, 94], ⟨146, true, (151289/1000000)⟩⟩, ⟨.polynomial 86, [48, 105, 101, 62, 38, 106, 47], ⟨279, true, (5599/40000)⟩⟩, ⟨.polynomial 73, [54, 106, 102, 112, 15, 107, 48], ⟨379, true, (73879/500000)⟩⟩]
def state36 : List Endpoint := [⟨379, true, (73879/500000)⟩, ⟨279, true, (5599/40000)⟩, ⟨146, true, (151289/1000000)⟩, ⟨256, true, (131669/1000000)⟩, ⟨467, true, (4751/40000)⟩, ⟨126, true, (241891/1000000)⟩, ⟨26, true, (210813/1000000)⟩, ⟨268, true, (110239/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 27, [67, 108, 65, 122, 126, 13, 94], ⟨257, true, (120871/1000000)⟩⟩, ⟨.polynomial 97, [33, 109, 117, 123, 61, 14, 95], ⟨357, true, (37617/250000)⟩⟩, ⟨.polynomial 87, [69, 110, 31, 37, 36, 112, 97], ⟨127, true, (181927/1000000)⟩⟩, ⟨.polynomial 75, [35, 111, 31, 38, 128, 113, 98], ⟨137, true, (206487/1000000)⟩⟩, ⟨.polynomial 88, [32, 108, 17, 57, 2, 113, 48], ⟨568, true, (106217/1000000)⟩⟩, ⟨.polynomial 98, [19, 107, 116, 46, 128, 28, 97], ⟨469, true, (85527/500000)⟩⟩, ⟨.polynomial 28, [131, 111, 37, 6, 66, 112, 64], ⟨79, true, (100929/500000)⟩⟩, ⟨.polynomial 29, [13, 131, 124], ⟨24, true, (396813/1000000)⟩⟩]
def state37 : List Endpoint := [⟨24, true, (396813/1000000)⟩, ⟨79, true, (100929/500000)⟩, ⟨469, true, (85527/500000)⟩, ⟨568, true, (106217/1000000)⟩, ⟨137, true, (206487/1000000)⟩, ⟨127, true, (181927/1000000)⟩, ⟨357, true, (37617/250000)⟩, ⟨257, true, (120871/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨24, true, (396813/1000000)⟩, ⟨79, true, (100929/500000)⟩, ⟨469, true, (85527/500000)⟩, ⟨568, true, (106217/1000000)⟩, ⟨137, true, (206487/1000000)⟩, ⟨127, true, (181927/1000000)⟩, ⟨357, true, (37617/250000)⟩, ⟨257, true, (120871/1000000)⟩, ⟨379, true, (73879/500000)⟩, ⟨279, true, (5599/40000)⟩, ⟨146, true, (151289/1000000)⟩, ⟨256, true, (131669/1000000)⟩, ⟨467, true, (4751/40000)⟩, ⟨126, true, (241891/1000000)⟩, ⟨26, true, (210813/1000000)⟩, ⟨268, true, (110239/1000000)⟩, ⟨67, true, (237111/1000000)⟩, ⟨56, true, (306717/1000000)⟩, ⟨38, true, (114131/1000000)⟩, ⟨139, true, (6263/50000)⟩, ⟨14, true, (393081/1000000)⟩, ⟨457, true, (27077/250000)⟩, ⟨148, true, (168259/1000000)⟩, ⟨369, true, (2852/15625)⟩, ⟨39, true, (29917/100000)⟩, ⟨36, true, (176389/1000000)⟩, ⟨239, true, (57283/500000)⟩, ⟨237, true, (119867/1000000)⟩, ⟨235, true, (14063/100000)⟩, ⟨123, true, (113549/1000000)⟩, ⟨378, true, (337041/1000000)⟩, ⟨345, true, (80499/250000)⟩, ⟨89, true, (530389/1000000)⟩, ⟨15, true, (370831/1000000)⟩, ⟨456, true, (33999/250000)⟩, ⟨269, true, (233959/1000000)⟩, ⟨247, false, (172309/250000)⟩, ⟨78, false, (714887/1000000)⟩, ⟨67, false, (245951/500000)⟩, ⟨47, false, (582141/1000000)⟩, ⟨267, true, (168599/1000000)⟩, ⟨16, true, (180481/500000)⟩, ⟨368, true, (2509/20000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 34, 36, 38, 39, 45, 48, 53, 54, 55, 56, 58, 59, 61, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 30, [25, 89, 80], ⟨34, true, (362389/1000000)⟩⟩, ⟨.polynomial 32, [88, 2, 72], ⟨59, true, (193929/500000)⟩⟩, ⟨.polynomial 33, [18, 39, 71], ⟨68, false, (48097/125000)⟩⟩, ⟨.polynomial 35, [85, 14, 37], ⟨245, true, (72133/200000)⟩⟩, ⟨.polynomial 90, [86, 17, 14], ⟨124, true, (24309/50000)⟩⟩, ⟨.polynomial 91, [87, 40, 7], ⟨249, true, (498013/1000000)⟩⟩, ⟨.polynomial 77, [13, 11, 79], ⟨125, true, (197899/500000)⟩⟩, ⟨.polynomial 36, [14, 16, 78], ⟨259, true, (176923/500000)⟩⟩]
def state38 : List Endpoint := [⟨259, true, (176923/500000)⟩, ⟨125, true, (197899/500000)⟩, ⟨249, true, (498013/1000000)⟩, ⟨124, true, (24309/50000)⟩, ⟨245, true, (72133/200000)⟩, ⟨68, false, (48097/125000)⟩, ⟨59, true, (193929/500000)⟩, ⟨34, true, (362389/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [23, 43, 75], ⟨289, true, (218599/500000)⟩⟩, ⟨.polynomial 39, [15, 17, 80], ⟨359, true, (195613/500000)⟩⟩, ⟨.polynomial 40, [52, 33, 77], ⟨389, true, (200489/500000)⟩⟩, ⟨.polynomial 78, [32, 86, 84], ⟨145, true, (73577/250000)⟩⟩, ⟨.polynomial 79, [26, 9], ⟨28, true, (411/3125)⟩⟩, ⟨.polynomial 99, [54, 51], ⟨17, true, (46849/250000)⟩⟩, ⟨.polynomial 43, [47], ⟨13, true, (370831/1000000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (176423/250000)⟩⟩]
def state39 : List Endpoint := [⟨134, false, (176423/250000)⟩, ⟨13, true, (370831/1000000)⟩, ⟨17, true, (46849/250000)⟩, ⟨28, true, (411/3125)⟩, ⟨145, true, (73577/250000)⟩, ⟨389, true, (200489/500000)⟩, ⟨359, true, (195613/500000)⟩, ⟨289, true, (218599/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [47], ⟨135, false, (169501/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [80, 97, 106, 42, 50, 95, 5], ⟨156, true, (329413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [81, 98, 107, 43, 105, 24, 39], ⟨567, true, (6421/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [77, 92, 5, 106, 44, 96, 62], ⟨367, true, (59297/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [78, 93, 6, 107, 108, 96, 42], ⟨478, true, (64907/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [78, 24, 106, 38, 113, 49, 104], ⟨236, true, (98053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [78, 93, 23, 109, 22, 18, 16], ⟨247, true, (48139/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [59, 35, 63, 105, 106, 102, 53], ⟨368, true, (15741/125000)⟩⟩]
def state40 : List Endpoint := [⟨368, true, (15741/125000)⟩, ⟨247, true, (48139/125000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨478, true, (64907/500000)⟩, ⟨367, true, (59297/500000)⟩, ⟨567, true, (6421/62500)⟩, ⟨156, true, (329413/1000000)⟩, ⟨135, false, (169501/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,7, false⟩, [75, 26, 59, 106, 88, 63, 25], ⟨67, false, (15323/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [74, 59, 102, 105, 24, 115], ⟨36, true, (17639/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [75, 60, 103, 106, 11, 46, 59], ⟨16, true, (37523/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [76, 61, 104, 107, 56, 22, 20], ⟨126, true, (1519/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [77, 62, 105, 108, 55, 5, 35], ⟨267, true, (172513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [78, 63, 106, 109, 12, 74], ⟨156, false, (521099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [13, 103, 34, 36, 29, 90, 89], ⟨47, false, (145203/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [14, 104, 35, 37, 49, 88, 86], ⟨78, false, (178301/250000)⟩⟩]
def state41 : List Endpoint := [⟨78, false, (178301/250000)⟩, ⟨47, false, (145203/250000)⟩, ⟨156, false, (521099/1000000)⟩, ⟨267, true, (172513/1000000)⟩, ⟨126, true, (1519/6250)⟩, ⟨16, true, (37523/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨67, false, (15323/31250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, false, (178301/250000)⟩, ⟨47, false, (145203/250000)⟩, ⟨156, false, (521099/1000000)⟩, ⟨267, true, (172513/1000000)⟩, ⟨126, true, (1519/6250)⟩, ⟨16, true, (37523/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨67, false, (15323/31250)⟩, ⟨368, true, (15741/125000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨478, true, (64907/500000)⟩, ⟨367, true, (59297/500000)⟩, ⟨567, true, (6421/62500)⟩, ⟨156, true, (329413/1000000)⟩, ⟨135, false, (169501/250000)⟩, ⟨134, false, (176423/250000)⟩, ⟨13, true, (370831/1000000)⟩, ⟨28, true, (411/3125)⟩, ⟨145, true, (73577/250000)⟩, ⟨389, true, (200489/500000)⟩, ⟨359, true, (195613/500000)⟩, ⟨289, true, (218599/500000)⟩, ⟨259, true, (176923/500000)⟩, ⟨125, true, (197899/500000)⟩, ⟨59, true, (193929/500000)⟩, ⟨34, true, (362389/1000000)⟩, ⟨24, true, (396813/1000000)⟩, ⟨568, true, (106217/1000000)⟩, ⟨137, true, (206487/1000000)⟩, ⟨357, true, (37617/250000)⟩, ⟨146, true, (151289/1000000)⟩, ⟨256, true, (131669/1000000)⟩, ⟨139, true, (6263/50000)⟩, ⟨14, true, (393081/1000000)⟩, ⟨39, true, (29917/100000)⟩, ⟨239, true, (57283/500000)⟩, ⟨235, true, (14063/100000)⟩, ⟨345, true, (80499/250000)⟩, ⟨89, true, (530389/1000000)⟩, ⟨15, true, (370831/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨589, false, (5486649741/7875125000)⟩, ⟨145, false, (141184267/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨19, false, (43056657/125500000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 35, 36, 38, 42, 43, 51, 52, 56, 58, 60, 63, 64, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [14, 70, 28, 29, 81, 50, 49], ⟨247, false, (137343/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 71, 29, 30, 47, 16], ⟨347, false, (107443/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 72, 30, 31, 47, 45], ⟨378, false, (264227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 73, 31, 32, 40, 21], ⟨457, true, (54741/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [49, 31, 12, 78, 38, 28, 42], ⟨69, true, (73727/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [50, 32, 13, 79, 40, 27, 26], ⟨269, true, (242427/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [51, 33, 14, 80, 26, 25], ⟨369, true, (36807/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,9, true⟩, [52, 34, 15, 81, 51, 48], ⟨569, false, (540251/1000000)⟩⟩]
def state42 : List Endpoint := [⟨569, false, (540251/1000000)⟩, ⟨369, true, (36807/200000)⟩, ⟨269, true, (242427/1000000)⟩, ⟨69, true, (73727/200000)⟩, ⟨457, true, (54741/500000)⟩, ⟨378, false, (264227/500000)⟩, ⟨347, false, (107443/200000)⟩, ⟨247, false, (137343/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [5, 74, 16, 19, 45, 4, 81], ⟨456, true, (137227/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 79, 81, 5, 34, 96, 25], ⟨37, true, (39169/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [2, 75, 78, 22, 49, 15, 93], ⟨17, true, (18941/100000)⟩⟩, ⟨.polynomial 80, [37, 61], ⟨25, true, (12439/50000)⟩⟩, ⟨.polynomial 46, [28, 63], ⟨39, true, (75587/250000)⟩⟩, ⟨.polynomial 48, [19, 99, 90], ⟨34, true, (36239/100000)⟩⟩, ⟨.polynomial 49, [98, 3, 84], ⟨15, true, (37541/100000)⟩⟩, ⟨.polynomial 50, [97, 10, 79], ⟨89, true, (110927/200000)⟩⟩]
def state43 : List Endpoint := [⟨89, true, (110927/200000)⟩, ⟨15, true, (37541/100000)⟩, ⟨34, true, (36239/100000)⟩, ⟨39, true, (75587/250000)⟩, ⟨25, true, (12439/50000)⟩, ⟨17, true, (18941/100000)⟩, ⟨37, true, (39169/100000)⟩, ⟨456, true, (137227/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 81, [95, 47, 7], ⟨245, true, (45237/125000)⟩⟩, ⟨.polynomial 100, [96, 21, 47], ⟨124, true, (487329/1000000)⟩⟩, ⟨.polynomial 0, [95, 92, 9], ⟨345, true, (323227/1000000)⟩⟩, ⟨.polynomial 1, [93, 27, 46], ⟨358, true, (65029/200000)⟩⟩, ⟨.polynomial 55, [31, 28, 86], ⟨378, true, (168761/500000)⟩⟩, ⟨.polynomial 56, [29, 14, 85], ⟨389, true, (402963/1000000)⟩⟩, ⟨.polynomial 57, [18, 94, 92], ⟨145, true, (147741/500000)⟩⟩, ⟨.polynomial 59, [35, 91, 88], ⟨569, true, (9023/31250)⟩⟩]
def state44 : List Endpoint := [⟨569, true, (9023/31250)⟩, ⟨145, true, (147741/500000)⟩, ⟨389, true, (402963/1000000)⟩, ⟨378, true, (168761/500000)⟩, ⟨358, true, (65029/200000)⟩, ⟨345, true, (323227/1000000)⟩, ⟨124, true, (487329/1000000)⟩, ⟨245, true, (45237/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [113, 99, 40, 60, 83], ⟨123, true, (57849/500000)⟩⟩, ⟨.polynomial 3, [114, 5, 112, 105, 83], ⟨235, true, (35333/250000)⟩⟩, ⟨.polynomial 62, [115, 5, 16, 106, 84], ⟨237, true, (24113/200000)⟩⟩, ⟨.polynomial 63, [116, 5, 14, 107, 85], ⟨239, true, (58307/500000)⟩⟩, ⟨.polynomial 92, [115, 60, 44, 48, 42], ⟨39, true, (155917/500000)⟩⟩, ⟨.polynomial 64, [103, 7, 49, 37, 74], ⟨369, true, (46107/250000)⟩⟩, ⟨.polynomial 93, [63, 103, 115, 7, 87], ⟨148, true, (172457/1000000)⟩⟩, ⟨.polynomial 7, [118, 8, 16, 12, 45], ⟨45, true, (409807/1000000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (409807/1000000)⟩, ⟨148, true, (172457/1000000)⟩, ⟨369, true, (46107/250000)⟩, ⟨39, true, (155917/500000)⟩, ⟨239, true, (58307/500000)⟩, ⟨237, true, (24113/200000)⟩, ⟨235, true, (35333/250000)⟩, ⟨123, true, (57849/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [13, 102, 61, 9, 46], ⟨457, true, (109911/1000000)⟩⟩, ⟨.polynomial 68, [49, 10, 18, 111, 47], ⟨14, true, (201931/500000)⟩⟩, ⟨.polynomial 69, [50, 103, 117, 109, 89], ⟨139, true, (12689/100000)⟩⟩, ⟨.polynomial 94, [52, 13, 19, 115, 82], ⟨38, true, (59657/500000)⟩⟩, ⟨.polynomial 95, [17, 41, 13, 42, 111, 122, 51], ⟨56, true, (12621/40000)⟩⟩, ⟨.polynomial 84, [50, 27, 77, 121, 111, 26, 51], ⟨67, true, (121259/500000)⟩⟩, ⟨.polynomial 96, [48, 47, 17, 117, 114, 41, 36], ⟨268, true, (27997/250000)⟩⟩, ⟨.polynomial 16, [65, 113, 118, 126, 125, 13, 85], ⟨26, true, (211143/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (211143/1000000)⟩, ⟨268, true, (27997/250000)⟩, ⟨67, true, (121259/500000)⟩, ⟨56, true, (12621/40000)⟩, ⟨38, true, (59657/500000)⟩, ⟨139, true, (12689/100000)⟩, ⟨14, true, (201931/500000)⟩, ⟨457, true, (109911/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨26, true, (211143/1000000)⟩, ⟨268, true, (27997/250000)⟩, ⟨67, true, (121259/500000)⟩, ⟨56, true, (12621/40000)⟩, ⟨38, true, (59657/500000)⟩, ⟨139, true, (12689/100000)⟩, ⟨14, true, (201931/500000)⟩, ⟨457, true, (109911/1000000)⟩, ⟨45, true, (409807/1000000)⟩, ⟨148, true, (172457/1000000)⟩, ⟨369, true, (46107/250000)⟩, ⟨39, true, (155917/500000)⟩, ⟨239, true, (58307/500000)⟩, ⟨237, true, (24113/200000)⟩, ⟨235, true, (35333/250000)⟩, ⟨123, true, (57849/500000)⟩, ⟨569, true, (9023/31250)⟩, ⟨145, true, (147741/500000)⟩, ⟨378, true, (168761/500000)⟩, ⟨345, true, (323227/1000000)⟩, ⟨124, true, (487329/1000000)⟩, ⟨245, true, (45237/125000)⟩, ⟨89, true, (110927/200000)⟩, ⟨15, true, (37541/100000)⟩, ⟨34, true, (36239/100000)⟩, ⟨25, true, (12439/50000)⟩, ⟨17, true, (18941/100000)⟩, ⟨456, true, (137227/1000000)⟩, ⟨269, true, (242427/1000000)⟩, ⟨69, true, (73727/200000)⟩, ⟨347, false, (107443/200000)⟩, ⟨247, false, (137343/200000)⟩, ⟨78, false, (178301/250000)⟩, ⟨47, false, (145203/250000)⟩, ⟨156, false, (521099/1000000)⟩, ⟨267, true, (172513/1000000)⟩, ⟨16, true, (37523/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨67, false, (15323/31250)⟩, ⟨368, true, (15741/125000)⟩, ⟨236, true, (98053/1000000)⟩, ⟨478, true, (64907/500000)⟩, ⟨367, true, (59297/500000)⟩, ⟨135, false, (169501/250000)⟩, ⟨134, false, (176423/250000)⟩, ⟨13, true, (370831/1000000)⟩, ⟨125, true, (197899/500000)⟩, ⟨24, true, (396813/1000000)⟩, ⟨357, true, (37617/250000)⟩, ⟨146, true, (151289/1000000)⟩, ⟨136, true, (38249/200000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (109815733/251000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 34, 35, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56, 63, 66, 69, 70, 80, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 19, [20, 80, 49, 14, 85, 81, 53], ⟨126, true, (246557/1000000)⟩⟩, ⟨.polynomial 72, [73, 20, 42, 81, 78, 49, 53], ⟨467, true, (59667/500000)⟩⟩, ⟨.polynomial 23, [16, 51, 82, 22, 42, 19, 46], ⟨256, true, (67789/500000)⟩⟩, ⟨.polynomial 24, [84, 95, 26, 86, 48, 30, 68], ⟨146, true, (154091/1000000)⟩⟩, ⟨.polynomial 86, [39, 79, 75, 50, 32, 80, 38], ⟨279, true, (144691/1000000)⟩⟩, ⟨.polynomial 73, [47, 80, 76, 86, 15, 81, 39], ⟨379, true, (148609/1000000)⟩⟩, ⟨.polynomial 27, [53, 82, 26, 96, 100, 13, 68], ⟨257, true, (122773/1000000)⟩⟩, ⟨.polynomial 97, [31, 83, 91, 97, 52, 14, 69], ⟨357, true, (152923/1000000)⟩⟩]
def state47 : List Endpoint := [⟨357, true, (152923/1000000)⟩, ⟨257, true, (122773/1000000)⟩, ⟨379, true, (148609/1000000)⟩, ⟨279, true, (144691/1000000)⟩, ⟨146, true, (154091/1000000)⟩, ⟨256, true, (67789/500000)⟩, ⟨467, true, (59667/500000)⟩, ⟨126, true, (246557/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 87, [55, 84, 29, 34, 33, 86, 71], ⟨127, true, (186357/1000000)⟩⟩, ⟨.polynomial 75, [33, 85, 28, 35, 102, 87, 72], ⟨137, true, (104481/500000)⟩⟩, ⟨.polynomial 88, [29, 82, 17, 49, 2, 87, 40], ⟨568, true, (3381/31250)⟩⟩, ⟨.polynomial 98, [19, 81, 90, 40, 102, 27, 71], ⟨469, true, (21813/125000)⟩⟩, ⟨.polynomial 28, [105, 85, 35, 6, 57, 86, 55], ⟨79, true, (51451/250000)⟩⟩, ⟨.polynomial 29, [13, 105, 98], ⟨24, true, (397143/1000000)⟩⟩, ⟨.polynomial 32, [104, 1, 88], ⟨59, true, (97951/250000)⟩⟩, ⟨.polynomial 33, [17, 47, 87], ⟨68, false, (188843/500000)⟩⟩]
def state48 : List Endpoint := [⟨68, false, (188843/500000)⟩, ⟨59, true, (97951/250000)⟩, ⟨24, true, (397143/1000000)⟩, ⟨79, true, (51451/250000)⟩, ⟨469, true, (21813/125000)⟩, ⟨568, true, (3381/31250)⟩, ⟨137, true, (104481/500000)⟩, ⟨127, true, (186357/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [101, 13, 43], ⟨245, true, (73161/200000)⟩⟩, ⟨.polynomial 90, [102, 16, 13], ⟨124, true, (30853/62500)⟩⟩, ⟨.polynomial 91, [103, 46, 6], ⟨249, true, (509931/1000000)⟩⟩, ⟨.polynomial 77, [12, 10, 95], ⟨125, true, (40213/100000)⟩⟩, ⟨.polynomial 36, [13, 15, 94], ⟨259, true, (22529/62500)⟩⟩, ⟨.polynomial 37, [22, 49, 91], ⟨289, true, (89483/200000)⟩⟩, ⟨.polynomial 101, [105, 72, 18], ⟨134, true, (6849/15625)⟩⟩, ⟨.polynomial 39, [15, 17, 97], ⟨359, true, (98633/250000)⟩⟩]
def state49 : List Endpoint := [⟨359, true, (98633/250000)⟩, ⟨134, true, (6849/15625)⟩, ⟨289, true, (89483/200000)⟩, ⟨259, true, (22529/62500)⟩, ⟨125, true, (40213/100000)⟩, ⟨249, true, (509931/1000000)⟩, ⟨124, true, (30853/62500)⟩, ⟨245, true, (73161/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 40, [63, 34, 94], ⟨389, true, (100839/250000)⟩⟩, ⟨.polynomial 78, [32, 103, 101], ⟨145, true, (295911/1000000)⟩⟩, ⟨.polynomial 79, [26, 10], ⟨28, true, (13319/100000)⟩⟩, ⟨.polynomial 99, [63, 65], ⟨17, true, (195377/1000000)⟩⟩, ⟨.polynomial 43, [51], ⟨13, true, (37541/100000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (704089/1000000)⟩⟩, ⟨.polynomial 44, [7], ⟨145, false, (8776/15625)⟩⟩, ⟨.polynomial 45, [50], ⟨135, false, (676773/1000000)⟩⟩]
def state50 : List Endpoint := [⟨135, false, (676773/1000000)⟩, ⟨145, false, (8776/15625)⟩, ⟨134, false, (704089/1000000)⟩, ⟨13, true, (37541/100000)⟩, ⟨17, true, (195377/1000000)⟩, ⟨28, true, (13319/100000)⟩, ⟨145, true, (295911/1000000)⟩, ⟨389, true, (100839/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨135, false, (676773/1000000)⟩, ⟨145, false, (8776/15625)⟩, ⟨134, false, (704089/1000000)⟩, ⟨13, true, (37541/100000)⟩, ⟨17, true, (195377/1000000)⟩, ⟨28, true, (13319/100000)⟩, ⟨145, true, (295911/1000000)⟩, ⟨389, true, (100839/250000)⟩, ⟨359, true, (98633/250000)⟩, ⟨134, true, (6849/15625)⟩, ⟨289, true, (89483/200000)⟩, ⟨259, true, (22529/62500)⟩, ⟨125, true, (40213/100000)⟩, ⟨249, true, (509931/1000000)⟩, ⟨124, true, (30853/62500)⟩, ⟨245, true, (73161/200000)⟩, ⟨59, true, (97951/250000)⟩, ⟨24, true, (397143/1000000)⟩, ⟨79, true, (51451/250000)⟩, ⟨469, true, (21813/125000)⟩, ⟨568, true, (3381/31250)⟩, ⟨137, true, (104481/500000)⟩, ⟨357, true, (152923/1000000)⟩, ⟨257, true, (122773/1000000)⟩, ⟨146, true, (154091/1000000)⟩, ⟨256, true, (67789/500000)⟩, ⟨467, true, (59667/500000)⟩, ⟨56, true, (12621/40000)⟩, ⟨38, true, (59657/500000)⟩, ⟨139, true, (12689/100000)⟩, ⟨14, true, (201931/500000)⟩, ⟨457, true, (109911/1000000)⟩, ⟨45, true, (409807/1000000)⟩, ⟨148, true, (172457/1000000)⟩, ⟨39, true, (155917/500000)⟩, ⟨239, true, (58307/500000)⟩, ⟨237, true, (24113/200000)⟩, ⟨235, true, (35333/250000)⟩, ⟨123, true, (57849/500000)⟩, ⟨378, true, (168761/500000)⟩, ⟨345, true, (323227/1000000)⟩, ⟨89, true, (110927/200000)⟩, ⟨15, true, (37541/100000)⟩, ⟨34, true, (36239/100000)⟩, ⟨456, true, (137227/1000000)⟩, ⟨269, true, (242427/1000000)⟩, ⟨247, false, (137343/200000)⟩, ⟨47, false, (145203/250000)⟩, ⟨267, true, (172513/1000000)⟩, ⟨36, true, (17639/100000)⟩, ⟨367, true, (59297/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 28, 29, 30, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 50, 51, 54, 55, 56, 59, 60, 63, 65, 67, 69, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [66, 83, 91, 49, 42, 81, 6], ⟨156, true, (331171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 84, 92, 50, 90, 23, 32], ⟨567, true, (20671/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 78, 6, 91, 92, 81, 35], ⟨478, true, (26081/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 23, 90, 30, 97, 40, 88], ⟨236, true, (6133/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [63, 78, 22, 93, 21, 19, 17], ⟨247, true, (390529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 31, 53, 89, 90, 87, 44], ⟨368, true, (63057/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,7, false⟩, [61, 25, 51, 90, 73, 53, 24], ⟨67, false, (24441/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 51, 87, 90, 10, 37, 49], ⟨16, true, (76207/200000)⟩⟩]
def state51 : List Endpoint := [⟨16, true, (76207/200000)⟩, ⟨67, false, (24441/50000)⟩, ⟨368, true, (63057/500000)⟩, ⟨247, true, (390529/1000000)⟩, ⟨236, true, (6133/62500)⟩, ⟨478, true, (26081/200000)⟩, ⟨567, true, (20671/200000)⟩, ⟨156, true, (331171/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [61, 52, 88, 91, 46, 22, 20], ⟨126, true, (61767/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [62, 53, 89, 92, 45, 4, 32], ⟨267, true, (87191/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [63, 54, 90, 93, 19, 91], ⟨136, true, (191407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [64, 55, 91, 94, 11, 12], ⟨156, false, (8128/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [12, 88, 33, 34, 55, 75, 74], ⟨47, false, (145067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [13, 89, 34, 35, 41, 73, 71], ⟨78, false, (355873/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [14, 90, 35, 36, 100, 71, 70], ⟨247, false, (685687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 91, 36, 37, 68, 17], ⟨347, false, (13379/25000)⟩⟩]
def state52 : List Endpoint := [⟨347, false, (13379/25000)⟩, ⟨247, false, (685687/1000000)⟩, ⟨78, false, (355873/500000)⟩, ⟨47, false, (145067/250000)⟩, ⟨156, false, (8128/15625)⟩, ⟨136, true, (191407/1000000)⟩, ⟨267, true, (87191/500000)⟩, ⟨126, true, (61767/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 92, 37, 38, 68, 67], ⟨378, false, (527357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 93, 38, 39, 57, 23], ⟨457, true, (1391/12500)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [70, 38, 12, 98, 52, 34, 59], ⟨69, true, (381287/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [71, 39, 13, 99, 54, 30, 29], ⟨269, true, (24741/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [72, 40, 14, 100, 28, 27], ⟨369, true, (92773/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [4, 93, 15, 71, 61, 3, 100], ⟨456, true, (34493/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 98, 100, 4, 65, 114, 25], ⟨37, true, (392667/1000000)⟩⟩, ⟨.polynomial 49, [112, 27, 99], ⟨15, true, (381377/1000000)⟩⟩]
def state53 : List Endpoint := [⟨15, true, (381377/1000000)⟩, ⟨37, true, (392667/1000000)⟩, ⟨456, true, (34493/250000)⟩, ⟨369, true, (92773/500000)⟩, ⟨269, true, (24741/100000)⟩, ⟨69, true, (381287/1000000)⟩, ⟨457, true, (1391/12500)⟩, ⟨378, false, (527357/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨15, true, (381377/1000000)⟩, ⟨37, true, (392667/1000000)⟩, ⟨456, true, (34493/250000)⟩, ⟨369, true, (92773/500000)⟩, ⟨269, true, (24741/100000)⟩, ⟨69, true, (381287/1000000)⟩, ⟨457, true, (1391/12500)⟩, ⟨347, false, (13379/25000)⟩, ⟨247, false, (685687/1000000)⟩, ⟨78, false, (355873/500000)⟩, ⟨47, false, (145067/250000)⟩, ⟨156, false, (8128/15625)⟩, ⟨136, true, (191407/1000000)⟩, ⟨267, true, (87191/500000)⟩, ⟨126, true, (61767/250000)⟩, ⟨16, true, (76207/200000)⟩, ⟨67, false, (24441/50000)⟩, ⟨368, true, (63057/500000)⟩, ⟨236, true, (6133/62500)⟩, ⟨478, true, (26081/200000)⟩, ⟨567, true, (20671/200000)⟩, ⟨156, true, (331171/1000000)⟩, ⟨135, false, (676773/1000000)⟩, ⟨134, false, (704089/1000000)⟩, ⟨13, true, (37541/100000)⟩, ⟨17, true, (195377/1000000)⟩, ⟨28, true, (13319/100000)⟩, ⟨359, true, (98633/250000)⟩, ⟨125, true, (40213/100000)⟩, ⟨24, true, (397143/1000000)⟩, ⟨568, true, (3381/31250)⟩, ⟨357, true, (152923/1000000)⟩, ⟨146, true, (154091/1000000)⟩, ⟨256, true, (67789/500000)⟩, ⟨139, true, (12689/100000)⟩, ⟨14, true, (201931/500000)⟩, ⟨45, true, (409807/1000000)⟩, ⟨39, true, (155917/500000)⟩, ⟨235, true, (35333/250000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨367, true, (59297/500000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 36, 41, 44, 46, 48, 49, 53, 54, 56, 58, 61, 67, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [78, 5, 61], ⟨89, true, (567287/1000000)⟩⟩, ⟨.polynomial 81, [76, 34, 3], ⟨245, true, (7331/20000)⟩⟩, ⟨.polynomial 100, [77, 16, 34], ⟨124, true, (494159/1000000)⟩⟩, ⟨.polynomial 0, [77, 74, 5], ⟨345, true, (80993/250000)⟩⟩, ⟨.polynomial 102, [78, 16, 36], ⟨134, true, (219249/500000)⟩⟩, ⟨.polynomial 1, [76, 22, 35], ⟨358, true, (163653/500000)⟩⟩, ⟨.polynomial 55, [47, 23, 69], ⟨378, true, (84427/250000)⟩⟩, ⟨.polynomial 56, [24, 10, 68], ⟨389, true, (20233/50000)⟩⟩]
def state54 : List Endpoint := [⟨389, true, (20233/50000)⟩, ⟨378, true, (84427/250000)⟩, ⟨358, true, (163653/500000)⟩, ⟨134, true, (219249/500000)⟩, ⟨345, true, (80993/250000)⟩, ⟨124, true, (494159/1000000)⟩, ⟨245, true, (7331/20000)⟩, ⟨89, true, (567287/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 57, [14, 77, 75], ⟨145, true, (929/3125)⟩⟩, ⟨.polynomial 59, [29, 74, 71], ⟨569, true, (57871/200000)⟩⟩, ⟨.polynomial 103, [39, 10, 94, 46, 63], ⟨25, true, (251761/1000000)⟩⟩, ⟨.polynomial 61, [96, 83, 35, 49, 67], ⟨123, true, (58367/500000)⟩⟩, ⟨.polynomial 3, [97, 6, 95, 88, 67], ⟨235, true, (14169/100000)⟩⟩, ⟨.polynomial 62, [98, 6, 14, 89, 68], ⟨237, true, (60379/500000)⟩⟩, ⟨.polynomial 63, [99, 6, 51, 90, 69], ⟨239, true, (118463/1000000)⟩⟩, ⟨.polynomial 92, [98, 49, 39, 42, 37], ⟨39, true, (159079/500000)⟩⟩]
def state55 : List Endpoint := [⟨39, true, (159079/500000)⟩, ⟨239, true, (118463/1000000)⟩, ⟨237, true, (60379/500000)⟩, ⟨235, true, (14169/100000)⟩, ⟨123, true, (58367/500000)⟩, ⟨25, true, (251761/1000000)⟩, ⟨569, true, (57871/200000)⟩, ⟨145, true, (929/3125)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 5, [11, 87, 90, 88, 60], ⟨136, true, (191439/1000000)⟩⟩, ⟨.polynomial 64, [88, 9, 44, 34, 60], ⟨369, true, (46451/250000)⟩⟩, ⟨.polynomial 93, [53, 88, 99, 9, 72], ⟨148, true, (87319/500000)⟩⟩, ⟨.polynomial 7, [102, 10, 19, 15, 41], ⟨45, true, (415229/1000000)⟩⟩, ⟨.polynomial 66, [16, 87, 51, 11, 42], ⟨457, true, (27923/250000)⟩⟩, ⟨.polynomial 68, [45, 12, 21, 16, 43], ⟨14, true, (206003/500000)⟩⟩, ⟨.polynomial 69, [46, 88, 101, 94, 74], ⟨139, true, (7971/62500)⟩⟩, ⟨.polynomial 94, [49, 15, 22, 99, 68], ⟨38, true, (60841/500000)⟩⟩]
def state56 : List Endpoint := [⟨38, true, (60841/500000)⟩, ⟨139, true, (7971/62500)⟩, ⟨14, true, (206003/500000)⟩, ⟨457, true, (27923/250000)⟩, ⟨45, true, (415229/1000000)⟩, ⟨148, true, (87319/500000)⟩, ⟨369, true, (46451/250000)⟩, ⟨136, true, (191439/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 95, [20, 39, 15, 64, 96, 106, 47], ⟨56, true, (159881/500000)⟩⟩, ⟨.polynomial 84, [46, 26, 8, 105, 96, 50, 47], ⟨67, true, (122651/500000)⟩⟩, ⟨.polynomial 96, [45, 44, 19, 101, 99, 39, 33], ⟨268, true, (56451/500000)⟩⟩, ⟨.polynomial 16, [56, 98, 102, 110, 109, 14, 71], ⟨26, true, (211279/1000000)⟩⟩, ⟨.polynomial 19, [25, 99, 60, 15, 103, 100, 72], ⟨126, true, (124433/500000)⟩⟩, ⟨.polynomial 72, [92, 25, 48, 100, 97, 60, 72], ⟨467, true, (120083/1000000)⟩⟩, ⟨.polynomial 23, [17, 62, 101, 27, 48, 21, 53], ⟨256, true, (137711/1000000)⟩⟩, ⟨.polynomial 24, [103, 113, 31, 105, 55, 33, 87], ⟨146, true, (1947/12500)⟩⟩]
def state57 : List Endpoint := [⟨146, true, (1947/12500)⟩, ⟨256, true, (137711/1000000)⟩, ⟨467, true, (120083/1000000)⟩, ⟨126, true, (124433/500000)⟩, ⟨26, true, (211279/1000000)⟩, ⟨268, true, (56451/500000)⟩, ⟨67, true, (122651/500000)⟩, ⟨56, true, (159881/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 86, [45, 98, 94, 60, 36, 99, 43], ⟨279, true, (1473/10000)⟩⟩, ⟨.polynomial 73, [74, 99, 95, 105, 15, 100, 44], ⟨379, true, (74557/500000)⟩⟩, ⟨.polynomial 27, [63, 101, 31, 114, 118, 13, 87], ⟨257, true, (123877/1000000)⟩⟩, ⟨.polynomial 97, [74, 102, 30, 115, 59, 14, 88], ⟨357, true, (154601/1000000)⟩⟩, ⟨.polynomial 87, [65, 103, 34, 61, 25, 105, 90], ⟨127, true, (191251/1000000)⟩⟩, ⟨.polynomial 75, [76, 104, 33, 62, 120, 106, 91], ⟨137, true, (3312/15625)⟩⟩, ⟨.polynomial 88, [34, 101, 17, 55, 2, 106, 45], ⟨568, true, (109487/1000000)⟩⟩, ⟨.polynomial 98, [19, 100, 109, 44, 120, 29, 90], ⟨469, true, (176619/1000000)⟩⟩]
def state58 : List Endpoint := [⟨469, true, (176619/1000000)⟩, ⟨568, true, (109487/1000000)⟩, ⟨137, true, (3312/15625)⟩, ⟨127, true, (191251/1000000)⟩, ⟨357, true, (154601/1000000)⟩, ⟨257, true, (123877/1000000)⟩, ⟨379, true, (74557/500000)⟩, ⟨279, true, (1473/10000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨469, true, (176619/1000000)⟩, ⟨568, true, (109487/1000000)⟩, ⟨137, true, (3312/15625)⟩, ⟨127, true, (191251/1000000)⟩, ⟨357, true, (154601/1000000)⟩, ⟨257, true, (123877/1000000)⟩, ⟨379, true, (74557/500000)⟩, ⟨279, true, (1473/10000)⟩, ⟨146, true, (1947/12500)⟩, ⟨256, true, (137711/1000000)⟩, ⟨467, true, (120083/1000000)⟩, ⟨126, true, (124433/500000)⟩, ⟨26, true, (211279/1000000)⟩, ⟨268, true, (56451/500000)⟩, ⟨67, true, (122651/500000)⟩, ⟨56, true, (159881/500000)⟩, ⟨38, true, (60841/500000)⟩, ⟨139, true, (7971/62500)⟩, ⟨14, true, (206003/500000)⟩, ⟨457, true, (27923/250000)⟩, ⟨45, true, (415229/1000000)⟩, ⟨148, true, (87319/500000)⟩, ⟨369, true, (46451/250000)⟩, ⟨136, true, (191439/1000000)⟩, ⟨39, true, (159079/500000)⟩, ⟨239, true, (118463/1000000)⟩, ⟨237, true, (60379/500000)⟩, ⟨235, true, (14169/100000)⟩, ⟨123, true, (58367/500000)⟩, ⟨378, true, (84427/250000)⟩, ⟨345, true, (80993/250000)⟩, ⟨89, true, (567287/1000000)⟩, ⟨15, true, (381377/1000000)⟩, ⟨456, true, (34493/250000)⟩, ⟨269, true, (24741/100000)⟩, ⟨247, false, (685687/1000000)⟩, ⟨78, false, (355873/500000)⟩, ⟨47, false, (145067/250000)⟩, ⟨267, true, (87191/500000)⟩, ⟨16, true, (76207/200000)⟩, ⟨67, false, (24441/50000)⟩, ⟨368, true, (63057/500000)⟩, ⟨135, false, (676773/1000000)⟩, ⟨13, true, (37541/100000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 36, 39, 40, 42, 44, 48, 49, 50, 53, 55, 56, 57, 62, 64, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 28, [87, 68, 32, 6, 43, 69, 42], ⟨79, true, (104201/500000)⟩⟩, ⟨.polynomial 29, [13, 87, 80], ⟨24, true, (397279/1000000)⟩⟩, ⟨.polynomial 32, [86, 1, 71], ⟨59, true, (197201/500000)⟩⟩, ⟨.polynomial 33, [17, 39, 70], ⟨68, false, (93361/250000)⟩⟩, ⟨.polynomial 35, [83, 13, 37], ⟨245, true, (368683/1000000)⟩⟩, ⟨.polynomial 90, [84, 16, 13], ⟨124, true, (248813/500000)⟩⟩, ⟨.polynomial 91, [85, 40, 6], ⟨249, true, (517029/1000000)⟩⟩, ⟨.polynomial 77, [12, 10, 78], ⟨125, true, (6377/15625)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (6377/15625)⟩, ⟨249, true, (517029/1000000)⟩, ⟨124, true, (248813/500000)⟩, ⟨245, true, (368683/1000000)⟩, ⟨68, false, (93361/250000)⟩, ⟨59, true, (197201/500000)⟩, ⟨24, true, (397279/1000000)⟩, ⟨79, true, (104201/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 36, [13, 15, 77], ⟨259, true, (364177/1000000)⟩⟩, ⟨.polynomial 37, [22, 43, 74], ⟨289, true, (7083/15625)⟩⟩, ⟨.polynomial 101, [88, 33, 18], ⟨134, true, (440199/1000000)⟩⟩, ⟨.polynomial 39, [15, 17, 80], ⟨359, true, (79343/200000)⟩⟩, ⟨.polynomial 40, [53, 34, 77], ⟨389, true, (202459/500000)⟩⟩, ⟨.polynomial 78, [32, 86, 84], ⟨145, true, (74423/250000)⟩⟩, ⟨.polynomial 79, [26, 10], ⟨28, true, (16769/125000)⟩⟩, ⟨.polynomial 99, [54, 55], ⟨17, true, (39793/200000)⟩⟩]
def state60 : List Endpoint := [⟨17, true, (39793/200000)⟩, ⟨28, true, (16769/125000)⟩, ⟨145, true, (74423/250000)⟩, ⟨389, true, (202459/500000)⟩, ⟨359, true, (79343/200000)⟩, ⟨134, true, (440199/1000000)⟩, ⟨289, true, (7083/15625)⟩, ⟨259, true, (364177/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 43, [48], ⟨13, true, (381377/1000000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (175577/250000)⟩⟩, ⟨.polynomial 44, [7], ⟨145, false, (559801/1000000)⟩⟩, ⟨.polynomial 45, [49], ⟨135, false, (169007/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [81, 98, 106, 65, 52, 96, 6], ⟨156, true, (166611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [82, 99, 107, 66, 105, 25, 40], ⟨567, true, (25981/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [78, 93, 6, 106, 67, 97, 45], ⟨367, true, (118621/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [79, 94, 7, 107, 108, 97, 44], ⟨478, true, (130713/1000000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (130713/1000000)⟩, ⟨367, true, (118621/1000000)⟩, ⟨567, true, (25981/250000)⟩, ⟨156, true, (166611/500000)⟩, ⟨135, false, (169007/250000)⟩, ⟨145, false, (559801/1000000)⟩, ⟨134, false, (175577/250000)⟩, ⟨13, true, (381377/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 25, 106, 39, 113, 51, 104], ⟨236, true, (49083/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [79, 94, 24, 109, 23, 20, 18], ⟨247, true, (24601/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [61, 36, 64, 105, 106, 103, 55], ⟨368, true, (126189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,7, false⟩, [77, 27, 61, 106, 89, 64, 26], ⟨67, false, (97613/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [76, 61, 103, 106, 11, 46, 60], ⟨16, true, (387433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [77, 62, 104, 107, 57, 23, 21], ⟨126, true, (249667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [78, 63, 105, 108, 56, 4, 35], ⟨267, true, (5479/31250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [79, 64, 106, 109, 20, 107], ⟨136, true, (5993/31250)⟩⟩]
def state62 : List Endpoint := [⟨136, true, (5993/31250)⟩, ⟨267, true, (5479/31250)⟩, ⟨126, true, (249667/1000000)⟩, ⟨16, true, (387433/1000000)⟩, ⟨67, false, (97613/200000)⟩, ⟨368, true, (126189/1000000)⟩, ⟨247, true, (24601/62500)⟩, ⟨236, true, (49083/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨136, true, (5993/31250)⟩, ⟨267, true, (5479/31250)⟩, ⟨126, true, (249667/1000000)⟩, ⟨16, true, (387433/1000000)⟩, ⟨67, false, (97613/200000)⟩, ⟨368, true, (126189/1000000)⟩, ⟨236, true, (49083/500000)⟩, ⟨478, true, (130713/1000000)⟩, ⟨367, true, (118621/1000000)⟩, ⟨567, true, (25981/250000)⟩, ⟨156, true, (166611/500000)⟩, ⟨135, false, (169007/250000)⟩, ⟨145, false, (559801/1000000)⟩, ⟨134, false, (175577/250000)⟩, ⟨13, true, (381377/1000000)⟩, ⟨17, true, (39793/200000)⟩, ⟨28, true, (16769/125000)⟩, ⟨145, true, (74423/250000)⟩, ⟨389, true, (202459/500000)⟩, ⟨359, true, (79343/200000)⟩, ⟨289, true, (7083/15625)⟩, ⟨259, true, (364177/1000000)⟩, ⟨125, true, (6377/15625)⟩, ⟨59, true, (197201/500000)⟩, ⟨24, true, (397279/1000000)⟩, ⟨79, true, (104201/500000)⟩, ⟨568, true, (109487/1000000)⟩, ⟨137, true, (3312/15625)⟩, ⟨357, true, (154601/1000000)⟩, ⟨146, true, (1947/12500)⟩, ⟨256, true, (137711/1000000)⟩, ⟨38, true, (60841/500000)⟩, ⟨139, true, (7971/62500)⟩, ⟨14, true, (206003/500000)⟩, ⟨45, true, (415229/1000000)⟩, ⟨39, true, (159079/500000)⟩, ⟨239, true, (118463/1000000)⟩, ⟨235, true, (14169/100000)⟩, ⟨345, true, (80993/250000)⟩, ⟨89, true, (567287/1000000)⟩, ⟨456, true, (34493/250000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 29, 30, 31, 33, 34, 36, 40, 41, 48, 49, 50, 52, 56, 57, 59, 62, 63, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [45, 40, 72, 75, 11, 12], ⟨156, false, (519373/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [12, 69, 28, 29, 42, 56, 55], ⟨47, false, (289899/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [13, 70, 29, 30, 33, 54, 52], ⟨78, false, (710933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [14, 71, 30, 31, 81, 52, 51], ⟨247, false, (85581/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 72, 31, 32, 49, 17], ⟨347, false, (133239/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 73, 32, 33, 49, 48], ⟨378, false, (526201/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 74, 33, 34, 44, 23], ⟨457, true, (112647/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [51, 33, 12, 79, 42, 30, 46], ⟨69, true, (3103/8000)⟩⟩]
def state63 : List Endpoint := [⟨69, true, (3103/8000)⟩, ⟨457, true, (112647/1000000)⟩, ⟨378, false, (526201/1000000)⟩, ⟨347, false, (133239/250000)⟩, ⟨247, false, (85581/125000)⟩, ⟨78, false, (710933/1000000)⟩, ⟨47, false, (289899/500000)⟩, ⟨156, false, (519373/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [52, 34, 13, 80, 44, 29, 28], ⟨269, true, (125299/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [53, 35, 14, 81, 28, 27], ⟨369, true, (23313/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [4, 74, 15, 18, 48, 3, 81], ⟨456, true, (138533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 79, 81, 4, 52, 95, 25], ⟨37, true, (394001/1000000)⟩⟩, ⟨.polynomial 49, [93, 27, 80], ⟨15, true, (76993/200000)⟩⟩, ⟨.polynomial 50, [92, 5, 75], ⟨89, true, (4591/8000)⟩⟩, ⟨.polynomial 81, [90, 44, 3], ⟨245, true, (92311/250000)⟩⟩, ⟨.polynomial 100, [91, 17, 44], ⟨124, true, (498427/1000000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (498427/1000000)⟩, ⟨245, true, (92311/250000)⟩, ⟨89, true, (4591/8000)⟩, ⟨15, true, (76993/200000)⟩, ⟨37, true, (394001/1000000)⟩, ⟨456, true, (138533/1000000)⟩, ⟨369, true, (23313/125000)⟩, ⟨269, true, (125299/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 0, [91, 88, 5], ⟨345, true, (324533/1000000)⟩⟩, ⟨.polynomial 102, [92, 17, 46], ⟨134, true, (55067/125000)⟩⟩, ⟨.polynomial 1, [90, 23, 44], ⟨358, true, (82169/250000)⟩⟩, ⟨.polynomial 55, [27, 24, 83], ⟨378, true, (33781/100000)⟩⟩, ⟨.polynomial 56, [25, 10, 82], ⟨389, true, (405693/1000000)⟩⟩, ⟨.polynomial 57, [14, 91, 89], ⟨145, true, (298647/1000000)⟩⟩, ⟨.polynomial 59, [31, 88, 85], ⟨569, true, (72481/250000)⟩⟩, ⟨.polynomial 103, [47, 10, 108, 57, 77], ⟨25, true, (31799/125000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (31799/125000)⟩, ⟨569, true, (72481/250000)⟩, ⟨145, true, (298647/1000000)⟩, ⟨389, true, (405693/1000000)⟩, ⟨378, true, (33781/100000)⟩, ⟨358, true, (82169/250000)⟩, ⟨134, true, (55067/125000)⟩, ⟨345, true, (324533/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [110, 97, 38, 61, 81], ⟨123, true, (29463/250000)⟩⟩, ⟨.polynomial 3, [111, 6, 109, 102, 81], ⟨235, true, (35479/250000)⟩⟩, ⟨.polynomial 62, [112, 6, 14, 103, 82], ⟨237, true, (24199/200000)⟩⟩, ⟨.polynomial 63, [113, 6, 62, 104, 83], ⟨239, true, (119679/1000000)⟩⟩, ⟨.polynomial 92, [112, 60, 42, 47, 39], ⟨39, true, (323729/1000000)⟩⟩, ⟨.polynomial 5, [11, 101, 104, 102, 74], ⟨136, true, (95921/500000)⟩⟩, ⟨.polynomial 64, [102, 9, 49, 35, 74], ⟨369, true, (186657/1000000)⟩⟩, ⟨.polynomial 93, [64, 102, 113, 9, 86], ⟨148, true, (5509/31250)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (5509/31250)⟩, ⟨369, true, (186657/1000000)⟩, ⟨136, true, (95921/500000)⟩, ⟨39, true, (323729/1000000)⟩, ⟨239, true, (119679/1000000)⟩, ⟨237, true, (24199/200000)⟩, ⟨235, true, (35479/250000)⟩, ⟨123, true, (29463/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 7, [116, 10, 19, 15, 43], ⟨45, true, (418797/1000000)⟩⟩, ⟨.polynomial 66, [16, 101, 61, 11, 44], ⟨457, true, (112943/1000000)⟩⟩, ⟨.polynomial 68, [48, 12, 21, 16, 45], ⟨14, true, (419343/1000000)⟩⟩, ⟨.polynomial 69, [49, 102, 115, 108, 88], ⟨139, true, (16047/125000)⟩⟩, ⟨.polynomial 104, [24, 97, 61, 16, 33], ⟨379, true, (75283/500000)⟩⟩, ⟨.polynomial 94, [53, 16, 23, 114, 83], ⟨38, true, (15373/125000)⟩⟩, ⟨.polynomial 95, [21, 41, 16, 80, 111, 121, 51], ⟨56, true, (324177/1000000)⟩⟩, ⟨.polynomial 84, [49, 27, 9, 120, 111, 54, 50], ⟨67, true, (24797/100000)⟩⟩]
def state67 : List Endpoint := [⟨67, true, (24797/100000)⟩, ⟨56, true, (324177/1000000)⟩, ⟨38, true, (15373/125000)⟩, ⟨379, true, (75283/500000)⟩, ⟨139, true, (16047/125000)⟩, ⟨14, true, (419343/1000000)⟩, ⟨457, true, (112943/1000000)⟩, ⟨45, true, (418797/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨67, true, (24797/100000)⟩, ⟨56, true, (324177/1000000)⟩, ⟨38, true, (15373/125000)⟩, ⟨379, true, (75283/500000)⟩, ⟨139, true, (16047/125000)⟩, ⟨14, true, (419343/1000000)⟩, ⟨457, true, (112943/1000000)⟩, ⟨45, true, (418797/1000000)⟩, ⟨148, true, (5509/31250)⟩, ⟨369, true, (186657/1000000)⟩, ⟨136, true, (95921/500000)⟩, ⟨39, true, (323729/1000000)⟩, ⟨239, true, (119679/1000000)⟩, ⟨237, true, (24199/200000)⟩, ⟨235, true, (35479/250000)⟩, ⟨123, true, (29463/250000)⟩, ⟨25, true, (31799/125000)⟩, ⟨569, true, (72481/250000)⟩, ⟨145, true, (298647/1000000)⟩, ⟨378, true, (33781/100000)⟩, ⟨134, true, (55067/125000)⟩, ⟨345, true, (324533/1000000)⟩, ⟨124, true, (498427/1000000)⟩, ⟨245, true, (92311/250000)⟩, ⟨89, true, (4591/8000)⟩, ⟨15, true, (76993/200000)⟩, ⟨456, true, (138533/1000000)⟩, ⟨269, true, (125299/500000)⟩, ⟨69, true, (3103/8000)⟩, ⟨347, false, (133239/250000)⟩, ⟨247, false, (85581/125000)⟩, ⟨78, false, (710933/1000000)⟩, ⟨47, false, (289899/500000)⟩, ⟨156, false, (519373/1000000)⟩, ⟨267, true, (5479/31250)⟩, ⟨16, true, (387433/1000000)⟩, ⟨67, false, (97613/200000)⟩, ⟨368, true, (126189/1000000)⟩, ⟨236, true, (49083/500000)⟩, ⟨478, true, (130713/1000000)⟩, ⟨135, false, (169007/250000)⟩, ⟨134, false, (175577/250000)⟩, ⟨13, true, (381377/1000000)⟩, ⟨17, true, (39793/200000)⟩, ⟨125, true, (6377/15625)⟩, ⟨24, true, (397279/1000000)⟩, ⟨357, true, (154601/1000000)⟩, ⟨146, true, (1947/12500)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 29, 31, 32, 35, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 51, 53, 54, 55, 62, 64, 68, 69, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 96, [39, 38, 19, 81, 79, 34, 29], ⟨268, true, (56809/500000)⟩⟩, ⟨.polynomial 16, [46, 78, 82, 89, 88, 15, 53], ⟨26, true, (211351/1000000)⟩⟩, ⟨.polynomial 19, [24, 79, 49, 16, 83, 80, 54], ⟨126, true, (15643/62500)⟩⟩, ⟨.polynomial 72, [72, 24, 42, 80, 77, 49, 54], ⟨467, true, (120587/1000000)⟩⟩, ⟨.polynomial 23, [18, 51, 81, 26, 42, 22, 45], ⟨256, true, (6961/50000)⟩⟩, ⟨.polynomial 24, [83, 92, 30, 85, 47, 31, 67], ⟨146, true, (6293/40000)⟩⟩, ⟨.polynomial 86, [40, 78, 74, 50, 33, 79, 39], ⟨279, true, (149347/1000000)⟩⟩, ⟨.polynomial 27, [52, 80, 29, 92, 96, 13, 66], ⟨257, true, (3893/31250)⟩⟩]
def state68 : List Endpoint := [⟨257, true, (3893/31250)⟩, ⟨279, true, (149347/1000000)⟩, ⟨146, true, (6293/40000)⟩, ⟨256, true, (6961/50000)⟩, ⟨467, true, (120587/1000000)⟩, ⟨126, true, (15643/62500)⟩, ⟨26, true, (211351/1000000)⟩, ⟨268, true, (56809/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 97, [56, 81, 28, 93, 50, 14, 67], ⟨357, true, (156371/1000000)⟩⟩, ⟨.polynomial 87, [54, 82, 32, 52, 25, 84, 69], ⟨127, true, (194307/1000000)⟩⟩, ⟨.polynomial 75, [58, 83, 31, 53, 98, 85, 70], ⟨137, true, (42763/200000)⟩⟩, ⟨.polynomial 88, [32, 80, 17, 48, 2, 85, 40], ⟨568, true, (55329/500000)⟩⟩, ⟨.polynomial 98, [19, 79, 88, 40, 98, 29, 69], ⟨469, true, (88939/500000)⟩⟩, ⟨.polynomial 28, [101, 83, 38, 16, 55, 84, 53], ⟨79, true, (211071/1000000)⟩⟩, ⟨.polynomial 29, [12, 101, 95], ⟨24, true, (397351/1000000)⟩⟩, ⟨.polynomial 32, [100, 1, 86], ⟨59, true, (397071/1000000)⟩⟩]
def state69 : List Endpoint := [⟨59, true, (397071/1000000)⟩, ⟨24, true, (397351/1000000)⟩, ⟨79, true, (211071/1000000)⟩, ⟨469, true, (88939/500000)⟩, ⟨568, true, (55329/500000)⟩, ⟨137, true, (42763/200000)⟩, ⟨127, true, (194307/1000000)⟩, ⟨357, true, (156371/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 33, [16, 47, 85], ⟨68, false, (369963/1000000)⟩⟩, ⟨.polynomial 35, [98, 12, 43], ⟨245, true, (370753/1000000)⟩⟩, ⟨.polynomial 90, [99, 15, 12], ⟨124, true, (500613/1000000)⟩⟩, ⟨.polynomial 91, [100, 46, 6], ⟨249, true, (130369/250000)⟩⟩, ⟨.polynomial 77, [12, 10, 93], ⟨125, true, (411883/1000000)⟩⟩, ⟨.polynomial 36, [13, 14, 92], ⟨259, true, (366923/1000000)⟩⟩, ⟨.polynomial 37, [21, 49, 89], ⟨289, true, (7144/15625)⟩⟩, ⟨.polynomial 101, [103, 33, 17], ⟨134, true, (442167/1000000)⟩⟩]
def state70 : List Endpoint := [⟨134, true, (442167/1000000)⟩, ⟨289, true, (7144/15625)⟩, ⟨259, true, (366923/1000000)⟩, ⟨125, true, (411883/1000000)⟩, ⟨249, true, (130369/250000)⟩, ⟨124, true, (500613/1000000)⟩, ⟨245, true, (370753/1000000)⟩, ⟨68, false, (369963/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 39, [15, 27, 95], ⟨359, true, (399937/1000000)⟩⟩, ⟨.polynomial 40, [62, 34, 92], ⟨389, true, (202923/500000)⟩⟩, ⟨.polynomial 78, [32, 101, 99], ⟨145, true, (298943/1000000)⟩⟩, ⟨.polynomial 79, [25, 10], ⟨28, true, (33729/250000)⟩⟩, ⟨.polynomial 99, [63, 64], ⟨17, true, (202591/1000000)⟩⟩, ⟨.polynomial 43, [54], ⟨13, true, (76993/200000)⟩⟩, ⟨.polynomial 44, [3], ⟨134, false, (701057/1000000)⟩⟩, ⟨.polynomial 44, [7], ⟨145, false, (557833/1000000)⟩⟩]
def state71 : List Endpoint := [⟨145, false, (557833/1000000)⟩, ⟨134, false, (701057/1000000)⟩, ⟨13, true, (76993/200000)⟩, ⟨17, true, (202591/1000000)⟩, ⟨28, true, (33729/250000)⟩, ⟨145, true, (298943/1000000)⟩, ⟨389, true, (202923/500000)⟩, ⟨359, true, (399937/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨145, false, (557833/1000000)⟩, ⟨134, false, (701057/1000000)⟩, ⟨13, true, (76993/200000)⟩, ⟨17, true, (202591/1000000)⟩, ⟨28, true, (33729/250000)⟩, ⟨145, true, (298943/1000000)⟩, ⟨389, true, (202923/500000)⟩, ⟨359, true, (399937/1000000)⟩, ⟨134, true, (442167/1000000)⟩, ⟨289, true, (7144/15625)⟩, ⟨259, true, (366923/1000000)⟩, ⟨125, true, (411883/1000000)⟩, ⟨249, true, (130369/250000)⟩, ⟨124, true, (500613/1000000)⟩, ⟨245, true, (370753/1000000)⟩, ⟨59, true, (397071/1000000)⟩, ⟨24, true, (397351/1000000)⟩, ⟨79, true, (211071/1000000)⟩, ⟨469, true, (88939/500000)⟩, ⟨568, true, (55329/500000)⟩, ⟨137, true, (42763/200000)⟩, ⟨357, true, (156371/1000000)⟩, ⟨257, true, (3893/31250)⟩, ⟨146, true, (6293/40000)⟩, ⟨256, true, (6961/50000)⟩, ⟨467, true, (120587/1000000)⟩, ⟨56, true, (324177/1000000)⟩, ⟨38, true, (15373/125000)⟩, ⟨139, true, (16047/125000)⟩, ⟨14, true, (419343/1000000)⟩, ⟨457, true, (112943/1000000)⟩, ⟨45, true, (418797/1000000)⟩, ⟨148, true, (5509/31250)⟩, ⟨136, true, (95921/500000)⟩, ⟨39, true, (323729/1000000)⟩, ⟨239, true, (119679/1000000)⟩, ⟨237, true, (24199/200000)⟩, ⟨235, true, (35479/250000)⟩, ⟨123, true, (29463/250000)⟩, ⟨378, true, (33781/100000)⟩, ⟨345, true, (324533/1000000)⟩, ⟨89, true, (4591/8000)⟩, ⟨15, true, (76993/200000)⟩, ⟨456, true, (138533/1000000)⟩, ⟨269, true, (125299/500000)⟩, ⟨247, false, (85581/125000)⟩, ⟨47, false, (289899/500000)⟩, ⟨267, true, (5479/31250)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 33, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 51, 53, 56, 57, 58, 59, 62, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 45, [40], ⟨135, false, (675467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [64, 81, 88, 50, 43, 79, 6], ⟨156, true, (66919/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 82, 89, 51, 87, 23, 32], ⟨567, true, (10439/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [61, 76, 6, 88, 52, 80, 36], ⟨367, true, (59339/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [62, 77, 7, 89, 90, 80, 36], ⟨478, true, (26189/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 24, 88, 31, 95, 42, 87], ⟨236, true, (9819/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [62, 77, 23, 91, 22, 20, 18], ⟨247, true, (395739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 32, 54, 88, 89, 86, 46], ⟨368, true, (63127/500000)⟩⟩]
def state72 : List Endpoint := [⟨368, true, (63127/500000)⟩, ⟨247, true, (395739/1000000)⟩, ⟨236, true, (9819/100000)⟩, ⟨478, true, (26189/200000)⟩, ⟨367, true, (59339/500000)⟩, ⟨567, true, (10439/100000)⟩, ⟨156, true, (66919/200000)⟩, ⟨135, false, (675467/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,7, false⟩, [62, 26, 52, 89, 72, 54, 25], ⟨67, false, (121849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [61, 52, 86, 89, 11, 38, 51], ⟨16, true, (195881/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [62, 53, 87, 90, 48, 23, 21], ⟨126, true, (62919/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [63, 54, 88, 91, 47, 4, 33], ⟨267, true, (176029/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [64, 55, 89, 92, 20, 90], ⟨136, true, (38433/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [65, 56, 90, 93, 12, 13], ⟨156, false, (103729/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [13, 87, 34, 35, 62, 74, 73], ⟨47, false, (289741/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [14, 88, 35, 36, 42, 72, 70], ⟨78, false, (177573/250000)⟩⟩]
def state73 : List Endpoint := [⟨78, false, (177573/250000)⟩, ⟨47, false, (289741/500000)⟩, ⟨156, false, (103729/200000)⟩, ⟨136, true, (38433/200000)⟩, ⟨267, true, (176029/1000000)⟩, ⟨126, true, (62919/250000)⟩, ⟨16, true, (195881/500000)⟩, ⟨67, false, (121849/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 89, 36, 37, 68, 17], ⟨347, false, (531499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 90, 37, 38, 68, 67], ⟨378, false, (65683/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 91, 38, 39, 58, 23], ⟨457, true, (113887/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [70, 38, 11, 96, 53, 34, 60], ⟨69, true, (392879/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [71, 39, 12, 97, 55, 30, 29], ⟨269, true, (252791/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [72, 40, 13, 98, 28, 27], ⟨369, true, (187607/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [4, 91, 14, 18, 62, 3, 98], ⟨456, true, (34749/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [23, 96, 98, 4, 71, 111, 25], ⟨37, true, (394887/1000000)⟩⟩]
def state74 : List Endpoint := [⟨37, true, (394887/1000000)⟩, ⟨456, true, (34749/250000)⟩, ⟨369, true, (187607/1000000)⟩, ⟨269, true, (252791/1000000)⟩, ⟨69, true, (392879/1000000)⟩, ⟨457, true, (113887/1000000)⟩, ⟨378, false, (65683/125000)⟩, ⟨347, false, (531499/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨37, true, (394887/1000000)⟩, ⟨456, true, (34749/250000)⟩, ⟨369, true, (187607/1000000)⟩, ⟨269, true, (252791/1000000)⟩, ⟨69, true, (392879/1000000)⟩, ⟨457, true, (113887/1000000)⟩, ⟨347, false, (531499/1000000)⟩, ⟨78, false, (177573/250000)⟩, ⟨47, false, (289741/500000)⟩, ⟨156, false, (103729/200000)⟩, ⟨136, true, (38433/200000)⟩, ⟨267, true, (176029/1000000)⟩, ⟨126, true, (62919/250000)⟩, ⟨16, true, (195881/500000)⟩, ⟨67, false, (121849/250000)⟩, ⟨368, true, (63127/500000)⟩, ⟨236, true, (9819/100000)⟩, ⟨478, true, (26189/200000)⟩, ⟨367, true, (59339/500000)⟩, ⟨567, true, (10439/100000)⟩, ⟨156, true, (66919/200000)⟩, ⟨135, false, (675467/1000000)⟩, ⟨134, false, (701057/1000000)⟩, ⟨13, true, (76993/200000)⟩, ⟨17, true, (202591/1000000)⟩, ⟨28, true, (33729/250000)⟩, ⟨359, true, (399937/1000000)⟩, ⟨125, true, (411883/1000000)⟩, ⟨24, true, (397351/1000000)⟩, ⟨79, true, (211071/1000000)⟩, ⟨568, true, (55329/500000)⟩, ⟨357, true, (156371/1000000)⟩, ⟨146, true, (6293/40000)⟩, ⟨256, true, (6961/50000)⟩, ⟨139, true, (16047/125000)⟩, ⟨14, true, (419343/1000000)⟩, ⟨45, true, (418797/1000000)⟩, ⟨39, true, (323729/1000000)⟩, ⟨235, true, (35479/250000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 35, 40, 41, 43, 45, 47, 48, 52, 53, 55, 58, 61, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 49, [76, 24, 64], ⟨15, true, (388591/1000000)⟩⟩, ⟨.polynomial 50, [75, 5, 59], ⟨89, true, (578879/1000000)⟩⟩, ⟨.polynomial 81, [74, 35, 3], ⟨245, true, (23201/62500)⟩⟩, ⟨.polynomial 100, [75, 15, 35], ⟨124, true, (502001/1000000)⟩⟩, ⟨.polynomial 0, [75, 72, 5], ⟨345, true, (81249/250000)⟩⟩, ⟨.polynomial 102, [76, 15, 37], ⟨134, true, (44249/100000)⟩⟩, ⟨.polynomial 1, [74, 21, 36], ⟨358, true, (41239/125000)⟩⟩, ⟨.polynomial 55, [25, 22, 67], ⟨378, true, (84483/250000)⟩⟩]
def state75 : List Endpoint := [⟨378, true, (84483/250000)⟩, ⟨358, true, (41239/125000)⟩, ⟨134, true, (44249/100000)⟩, ⟨345, true, (81249/250000)⟩, ⟨124, true, (502001/1000000)⟩, ⟨245, true, (23201/62500)⟩, ⟨89, true, (578879/1000000)⟩, ⟨15, true, (388591/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 56, [23, 10, 66], ⟨389, true, (406861/1000000)⟩⟩, ⟨.polynomial 57, [14, 75, 73], ⟨145, true, (299887/1000000)⟩⟩, ⟨.polynomial 59, [29, 72, 69], ⟨569, true, (29039/100000)⟩⟩, ⟨.polynomial 103, [39, 10, 91, 47, 61], ⟨25, true, (256783/1000000)⟩⟩, ⟨.polynomial 61, [93, 81, 35, 50, 65], ⟨123, true, (118531/1000000)⟩⟩, ⟨.polynomial 3, [94, 6, 92, 86, 65], ⟨235, true, (3553/25000)⟩⟩, ⟨.polynomial 62, [95, 6, 14, 87, 66], ⟨237, true, (60581/500000)⟩⟩, ⟨.polynomial 63, [96, 6, 52, 88, 67], ⟨239, true, (120793/1000000)⟩⟩]
def state76 : List Endpoint := [⟨239, true, (120793/1000000)⟩, ⟨237, true, (60581/500000)⟩, ⟨235, true, (3553/25000)⟩, ⟨123, true, (118531/1000000)⟩, ⟨25, true, (256783/1000000)⟩, ⟨569, true, (29039/100000)⟩, ⟨145, true, (299887/1000000)⟩, ⟨389, true, (406861/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 92, [95, 50, 39, 42, 37], ⟨39, true, (1643/5000)⟩⟩, ⟨.polynomial 5, [11, 85, 88, 86, 60], ⟨136, true, (192229/1000000)⟩⟩, ⟨.polynomial 64, [86, 9, 44, 33, 60], ⟨369, true, (5869/31250)⟩⟩, ⟨.polynomial 93, [54, 86, 96, 9, 70], ⟨148, true, (88889/500000)⟩⟩, ⟨.polynomial 7, [99, 10, 19, 15, 41], ⟨45, true, (3377/8000)⟩⟩, ⟨.polynomial 66, [16, 85, 52, 11, 42], ⟨457, true, (11417/100000)⟩⟩, ⟨.polynomial 68, [45, 12, 21, 16, 43], ⟨14, true, (425473/1000000)⟩⟩, ⟨.polynomial 69, [46, 86, 98, 92, 72], ⟨139, true, (64441/500000)⟩⟩]
def state77 : List Endpoint := [⟨139, true, (64441/500000)⟩, ⟨14, true, (425473/1000000)⟩, ⟨457, true, (11417/100000)⟩, ⟨45, true, (3377/8000)⟩, ⟨148, true, (88889/500000)⟩, ⟨369, true, (5869/31250)⟩, ⟨136, true, (192229/1000000)⟩, ⟨39, true, (1643/5000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 104, [24, 81, 53, 16, 31], ⟨379, true, (152123/1000000)⟩⟩, ⟨.polynomial 94, [50, 16, 23, 98, 69], ⟨38, true, (7753/62500)⟩⟩, ⟨.polynomial 95, [21, 39, 16, 66, 95, 104, 48], ⟨56, true, (32733/100000)⟩⟩, ⟨.polynomial 84, [47, 27, 9, 103, 95, 51, 48], ⟨67, true, (15623/62500)⟩⟩, ⟨.polynomial 96, [45, 44, 20, 100, 98, 39, 34], ⟨268, true, (57061/500000)⟩⟩, ⟨.polynomial 16, [57, 97, 101, 108, 107, 15, 72], ⟨26, true, (42281/200000)⟩⟩, ⟨.polynomial 23, [16, 62, 98, 26, 46, 20, 52], ⟨256, true, (140489/1000000)⟩⟩, ⟨.polynomial 24, [100, 109, 30, 102, 54, 32, 84], ⟨146, true, (1981/12500)⟩⟩]
def state78 : List Endpoint := [⟨146, true, (1981/12500)⟩, ⟨256, true, (140489/1000000)⟩, ⟨26, true, (42281/200000)⟩, ⟨268, true, (57061/500000)⟩, ⟨67, true, (15623/62500)⟩, ⟨56, true, (32733/100000)⟩, ⟨38, true, (7753/62500)⟩, ⟨379, true, (152123/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 86, [43, 95, 91, 59, 35, 96, 41], ⟨279, true, (150749/1000000)⟩⟩, ⟨.polynomial 27, [61, 97, 29, 109, 113, 11, 83], ⟨257, true, (62589/500000)⟩⟩, ⟨.polynomial 97, [73, 98, 28, 110, 57, 12, 84], ⟨357, true, (78889/500000)⟩⟩, ⟨.polynomial 87, [63, 99, 32, 59, 23, 101, 86], ⟨127, true, (98579/500000)⟩⟩, ⟨.polynomial 75, [75, 100, 31, 60, 115, 102, 87], ⟨137, true, (26957/125000)⟩⟩, ⟨.polynomial 88, [32, 97, 15, 52, 2, 102, 43], ⟨568, true, (55797/500000)⟩⟩, ⟨.polynomial 98, [17, 96, 105, 42, 115, 27, 86], ⟨469, true, (17891/100000)⟩⟩, ⟨.polynomial 28, [118, 100, 38, 14, 62, 101, 60], ⟨79, true, (53361/250000)⟩⟩]
def state79 : List Endpoint := [⟨79, true, (53361/250000)⟩, ⟨469, true, (17891/100000)⟩, ⟨568, true, (55797/500000)⟩, ⟨137, true, (26957/125000)⟩, ⟨127, true, (98579/500000)⟩, ⟨357, true, (78889/500000)⟩, ⟨257, true, (62589/500000)⟩, ⟨279, true, (150749/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨79, true, (53361/250000)⟩, ⟨469, true, (17891/100000)⟩, ⟨568, true, (55797/500000)⟩, ⟨137, true, (26957/125000)⟩, ⟨127, true, (98579/500000)⟩, ⟨357, true, (78889/500000)⟩, ⟨257, true, (62589/500000)⟩, ⟨279, true, (150749/1000000)⟩, ⟨146, true, (1981/12500)⟩, ⟨256, true, (140489/1000000)⟩, ⟨26, true, (42281/200000)⟩, ⟨268, true, (57061/500000)⟩, ⟨67, true, (15623/62500)⟩, ⟨56, true, (32733/100000)⟩, ⟨38, true, (7753/62500)⟩, ⟨379, true, (152123/1000000)⟩, ⟨139, true, (64441/500000)⟩, ⟨14, true, (425473/1000000)⟩, ⟨457, true, (11417/100000)⟩, ⟨148, true, (88889/500000)⟩, ⟨369, true, (5869/31250)⟩, ⟨136, true, (192229/1000000)⟩, ⟨39, true, (1643/5000)⟩, ⟨239, true, (120793/1000000)⟩, ⟨237, true, (60581/500000)⟩, ⟨235, true, (3553/25000)⟩, ⟨123, true, (118531/1000000)⟩, ⟨345, true, (81249/250000)⟩, ⟨89, true, (578879/1000000)⟩, ⟨15, true, (388591/1000000)⟩, ⟨456, true, (34749/250000)⟩, ⟨269, true, (252791/1000000)⟩, ⟨78, false, (177573/250000)⟩, ⟨47, false, (289741/500000)⟩, ⟨126, true, (62919/250000)⟩, ⟨16, true, (195881/500000)⟩, ⟨67, false, (121849/250000)⟩, ⟨368, true, (63127/500000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 35, 38, 39, 41, 43, 47, 48, 52, 53, 54, 55, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 29, [10, 77, 71], ⟨24, true, (79481/200000)⟩⟩, ⟨.polynomial 32, [76, 1, 62], ⟨59, true, (99861/250000)⟩⟩, ⟨.polynomial 33, [14, 34, 61], ⟨68, false, (91831/250000)⟩⟩, ⟨.polynomial 35, [74, 12, 33], ⟨245, true, (74497/200000)⟩⟩, ⟨.polynomial 90, [75, 38, 12], ⟨124, true, (125789/250000)⟩⟩, ⟨.polynomial 91, [76, 36, 6], ⟨249, true, (524701/1000000)⟩⟩, ⟨.polynomial 77, [12, 10, 69], ⟨125, true, (51917/125000)⟩⟩, ⟨.polynomial 36, [13, 14, 68], ⟨259, true, (368927/1000000)⟩⟩]
def state80 : List Endpoint := [⟨259, true, (368927/1000000)⟩, ⟨125, true, (51917/125000)⟩, ⟨249, true, (524701/1000000)⟩, ⟨124, true, (125789/250000)⟩, ⟨245, true, (74497/200000)⟩, ⟨68, false, (91831/250000)⟩, ⟨59, true, (99861/250000)⟩, ⟨24, true, (79481/200000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 37, [19, 39, 65], ⟨289, true, (459913/1000000)⟩⟩, ⟨.polynomial 101, [79, 30, 17], ⟨134, true, (443709/1000000)⟩⟩, ⟨.polynomial 39, [15, 25, 71], ⟨359, true, (402901/1000000)⟩⟩, ⟨.polynomial 40, [48, 31, 68], ⟨389, true, (203531/500000)⟩⟩, ⟨.polynomial 78, [30, 77, 75], ⟨145, true, (30017/100000)⟩⟩, ⟨.polynomial 79, [23, 10], ⟨28, true, (16937/125000)⟩⟩, ⟨.polynomial 99, [49, 50], ⟨17, true, (205111/1000000)⟩⟩, ⟨.polynomial 43, [44], ⟨13, true, (388591/1000000)⟩⟩]
def state81 : List Endpoint := [⟨13, true, (388591/1000000)⟩, ⟨17, true, (205111/1000000)⟩, ⟨28, true, (16937/125000)⟩, ⟨145, true, (30017/100000)⟩, ⟨389, true, (203531/500000)⟩, ⟨359, true, (402901/1000000)⟩, ⟨134, true, (443709/1000000)⟩, ⟨289, true, (459913/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 44, [3], ⟨134, false, (69983/100000)⟩⟩, ⟨.polynomial 44, [7], ⟨145, false, (556291/1000000)⟩⟩, ⟨.polynomial 45, [45], ⟨135, false, (168751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [74, 90, 96, 29, 3, 45, 2], ⟨136, false, (442829/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 90, 97, 59, 95, 25, 38], ⟨567, true, (10481/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [69, 84, 6, 96, 60, 88, 42], ⟨367, true, (118733/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [70, 85, 7, 97, 98, 88, 41], ⟨478, true, (26231/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 25, 96, 36, 103, 48, 95], ⟨236, true, (98211/1000000)⟩⟩]
def state82 : List Endpoint := [⟨236, true, (98211/1000000)⟩, ⟨478, true, (26231/200000)⟩, ⟨367, true, (118733/1000000)⟩, ⟨567, true, (10481/100000)⟩, ⟨136, false, (442829/1000000)⟩, ⟨135, false, (168751/250000)⟩, ⟨145, false, (556291/1000000)⟩, ⟨134, false, (69983/100000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [70, 85, 24, 99, 23, 20, 18], ⟨247, true, (79489/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,7, false⟩, [69, 26, 56, 96, 79, 58, 25], ⟨67, false, (486877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 27, 57, 97, 98, 95, 14], ⟨368, true, (126323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [69, 57, 94, 97, 11, 44, 56], ⟨16, true, (395883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [70, 58, 95, 98, 54, 23, 21], ⟨126, true, (31659/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,7, true⟩, [71, 59, 96, 99, 53, 4, 35], ⟨267, true, (88293/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [72, 60, 97, 100, 20, 98], ⟨136, true, (19247/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [73, 61, 98, 101, 12, 13], ⟨156, false, (25903/50000)⟩⟩]
def state83 : List Endpoint := [⟨156, false, (25903/50000)⟩, ⟨136, true, (19247/100000)⟩, ⟨267, true, (88293/500000)⟩, ⟨126, true, (31659/125000)⟩, ⟨16, true, (395883/1000000)⟩, ⟨368, true, (126323/1000000)⟩, ⟨67, false, (486877/1000000)⟩, ⟨247, true, (79489/200000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨156, false, (25903/50000)⟩, ⟨136, true, (19247/100000)⟩, ⟨267, true, (88293/500000)⟩, ⟨126, true, (31659/125000)⟩, ⟨16, true, (395883/1000000)⟩, ⟨368, true, (126323/1000000)⟩, ⟨67, false, (486877/1000000)⟩, ⟨236, true, (98211/1000000)⟩, ⟨478, true, (26231/200000)⟩, ⟨367, true, (118733/1000000)⟩, ⟨567, true, (10481/100000)⟩, ⟨136, false, (442829/1000000)⟩, ⟨135, false, (168751/250000)⟩, ⟨145, false, (556291/1000000)⟩, ⟨134, false, (69983/100000)⟩, ⟨13, true, (388591/1000000)⟩, ⟨17, true, (205111/1000000)⟩, ⟨28, true, (16937/125000)⟩, ⟨145, true, (30017/100000)⟩, ⟨389, true, (203531/500000)⟩, ⟨359, true, (402901/1000000)⟩, ⟨289, true, (459913/1000000)⟩, ⟨259, true, (368927/1000000)⟩, ⟨125, true, (51917/125000)⟩, ⟨59, true, (99861/250000)⟩, ⟨24, true, (79481/200000)⟩, ⟨79, true, (53361/250000)⟩, ⟨568, true, (55797/500000)⟩, ⟨137, true, (26957/125000)⟩, ⟨357, true, (78889/500000)⟩, ⟨146, true, (1981/12500)⟩, ⟨38, true, (7753/62500)⟩, ⟨139, true, (64441/500000)⟩, ⟨39, true, (1643/5000)⟩, ⟨239, true, (120793/1000000)⟩, ⟨235, true, (3553/25000)⟩, ⟨345, true, (81249/250000)⟩, ⟨89, true, (578879/1000000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (141184267/251000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 30, 31, 32, 34, 35, 37, 40, 46, 48, 54, 55, 57, 59, 60, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [12, 62, 28, 29, 38, 49, 48], ⟨47, false, (579191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [13, 63, 29, 30, 32, 47, 46], ⟨78, false, (354887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 64, 30, 31, 44, 16], ⟨347, false, (530087/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [15, 65, 31, 32, 44, 43], ⟨378, false, (32797/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 66, 32, 33, 40, 22], ⟨457, true, (114939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [46, 32, 10, 71, 38, 29, 42], ⟨69, true, (99279/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [47, 33, 11, 72, 40, 28, 27], ⟨269, true, (254493/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [48, 34, 12, 73, 27, 26], ⟨369, true, (94351/500000)⟩⟩]
def state84 : List Endpoint := [⟨369, true, (94351/500000)⟩, ⟨269, true, (254493/1000000)⟩, ⟨69, true, (99279/250000)⟩, ⟨457, true, (114939/1000000)⟩, ⟨378, false, (32797/62500)⟩, ⟨347, false, (530087/1000000)⟩, ⟨78, false, (354887/500000)⟩, ⟨47, false, (579191/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [4, 66, 13, 17, 44, 3, 73], ⟨456, true, (139397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [22, 71, 73, 4, 47, 86, 24], ⟨37, true, (395769/1000000)⟩⟩, ⟨.polynomial 49, [84, 26, 72], ⟨15, true, (391111/1000000)⟩⟩, ⟨.polynomial 50, [83, 5, 67], ⟨89, true, (145779/250000)⟩⟩, ⟨.polynomial 100, [82, 15, 42], ⟨124, true, (31547/62500)⟩⟩, ⟨.polynomial 0, [82, 79, 4], ⟨345, true, (325397/1000000)⟩⟩, ⟨.polynomial 102, [83, 15, 44], ⟨134, true, (8879/20000)⟩⟩, ⟨.polynomial 55, [24, 20, 73], ⟨378, true, (42257/125000)⟩⟩]
def state85 : List Endpoint := [⟨378, true, (42257/125000)⟩, ⟨134, true, (8879/20000)⟩, ⟨345, true, (325397/1000000)⟩, ⟨124, true, (31547/62500)⟩, ⟨89, true, (145779/250000)⟩, ⟨15, true, (391111/1000000)⟩, ⟨37, true, (395769/1000000)⟩, ⟨456, true, (139397/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 56, [21, 8, 72], ⟨389, true, (16321/40000)⟩⟩, ⟨.polynomial 57, [12, 81, 79], ⟨145, true, (300939/1000000)⟩⟩, ⟨.polynomial 59, [28, 78, 75], ⟨569, true, (29081/100000)⟩⟩, ⟨.polynomial 61, [98, 86, 34, 54, 70], ⟨123, true, (14901/125000)⟩⟩, ⟨.polynomial 63, [99, 3, 53, 91, 70], ⟨239, true, (121791/1000000)⟩⟩, ⟨.polynomial 92, [98, 53, 36, 41, 33], ⟨39, true, (333077/1000000)⟩⟩, ⟨.polynomial 105, [2, 88, 29, 89, 33], ⟨235, true, (71253/500000)⟩⟩, ⟨.polynomial 5, [8, 89, 92, 90, 65], ⟨136, true, (192517/1000000)⟩⟩]
def state86 : List Endpoint := [⟨136, true, (192517/1000000)⟩, ⟨235, true, (71253/500000)⟩, ⟨39, true, (333077/1000000)⟩, ⟨239, true, (121791/1000000)⟩, ⟨123, true, (14901/125000)⟩, ⟨569, true, (29081/100000)⟩, ⟨145, true, (300939/1000000)⟩, ⟨389, true, (16321/40000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 64, [90, 7, 44, 29, 65], ⟨369, true, (188893/1000000)⟩⟩, ⟨.polynomial 7, [102, 7, 14, 11, 37], ⟨45, true, (212343/500000)⟩⟩, ⟨.polynomial 66, [12, 88, 55, 8, 38], ⟨457, true, (57587/500000)⟩⟩, ⟨.polynomial 68, [42, 9, 16, 12, 39], ⟨14, true, (5381/12500)⟩⟩, ⟨.polynomial 104, [18, 83, 54, 12, 26], ⟨379, true, (153517/1000000)⟩⟩, ⟨.polynomial 94, [46, 12, 17, 100, 72], ⟨38, true, (124947/1000000)⟩⟩, ⟨.polynomial 95, [16, 34, 12, 69, 97, 106, 44], ⟨56, true, (33031/100000)⟩⟩, ⟨.polynomial 96, [39, 38, 15, 101, 99, 33, 28], ⟨268, true, (114589/1000000)⟩⟩]
def state87 : List Endpoint := [⟨268, true, (114589/1000000)⟩, ⟨56, true, (33031/100000)⟩, ⟨38, true, (124947/1000000)⟩, ⟨379, true, (153517/1000000)⟩, ⟨14, true, (5381/12500)⟩, ⟨457, true, (57587/500000)⟩, ⟨45, true, (212343/500000)⟩, ⟨369, true, (188893/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨268, true, (114589/1000000)⟩, ⟨56, true, (33031/100000)⟩, ⟨38, true, (124947/1000000)⟩, ⟨379, true, (153517/1000000)⟩, ⟨14, true, (5381/12500)⟩, ⟨457, true, (57587/500000)⟩, ⟨45, true, (212343/500000)⟩, ⟨369, true, (188893/1000000)⟩, ⟨136, true, (192517/1000000)⟩, ⟨235, true, (71253/500000)⟩, ⟨39, true, (333077/1000000)⟩, ⟨239, true, (121791/1000000)⟩, ⟨123, true, (14901/125000)⟩, ⟨569, true, (29081/100000)⟩, ⟨134, true, (8879/20000)⟩, ⟨345, true, (325397/1000000)⟩, ⟨124, true, (31547/62500)⟩, ⟨89, true, (145779/250000)⟩, ⟨15, true, (391111/1000000)⟩, ⟨456, true, (139397/1000000)⟩, ⟨269, true, (254493/1000000)⟩, ⟨69, true, (99279/250000)⟩, ⟨347, false, (530087/1000000)⟩, ⟨47, false, (579191/1000000)⟩, ⟨156, false, (25903/50000)⟩, ⟨267, true, (88293/500000)⟩, ⟨16, true, (395883/1000000)⟩, ⟨368, true, (126323/1000000)⟩, ⟨67, false, (486877/1000000)⟩, ⟨135, false, (168751/250000)⟩, ⟨13, true, (388591/1000000)⟩, ⟨17, true, (205111/1000000)⟩, ⟨125, true, (51917/125000)⟩, ⟨24, true, (79481/200000)⟩, ⟨34, true, (36239/100000)⟩, ⟨36, true, (17639/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52053623017/63001000000)⟩, ⟨27, false, (33757897521397/62750000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 23, 25, 26, 29, 31, 32, 34, 36, 37, 38, 44, 47, 48, 55, 57, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 16, [33, 60, 64, 71, 70, 9, 38], ⟨26, true, (52873/250000)⟩⟩, ⟨.polynomial 24, [62, 71, 19, 64, 31, 20, 46], ⟨146, true, (319/2000)⟩⟩, ⟨.polynomial 86, [27, 57, 53, 34, 22, 58, 26], ⟨279, true, (18993/125000)⟩⟩, ⟨.polynomial 27, [36, 59, 19, 71, 75, 8, 46], ⟨257, true, (7853/62500)⟩⟩, ⟨.polynomial 97, [38, 60, 18, 72, 34, 9, 47], ⟨357, true, (79513/500000)⟩⟩, ⟨.polynomial 75, [39, 61, 20, 36, 76, 63, 49], ⟨137, true, (108481/500000)⟩⟩, ⟨.polynomial 88, [21, 58, 11, 33, 1, 63, 28], ⟨568, true, (22487/200000)⟩⟩, ⟨.polynomial 98, [13, 57, 66, 28, 76, 20, 48], ⟨469, true, (35953/200000)⟩⟩]
def state88 : List Endpoint := [⟨469, true, (35953/200000)⟩, ⟨568, true, (22487/200000)⟩, ⟨137, true, (108481/500000)⟩, ⟨357, true, (79513/500000)⟩, ⟨257, true, (7853/62500)⟩, ⟨279, true, (18993/125000)⟩, ⟨146, true, (319/2000)⟩, ⟨26, true, (52873/250000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 28, [79, 61, 26, 11, 38, 62, 37], ⟨79, true, (107733/500000)⟩⟩, ⟨.polynomial 29, [8, 79, 73], ⟨24, true, (99373/250000)⟩⟩, ⟨.polynomial 32, [78, 1, 64], ⟨59, true, (200733/500000)⟩⟩, ⟨.polynomial 36, [7, 8, 65], ⟨259, true, (11581/31250)⟩⟩, ⟨.polynomial 37, [12, 32, 62], ⟨289, true, (231041/500000)⟩⟩, ⟨.polynomial 101, [76, 21, 11], ⟨134, true, (445017/1000000)⟩⟩, ⟨.polynomial 39, [9, 17, 68], ⟨359, true, (405543/1000000)⟩⟩, ⟨.polynomial 40, [42, 22, 65], ⟨389, true, (51027/125000)⟩⟩]
def state89 : List Endpoint := [⟨389, true, (51027/125000)⟩, ⟨359, true, (405543/1000000)⟩, ⟨134, true, (445017/1000000)⟩, ⟨289, true, (231041/500000)⟩, ⟨259, true, (11581/31250)⟩, ⟨59, true, (200733/500000)⟩, ⟨24, true, (99373/250000)⟩, ⟨79, true, (107733/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 78, [21, 74, 72], ⟨145, true, (150587/500000)⟩⟩, ⟨.polynomial 99, [43, 45], ⟨17, true, (20747/100000)⟩⟩, ⟨.polynomial 43, [36], ⟨13, true, (391111/1000000)⟩⟩, ⟨.polynomial 44, [2], ⟨134, false, (349413/500000)⟩⟩, ⟨.polynomial 44, [6], ⟨145, false, (554983/1000000)⟩⟩, ⟨.polynomial 45, [36], ⟨135, false, (674603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,1, false⟩, [70, 86, 92, 21, 3, 34, 2], ⟨136, false, (88333/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [69, 86, 93, 58, 41, 84, 6], ⟨156, true, (42127/125000)⟩⟩]
def state90 : List Endpoint := [⟨156, true, (42127/125000)⟩, ⟨136, false, (88333/200000)⟩, ⟨135, false, (674603/1000000)⟩, ⟨145, false, (554983/1000000)⟩, ⟨134, false, (349413/500000)⟩, ⟨13, true, (391111/1000000)⟩, ⟨17, true, (20747/100000)⟩, ⟨145, true, (150587/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 87, 94, 59, 92, 19, 29], ⟨567, true, (21033/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [67, 81, 7, 93, 60, 85, 33], ⟨367, true, (118773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 19, 92, 27, 99, 35, 91], ⟨236, true, (24563/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,7, false⟩, [66, 19, 47, 91, 74, 50, 18], ⟨67, false, (486421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 20, 48, 92, 93, 90, 12], ⟨368, true, (25289/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [67, 48, 89, 92, 10, 33, 47], ⟨16, true, (79779/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [68, 49, 90, 93, 16, 91], ⟨136, true, (24091/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [9, 87, 25, 26, 33, 72, 71], ⟨78, false, (709323/1000000)⟩⟩]
def state91 : List Endpoint := [⟨78, false, (709323/1000000)⟩, ⟨136, true, (24091/125000)⟩, ⟨16, true, (79779/200000)⟩, ⟨368, true, (25289/200000)⟩, ⟨67, false, (486421/1000000)⟩, ⟨236, true, (24563/250000)⟩, ⟨367, true, (118773/1000000)⟩, ⟨567, true, (21033/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨78, false, (709323/1000000)⟩, ⟨136, true, (24091/125000)⟩, ⟨16, true, (79779/200000)⟩, ⟨368, true, (25289/200000)⟩, ⟨67, false, (486421/1000000)⟩, ⟨236, true, (24563/250000)⟩, ⟨367, true, (118773/1000000)⟩, ⟨567, true, (21033/200000)⟩, ⟨156, true, (42127/125000)⟩, ⟨136, false, (88333/200000)⟩, ⟨135, false, (674603/1000000)⟩, ⟨145, false, (554983/1000000)⟩, ⟨134, false, (349413/500000)⟩, ⟨13, true, (391111/1000000)⟩, ⟨17, true, (20747/100000)⟩, ⟨145, true, (150587/500000)⟩, ⟨389, true, (51027/125000)⟩, ⟨359, true, (405543/1000000)⟩, ⟨289, true, (231041/500000)⟩, ⟨259, true, (11581/31250)⟩, ⟨59, true, (200733/500000)⟩, ⟨24, true, (99373/250000)⟩, ⟨79, true, (107733/500000)⟩, ⟨568, true, (22487/200000)⟩, ⟨137, true, (108481/500000)⟩, ⟨357, true, (79513/500000)⟩, ⟨146, true, (319/2000)⟩, ⟨45, true, (212343/500000)⟩, ⟨235, true, (71253/500000)⟩, ⟨39, true, (333077/1000000)⟩, ⟨239, true, (121791/1000000)⟩, ⟨345, true, (325397/1000000)⟩, ⟨89, true, (145779/250000)⟩, ⟨34, true, (36239/100000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (470329/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (529671/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 30, 38, 41, 42, 43, 47, 49, 66, 68, 69, 70, 71, 73, 75, 76, 77, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [10, 49, 24, 25, 36, 12], ⟨347, false, (528999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [11, 50, 25, 26, 36, 35], ⟨378, false, (524229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [12, 51, 26, 27, 33, 17], ⟨457, true, (23171/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [38, 26, 6, 56, 32, 23, 35], ⟨69, true, (50113/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [39, 27, 7, 57, 34, 23, 22], ⟨269, true, (127983/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 3,9, true⟩, [40, 28, 8, 58, 22, 21], ⟨369, true, (37949/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [4, 51, 9, 12, 37, 3, 58], ⟨456, true, (6987/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [18, 56, 58, 4, 40, 71, 20], ⟨37, true, (396417/1000000)⟩⟩]
def state92 : List Endpoint := [⟨37, true, (396417/1000000)⟩, ⟨456, true, (6987/50000)⟩, ⟨369, true, (37949/200000)⟩, ⟨269, true, (127983/500000)⟩, ⟨69, true, (50113/125000)⟩, ⟨457, true, (23171/200000)⟩, ⟨378, false, (524229/1000000)⟩, ⟨347, false, (528999/1000000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 49, [69, 22, 57], ⟨15, true, (39347/100000)⟩⟩, ⟨.polynomial 50, [68, 5, 52], ⟨89, true, (73363/125000)⟩⟩, ⟨.polynomial 0, [66, 63, 3], ⟨345, true, (16287/50000)⟩⟩, ⟨.polynomial 102, [67, 12, 37], ⟨134, true, (111307/250000)⟩⟩, ⟨.polynomial 55, [18, 15, 57], ⟨378, true, (169109/500000)⟩⟩, ⟨.polynomial 56, [16, 7, 56], ⟨389, true, (40919/100000)⟩⟩, ⟨.polynomial 57, [11, 65, 63], ⟨145, true, (60371/200000)⟩⟩, ⟨.polynomial 59, [22, 62, 59], ⟨569, true, (58233/200000)⟩⟩]
def state93 : List Endpoint := [⟨569, true, (58233/200000)⟩, ⟨145, true, (60371/200000)⟩, ⟨389, true, (40919/100000)⟩, ⟨378, true, (169109/500000)⟩, ⟨134, true, (111307/250000)⟩, ⟨345, true, (16287/50000)⟩, ⟨89, true, (73363/125000)⟩, ⟨15, true, (39347/100000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 103, [37, 7, 81, 43, 55], ⟨25, true, (260159/1000000)⟩⟩, ⟨.polynomial 61, [83, 71, 30, 45, 58], ⟨123, true, (119789/1000000)⟩⟩, ⟨.polynomial 105, [0, 71, 23, 72, 27], ⟨235, true, (143053/1000000)⟩⟩, ⟨.polynomial 5, [7, 72, 75, 73, 55], ⟨136, true, (19277/100000)⟩⟩, ⟨.polynomial 64, [73, 6, 37, 23, 55], ⟨369, true, (94969/500000)⟩⟩, ⟨.polynomial 7, [85, 6, 12, 10, 31], ⟨45, true, (85399/200000)⟩⟩, ⟨.polynomial 66, [11, 71, 47, 7, 32], ⟨457, true, (116063/1000000)⟩⟩, ⟨.polynomial 68, [36, 8, 14, 11, 33], ⟨14, true, (434689/1000000)⟩⟩]
def state94 : List Endpoint := [⟨14, true, (434689/1000000)⟩, ⟨457, true, (116063/1000000)⟩, ⟨45, true, (85399/200000)⟩, ⟨369, true, (94969/500000)⟩, ⟨136, true, (19277/100000)⟩, ⟨235, true, (143053/1000000)⟩, ⟨123, true, (119789/1000000)⟩, ⟨25, true, (260159/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 104, [16, 66, 46, 11, 24], ⟨379, true, (19339/125000)⟩⟩, ⟨.polynomial 84, [33, 17, 5, 86, 78, 39, 35], ⟨67, true, (253217/1000000)⟩⟩, ⟨.polynomial 16, [47, 79, 83, 90, 89, 7, 62], ⟨26, true, (105809/500000)⟩⟩, ⟨.polynomial 24, [81, 90, 18, 83, 40, 20, 68], ⟨146, true, (10019/62500)⟩⟩, ⟨.polynomial 97, [61, 77, 16, 89, 41, 5, 67], ⟨357, true, (160031/1000000)⟩⟩, ⟨.polynomial 75, [62, 78, 18, 43, 93, 80, 69], ⟨137, true, (109089/500000)⟩⟩, ⟨.polynomial 88, [19, 75, 7, 33, 1, 80, 29], ⟨568, true, (56571/500000)⟩⟩, ⟨.polynomial 98, [9, 74, 83, 27, 93, 15, 69], ⟨469, true, (7221/40000)⟩⟩]
def state95 : List Endpoint := [⟨469, true, (7221/40000)⟩, ⟨568, true, (56571/500000)⟩, ⟨137, true, (109089/500000)⟩, ⟨357, true, (160031/1000000)⟩, ⟨146, true, (10019/62500)⟩, ⟨26, true, (105809/500000)⟩, ⟨67, true, (253217/1000000)⟩, ⟨379, true, (19339/125000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨469, true, (7221/40000)⟩, ⟨568, true, (56571/500000)⟩, ⟨137, true, (109089/500000)⟩, ⟨357, true, (160031/1000000)⟩, ⟨146, true, (10019/62500)⟩, ⟨26, true, (105809/500000)⟩, ⟨67, true, (253217/1000000)⟩, ⟨379, true, (19339/125000)⟩, ⟨14, true, (434689/1000000)⟩, ⟨457, true, (116063/1000000)⟩, ⟨45, true, (85399/200000)⟩, ⟨369, true, (94969/500000)⟩, ⟨136, true, (19277/100000)⟩, ⟨25, true, (260159/1000000)⟩, ⟨569, true, (58233/200000)⟩, ⟨345, true, (16287/50000)⟩, ⟨89, true, (73363/125000)⟩, ⟨15, true, (39347/100000)⟩, ⟨269, true, (127983/500000)⟩, ⟨78, false, (709323/1000000)⟩, ⟨16, true, (79779/200000)⟩, ⟨368, true, (25289/200000)⟩, ⟨67, false, (486421/1000000)⟩, ⟨135, false, (674603/1000000)⟩, ⟨13, true, (391111/1000000)⟩, ⟨345, false, (470329/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 21, 22, 23, 27, 32, 34, 35, 36, 42, 45, 68, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 28, [48, 31, 17, 7, 24, 32, 23], ⟨79, true, (8687/40000)⟩⟩, ⟨.polynomial 29, [6, 48, 42], ⟨24, true, (198809/500000)⟩⟩, ⟨.polynomial 32, [47, 1, 34], ⟨59, true, (16127/40000)⟩⟩, ⟨.polynomial 101, [43, 15, 7], ⟨134, true, (223037/500000)⟩⟩, ⟨.polynomial 38, [42, 25, 5], ⟨358, true, (332587/1000000)⟩⟩, ⟨.polynomial 40, [26, 16, 33], ⟨389, true, (409383/1000000)⟩⟩, ⟨.polynomial 78, [15, 42, 40], ⟨145, true, (302063/1000000)⟩⟩, ⟨.polynomial 99, [27, 29], ⟨17, true, (104613/500000)⟩⟩]
def state96 : List Endpoint := [⟨17, true, (104613/500000)⟩, ⟨145, true, (302063/1000000)⟩, ⟨389, true, (409383/1000000)⟩, ⟨358, true, (332587/1000000)⟩, ⟨134, true, (223037/500000)⟩, ⟨59, true, (16127/40000)⟩, ⟨24, true, (198809/500000)⟩, ⟨79, true, (8687/40000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 43, [25], ⟨13, true, (39347/100000)⟩⟩, ⟨.polynomial 44, [2], ⟨134, false, (697937/1000000)⟩⟩, ⟨.polynomial 44, [6], ⟨145, false, (276963/500000)⟩⟩, ⟨.polynomial 45, [26], ⟨135, false, (33713/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [31, 42, 55, 18, 22, 21, 49], ⟨456, true, (69907/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [39, 13, 31, 54, 55, 52, 7], ⟨368, true, (126569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [39, 1, 52, 54, 5, 22, 31], ⟨16, true, (20081/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [3, 49, 17, 18, 3], ⟨357, false, (181541/500000)⟩⟩]
def state97 : List Endpoint := [⟨357, false, (181541/500000)⟩, ⟨16, true, (20081/50000)⟩, ⟨368, true, (126569/1000000)⟩, ⟨456, true, (69907/500000)⟩, ⟨135, false, (33713/50000)⟩, ⟨145, false, (276963/500000)⟩, ⟨134, false, (697937/1000000)⟩, ⟨13, true, (39347/100000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [4, 50, 18, 19, 31, 9], ⟨457, true, (116621/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [6, 51, 53, 0, 15, 30, 66], ⟨27, true, (172207/1000000)⟩⟩]
def state98 : List Endpoint := [⟨27, true, (172207/1000000)⟩, ⟨457, true, (116621/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-39347/100000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-73363/125000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-16127/40000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2]), ((-332587/1000000),[])]
def factor4 : Polynomial := [((33713/50000),[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((697937/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (-1,[2]), ((33713/50000),[])]
def factor7 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((697937/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-58233/200000),[])]
def factor11 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-20081/50000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-104613/500000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-8687/40000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,4,5,9) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 13]), (-1,[2, 13]), (-1,[12])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (4,5,9,6) [7] false
end CoordinateRelation29
def factor29 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[6, 13]), (1,[3, 6]), (1,[7, 12]), (-1,[7])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (5,7,0,2,3) true (105001009/100000000)
end CoordinateRelation31
def factor31 : Polynomial := [((-68692809/100000000),[2]), ((68692809/100000000),[1]), ((105001009/100000000),[2, 9]), ((-105001009/100000000),[1, 9])]
def factor32 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-126569/1000000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-19339/125000),[])]
def factor39 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor41 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-198809/500000),[])]
def factor42 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor43 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-39347/100000),[])]
def factor44 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor47 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (39347/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((39347/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (73363/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((73363/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (16127/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((16127/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨358, true, (332587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)
    change (((332587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, true, (16287/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change (((16287/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (697937/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((697937/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, false, (33713/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((33713/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (302063/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((302063/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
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
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (58233/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((58233/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (20081/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((20081/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (104613/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((104613/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨79, true, (8687/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((8687/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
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
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,6) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 5 7 0 2 3 true (3049/10000) (4149/10000) (3049/10000) (105001009/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (5,7,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨57, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,0,2) true (4149/10000) (172207/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨27, true, (172207/1000000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨23, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨357, false, (181541/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((181541/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,5)) :=
      Bracket.read_sound (b := (2,3,5)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,5)) := by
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (126569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((126569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (19339/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((19339/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have he := hb (⟨24, true, (198809/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((198809/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (39347/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((39347/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((80663/500000),(299907/1000000)), ((17201/125000),(200767/500000)), ((629167/1000000),(71163/100000)), ((470239/1000000),(697537/1000000)), ((629167/1000000),(141253/200000)), ((6989/10000),(418579/500000)), ((703579/1000000),(40737/50000)), ((363347/1000000),(238521/500000)), ((381289/1000000),(88301/200000)), ((185759/250000),(815049/1000000)), ((934467/1000000),1), ((80663/500000),(78751/200000)), ((17201/125000),(243799/1000000)), ((888201/1000000),1)]

def box0 : Box := [((31/251),(427581/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(390613/500000)), ((23343/55000),(220/251)), ((583491/1000000),(870347/1000000)), ((572419/1000000),(220/251)), ((63621/200000),(220/251)), ((42497/250000),(310533/500000)), ((22789/100000),(161721/250000)), ((554857/1000000),(220/251)), ((173781/200000),1), ((31/251),(31657/55000)), ((31/251),(416509/1000000)), ((710409/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(427581/1000000)⟩, ⟨0,5,true,(572419/1000000)⟩, ⟨1,13,true,(710409/1000000)⟩, ⟨2,4,true,(583491/1000000)⟩, ⟨2,12,false,(416509/1000000)⟩, ⟨3,2,false,(390613/500000)⟩, ⟨3,10,true,(173781/200000)⟩, ⟨4,4,false,(870347/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(391797/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(390613/500000)), ((23343/55000),(157507/200000)), ((583491/1000000),(97783/125000)), ((572419/1000000),(429413/500000)), ((63621/200000),(429973/500000)), ((42497/250000),(586451/1000000)), ((22789/100000),(161721/250000)), ((554857/1000000),(220/251)), ((173781/200000),1), ((31/251),(31657/55000)), ((31/251),(416509/1000000)), ((189703/250000),1)]
def cutGroup1 : List Cut := [⟨5,3,false,(809393/1000000)⟩, ⟨6,4,false,(97783/125000)⟩, ⟨7,3,false,(157507/200000)⟩, ⟨8,5,false,(429413/500000)⟩, ⟨8,13,true,(189703/250000)⟩, ⟨9,6,false,(429973/500000)⟩, ⟨10,7,false,(586451/1000000)⟩, ⟨11,0,false,(391797/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(391797/1000000)), ((31/251),(31657/55000)), ((529671/1000000),(390613/500000)), ((23343/55000),(157507/200000)), ((583491/1000000),(97783/125000)), ((118107/200000),(429413/500000)), ((634323/1000000),(429973/500000)), ((43301/200000),(586451/1000000)), ((284537/1000000),(550163/1000000)), ((144019/250000),(429413/500000)), ((173781/200000),1), ((31/251),(31657/55000)), ((31/251),(416509/1000000)), ((189703/250000),1)]
def cutGroup2 : List Cut := [⟨11,5,true,(118107/200000)⟩, ⟨11,6,true,(546183/1000000)⟩, ⟨12,9,false,(429413/500000)⟩, ⟨13,8,true,(284537/1000000)⟩, ⟨14,9,true,(144019/250000)⟩, ⟨15,8,false,(550163/1000000)⟩, ⟨16,7,true,(43301/200000)⟩, ⟨17,6,true,(634323/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((141397/1000000),(391797/1000000)), ((31/251),(543859/1000000)), ((583491/1000000),(390613/500000)), ((23343/55000),(157507/200000)), ((583491/1000000),(390613/500000)), ((118107/200000),(858603/1000000)), ((634323/1000000),(429973/500000)), ((43301/200000),(586451/1000000)), ((77887/250000),(550163/1000000)), ((144019/250000),(429413/500000)), ((173781/200000),1), ((141397/1000000),(564251/1000000)), ((31/251),(416509/1000000)), ((189703/250000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(77887/250000)⟩, ⟨19,2,true,(583491/1000000)⟩, ⟨19,4,false,(390613/500000)⟩, ⟨20,0,true,(141397/1000000)⟩, ⟨20,1,false,(543859/1000000)⟩, ⟨21,11,true,(141397/1000000)⟩, ⟨22,11,false,(564251/1000000)⟩, ⟨23,5,false,(858603/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((141397/1000000),(391797/1000000)), ((129669/1000000),(261913/500000)), ((583491/1000000),(390613/500000)), ((427423/1000000),(390613/500000)), ((583491/1000000),(390613/500000)), ((118107/200000),(858603/1000000)), ((634323/1000000),(429973/500000)), ((43301/200000),(2323/4000)), ((77887/250000),(550163/1000000)), ((144019/250000),(429413/500000)), ((173781/200000),1), ((141397/1000000),(494831/1000000)), ((129669/1000000),(369219/1000000)), ((189703/250000),1)]
def cutGroup4 : List Cut := [⟨24,12,true,(129669/1000000)⟩, ⟨25,1,true,(129669/1000000)⟩, ⟨26,3,false,(390613/500000)⟩, ⟨27,1,false,(261913/500000)⟩, ⟨27,3,true,(427423/1000000)⟩, ⟨28,12,false,(369219/1000000)⟩, ⟨29,7,false,(2323/4000)⟩, ⟨30,11,false,(494831/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((28547/200000),(177473/500000)), ((16239/125000),(261913/500000)), ((583491/1000000),(390613/500000)), ((427423/1000000),(390613/500000)), ((149993/250000),(390613/500000)), ((80799/125000),(858603/1000000)), ((634323/1000000),(429973/500000)), ((43301/200000),(2323/4000)), ((77887/250000),(550163/1000000)), ((65421/100000),(429413/500000)), ((173781/200000),1), ((141397/1000000),(494831/1000000)), ((129669/1000000),(310923/1000000)), ((50069/62500),1)]
def cutGroup5 : List Cut := [⟨31,9,true,(65421/100000)⟩, ⟨32,0,true,(28547/200000)⟩, ⟨33,1,true,(16239/125000)⟩, ⟨0,0,false,(177473/500000)⟩, ⟨0,5,true,(80799/125000)⟩, ⟨2,4,true,(149993/250000)⟩, ⟨2,12,false,(310923/1000000)⟩, ⟨2,13,true,(50069/62500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((28547/200000),(177473/500000)), ((16239/125000),(261913/500000)), ((583491/1000000),(366737/500000)), ((427423/1000000),(146461/200000)), ((149993/250000),(180979/250000)), ((80799/125000),(210859/250000)), ((634323/1000000),(429973/500000)), ((43301/200000),(2323/4000)), ((77887/250000),(550163/1000000)), ((65421/100000),(429413/500000)), ((918431/1000000),1), ((35697/250000),(494831/1000000)), ((16239/125000),(310923/1000000)), ((50069/62500),1)]
def cutGroup6 : List Cut := [⟨34,12,true,(16239/125000)⟩, ⟨35,11,true,(35697/250000)⟩, ⟨3,2,false,(366737/500000)⟩, ⟨3,10,true,(918431/1000000)⟩, ⟨5,3,false,(734731/1000000)⟩, ⟨6,4,false,(180979/250000)⟩, ⟨7,3,false,(146461/200000)⟩, ⟨8,5,false,(210859/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((28547/200000),(177473/500000)), ((16239/125000),(261913/500000)), ((583491/1000000),(366737/500000)), ((427423/1000000),(146461/200000)), ((149993/250000),(180979/250000)), ((80799/125000),(210859/250000)), ((634323/1000000),(210561/250000)), ((727/2500),(108407/200000)), ((316823/1000000),(550163/1000000)), ((65421/100000),(416977/500000)), ((918431/1000000),1), ((35697/250000),(477983/1000000)), ((16239/125000),(310923/1000000)), ((838317/1000000),1)]
def cutGroup7 : List Cut := [⟨8,13,true,(838317/1000000)⟩, ⟨36,7,true,(727/2500)⟩, ⟨9,6,false,(210561/250000)⟩, ⟨9,11,false,(477983/1000000)⟩, ⟨10,7,false,(108407/200000)⟩, ⟨12,9,false,(210859/250000)⟩, ⟨37,9,false,(416977/500000)⟩, ⟨38,8,true,(316823/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((30817/200000),(177473/500000)), ((16239/125000),(471463/1000000)), ((149993/250000),(366737/500000)), ((427423/1000000),(146461/200000)), ((149993/250000),(180979/250000)), ((80799/125000),(210859/250000)), ((10646/15625),(210561/250000)), ((294491/1000000),(108407/200000)), ((82711/250000),(95043/200000)), ((65421/100000),(416977/500000)), ((918431/1000000),1), ((30817/200000),(477983/1000000)), ((16239/125000),(310923/1000000)), ((838317/1000000),1)]
def cutGroup8 : List Cut := [⟨15,8,false,(95043/200000)⟩, ⟨39,7,true,(294491/1000000)⟩, ⟨17,6,true,(10646/15625)⟩, ⟨18,8,true,(82711/250000)⟩, ⟨19,2,true,(149993/250000)⟩, ⟨20,0,true,(30817/200000)⟩, ⟨20,1,false,(471463/1000000)⟩, ⟨21,11,true,(30817/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((155371/1000000),(175293/500000)), ((134909/1000000),(471463/1000000)), ((149993/250000),(366737/500000)), ((107503/250000),(180979/250000)), ((149993/250000),(180979/250000)), ((80799/125000),(210859/250000)), ((10646/15625),(210561/250000)), ((294491/1000000),(50903/100000)), ((82711/250000),(95043/200000)), ((65421/100000),(416977/500000)), ((918431/1000000),1), ((30817/200000),(455257/1000000)), ((134909/1000000),(310923/1000000)), ((838317/1000000),1)]
def cutGroup9 : List Cut := [⟨24,12,true,(134909/1000000)⟩, ⟨25,1,true,(134909/1000000)⟩, ⟨26,3,false,(180979/250000)⟩, ⟨27,3,true,(107503/250000)⟩, ⟨40,0,false,(175293/500000)⟩, ⟨29,7,false,(50903/100000)⟩, ⟨30,11,false,(455257/1000000)⟩, ⟨32,0,true,(155371/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((155371/1000000),(306989/1000000)), ((135161/1000000),(117051/250000)), ((149993/250000),(366737/500000)), ((451037/1000000),(180979/250000)), ((76531/125000),(180979/250000)), ((345909/500000),(210859/250000)), ((10646/15625),(210561/250000)), ((294491/1000000),(50903/100000)), ((82711/250000),(95043/200000)), ((65421/100000),(416977/500000)), ((918431/1000000),1), ((30817/200000),(111229/250000)), ((134909/1000000),(246577/1000000)), ((838317/1000000),1)]
def cutGroup10 : List Cut := [⟨32,1,false,(117051/250000)⟩, ⟨41,3,true,(451037/1000000)⟩, ⟨33,1,true,(135161/1000000)⟩, ⟨0,0,false,(306989/1000000)⟩, ⟨0,5,true,(345909/500000)⟩, ⟨42,11,false,(111229/250000)⟩, ⟨2,4,true,(76531/125000)⟩, ⟨2,12,false,(246577/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((155371/1000000),(299907/1000000)), ((135161/1000000),(117051/250000)), ((149993/250000),(71163/100000)), ((451037/1000000),(697547/1000000)), ((76531/125000),(180979/250000)), ((6989/10000),(210859/250000)), ((10646/15625),(210561/250000)), ((294491/1000000),(50903/100000)), ((82711/250000),(95043/200000)), ((65421/100000),(416977/500000)), ((934467/1000000),1), ((155437/1000000),(111229/250000)), ((135161/1000000),(246577/1000000)), ((54357/62500),1)]
def cutGroup11 : List Cut := [⟨2,13,true,(54357/62500)⟩, ⟨43,0,false,(299907/1000000)⟩, ⟨43,5,true,(6989/10000)⟩, ⟨34,12,true,(135161/1000000)⟩, ⟨35,11,true,(155437/1000000)⟩, ⟨3,2,false,(71163/100000)⟩, ⟨3,10,true,(934467/1000000)⟩, ⟨5,3,false,(697547/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((155371/1000000),(299907/1000000)), ((135161/1000000),(117051/250000)), ((149993/250000),(71163/100000)), ((451037/1000000),(697537/1000000)), ((76531/125000),(141253/200000)), ((6989/10000),(418579/500000)), ((10646/15625),(165689/200000)), ((174009/500000),(50903/100000)), ((82711/250000),(95043/200000)), ((65421/100000),(815049/1000000)), ((934467/1000000),1), ((155437/1000000),(405687/1000000)), ((135161/1000000),(246577/1000000)), ((888201/1000000),1)]
def cutGroup12 : List Cut := [⟨6,4,false,(141253/200000)⟩, ⟨7,3,false,(697537/1000000)⟩, ⟨8,5,false,(418579/500000)⟩, ⟨8,13,true,(888201/1000000)⟩, ⟨36,7,true,(174009/500000)⟩, ⟨9,6,false,(165689/200000)⟩, ⟨9,11,false,(405687/1000000)⟩, ⟨37,9,false,(815049/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((155371/1000000),(299907/1000000)), ((135161/1000000),(117051/250000)), ((149993/250000),(71163/100000)), ((470239/1000000),(697537/1000000)), ((629167/1000000),(141253/200000)), ((6989/10000),(418579/500000)), ((10646/15625),(165689/200000)), ((174009/500000),(238521/500000)), ((381289/1000000),(88301/200000)), ((185759/250000),(815049/1000000)), ((934467/1000000),1), ((155437/1000000),(405687/1000000)), ((135161/1000000),(243799/1000000)), ((888201/1000000),1)]
def cutGroup13 : List Cut := [⟨44,7,false,(238521/500000)⟩, ⟨45,8,true,(381289/1000000)⟩, ⟨45,9,true,(144431/200000)⟩, ⟨45,12,false,(243799/1000000)⟩, ⟨15,4,true,(629167/1000000)⟩, ⟨15,8,false,(88301/200000)⟩, ⟨15,9,true,(185759/250000)⟩, ⟨46,3,true,(470239/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((80663/500000),(299907/1000000)), ((135161/1000000),(200767/500000)), ((629167/1000000),(71163/100000)), ((470239/1000000),(697537/1000000)), ((629167/1000000),(141253/200000)), ((6989/10000),(418579/500000)), ((703579/1000000),(40737/50000)), ((363347/1000000),(238521/500000)), ((381289/1000000),(88301/200000)), ((185759/250000),(815049/1000000)), ((934467/1000000),1), ((80663/500000),(78751/200000)), ((135161/1000000),(243799/1000000)), ((888201/1000000),1)]
def cutGroup14 : List Cut := [⟨39,6,false,(40737/50000)⟩, ⟨39,7,true,(363347/1000000)⟩, ⟨17,6,true,(703579/1000000)⟩, ⟨47,11,false,(78751/200000)⟩, ⟨19,2,true,(629167/1000000)⟩, ⟨20,0,true,(80663/500000)⟩, ⟨20,1,false,(200767/500000)⟩, ⟨21,11,true,(80663/500000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨24,12,true,(17201/125000)⟩, ⟨25,1,true,(17201/125000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state98, e.Holds (areaVars W)) :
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
    (hbox : BoundsRpmmpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCFP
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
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
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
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
  exact coordinate_bounds p hbox hs hstate98


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,6) false, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (1,7,8) false, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-240610532261/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-196576691833/500000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-5351467337/20000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-370725968361/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-372655066003/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-24679731627/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-416800531349/1000000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-15337258281/250000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-178497712399/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-68139087197/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-22912216413/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-32558921009/100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-380249623483/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4847889173/50000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-93831/500000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4472799209/62500000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6393169833/100000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-74942686467/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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
  have hf20 : SFact.Holds W (Bracket.fact (1,8,6) false) := by
    apply Bracket.fact_intro (1,8,6) false
    change sarea (W 1) (W 8) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (1,8,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (1,8,6) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,6) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (5,1,8)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
          [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((68076970111/100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (1,8,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨345, false, (370833/1000000)⟩, ⟨38, false, (4583650653/12500000000)⟩, ⟨24, false, (22978448221/50000000000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (385904852453/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (8385216961/20000000000)⟩, ⟨35, true, (629167/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,5) true (370833/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((370833/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (4583650653/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((4583650653/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (22978448221/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((22978448221/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (385904852453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-385904852453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (8385216961/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-8385216961/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (629167/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-629167/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,5,6⟩
def clause : Clause := [[(1,[24, 456]), (-1,[45, 246]), (-1,[46, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,3,4,6⟩
def clause : Clause := [[(-1,[35, 456]), (-1,[45, 356]), (1,[56, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [[(-1,[235, 456]), (-1,[245, 356]), (1,[256, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 9, 6], ⟨26, false, (273569/1000000)⟩⟩, ⟨.polynomial 1, [1, 6, 5], ⟨456, false, (184833/1000000)⟩⟩, ⟨.polynomial 2, [14, 5, 13, 10, 3], ⟨235, true, (28791/125000)⟩⟩, ⟨.polynomial 3, [13, 9, 12, 10, 5], ⟨456, true, (20367/125000)⟩⟩, ⟨.polynomial 4, [15, 0, 14, 8, 4], ⟨56, true, (381587/1000000)⟩⟩, ⟨.polynomial 5, [2, 1, 12, 9, 5], ⟨256, true, (9899/50000)⟩⟩, ⟨.polynomial 6, [15, 0, 1, 12, 4], ⟨26, true, (291613/1000000)⟩⟩]
def state0 : List Endpoint := [⟨26, true, (291613/1000000)⟩, ⟨256, true, (9899/50000)⟩, ⟨56, true, (381587/1000000)⟩, ⟨456, true, (20367/125000)⟩, ⟨235, true, (28791/125000)⟩, ⟨456, false, (184833/1000000)⟩, ⟨26, false, (273569/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  exact false_of_endpoints (index := areaIndex (0,2,6))
    (l := 0) (u := 6) (low := (291613/1000000)) (high := (273569/1000000))
    hstate0 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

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
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmpmmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmpmmpmm
