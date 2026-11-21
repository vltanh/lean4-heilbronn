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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRppmmm

/-! The scalar contradiction of the CR/FS route BoundsRppmmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmmpmm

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

def facts : List SFact := [Bracket.fact (7,1,8) true, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2051786147/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,6,9) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((7648663273/125500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((9415171/251000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (4,6,9) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  let tb11 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht3 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,1,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,1,8,9⟩) ht18
      (by decide : Plucker.infer ⟨7,0,1,8,9⟩ tb18 = some (Bracket.fact (7,1,8) true))
  let tb19 := (Bracket.fact (7,1,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (100347551/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (271723029/1575025000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1303301971/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (11022047447/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((11022047447/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (100347551/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((100347551/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (3262110413/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((3262110413/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((1303301971/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (13160246841/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((13160246841/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (13009/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13009/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (644331/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-644331/1255000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (128193024993/392187500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-128193024993/392187500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (271723029/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-271723029/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (271723029/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-271723029/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    signed_clause hs C23.terms (by simpa [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.1
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 52, 26], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [7, 43, 30], ⟨379, false, (22823/50000)⟩⟩, ⟨.polynomial 2, [72, 46, 63, 53, 19], ⟨123, true, (108297/1000000)⟩⟩, ⟨.polynomial 3, [45, 35, 44, 36, 10], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [61, 27, 59, 32, 4], ⟨59, true, (54677/500000)⟩⟩, ⟨.polynomial 5, [61, 31, 60, 32, 4], ⟨578, true, (105997/1000000)⟩⟩, ⟨.polynomial 6, [73, 50, 66, 3, 16], ⟨13, true, (27027/250000)⟩⟩, ⟨.polynomial 7, [0, 39, 60, 51, 22], ⟨139, true, (49533/500000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (49533/500000)⟩, ⟨13, true, (27027/250000)⟩, ⟨578, true, (105997/1000000)⟩, ⟨59, true, (54677/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨123, true, (108297/1000000)⟩, ⟨379, false, (22823/50000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 26, 45, 4, 6], ⟨478, true, (59973/500000)⟩⟩, ⟨.polynomial 9, [64, 30, 61, 3, 20], ⟨568, true, (14091/125000)⟩⟩, ⟨.polynomial 10, [51, 38, 2, 44, 15], ⟨149, true, (97949/1000000)⟩⟩, ⟨.polynomial 11, [74, 58, 52, 78, 69, 8, 21], ⟨39, true, (142791/1000000)⟩⟩, ⟨.polynomial 12, [49, 1, 30, 56, 48, 45, 14], ⟨379, true, (31293/200000)⟩⟩, ⟨.polynomial 13, [82, 3, 61, 68, 79, 48, 21], ⟨46, true, (6997/62500)⟩⟩, ⟨.polynomial 14, [76, 34, 9, 53, 2, 41, 19], ⟨67, true, (11819/125000)⟩⟩, ⟨.polynomial 15, [59, 35, 4, 54, 7, 46, 21], ⟨167, true, (50011/500000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (50011/500000)⟩, ⟨67, true, (11819/125000)⟩, ⟨46, true, (6997/62500)⟩, ⟨379, true, (31293/200000)⟩, ⟨39, true, (142791/1000000)⟩, ⟨149, true, (97949/1000000)⟩, ⟨568, true, (14091/125000)⟩, ⟨478, true, (59973/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [60, 34, 49, 52, 58, 38, 17], ⟨137, true, (10399/62500)⟩⟩, ⟨.polynomial 17, [30, 69, 7], ⟨56, false, (670767/1000000)⟩⟩, ⟨.polynomial 18, [3, 70, 39], ⟨78, true, (35069/125000)⟩⟩, ⟨.polynomial 19, [25, 6, 15], ⟨347, false, (142189/250000)⟩⟩, ⟨.polynomial 20, [60, 7, 44], ⟨359, true, (68493/200000)⟩⟩, ⟨.polynomial 21, [52, 17, 41], ⟨469, true, (289239/1000000)⟩⟩, ⟨.polynomial 22, [13, 18, 40], ⟨489, true, (63237/200000)⟩⟩, ⟨.polynomial 23, [74], ⟨123, true, (279/1000)⟩⟩]
def state2 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨489, true, (63237/200000)⟩, ⟨469, true, (289239/1000000)⟩, ⟨359, true, (68493/200000)⟩, ⟨347, false, (142189/250000)⟩, ⟨78, true, (35069/125000)⟩, ⟨56, false, (670767/1000000)⟩, ⟨137, true, (10399/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [40, 58, 79, 84, 39, 37], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [40, 56, 78, 12, 96, 77, 76], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [9, 54, 12, 83, 82, 17], ⟨578, true, (2237/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 49, 80, 13, 83, 0], ⟨568, true, (113553/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 59, 75, 77, 94, 88, 10], ⟨67, true, (29857/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [37, 63, 13, 72, 100, 99, 97], ⟨27, true, (21619/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [38, 64, 14, 73, 72, 20], ⟨479, true, (20963/200000)⟩⟩]
def state3 : List Endpoint := [⟨479, true, (20963/200000)⟩, ⟨27, true, (21619/200000)⟩, ⟨67, true, (29857/250000)⟩, ⟨568, true, (113553/1000000)⟩, ⟨578, true, (2237/20000)⟩, ⟨236, true, (28993/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨479, true, (20963/200000)⟩, ⟨27, true, (21619/200000)⟩, ⟨67, true, (29857/250000)⟩, ⟨568, true, (113553/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (63237/200000)⟩, ⟨469, true, (289239/1000000)⟩, ⟨359, true, (68493/200000)⟩, ⟨347, false, (142189/250000)⟩, ⟨137, true, (10399/62500)⟩, ⟨167, true, (50011/500000)⟩, ⟨379, true, (31293/200000)⟩, ⟨149, true, (97949/1000000)⟩, ⟨139, true, (49533/500000)⟩, ⟨13, true, (27027/250000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (100347551/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (271723029/1575025000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 21, 24, 25, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 50, 51, 52, 53, 57, 59, 60, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 87, 88, 91, 92, 94, 96, 99, 100, 101, 102] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [23, 40, 12, 48, 10, 41, 37], ⟨579, true, (119469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [12, 40, 46, 50, 68, 67, 2], ⟨26, true, (10847/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 41, 47, 51, 52, 14], ⟨136, true, (28137/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 42, 48, 52, 50, 17], ⟨369, true, (139063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [26, 13, 0, 53, 27, 19], ⟨146, false, (619981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [27, 14, 1, 54, 27], ⟨469, false, (596397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [28, 15, 2, 55, 27, 25], ⟨569, false, (304587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [29, 7, 21, 55, 24, 68, 64], ⟨17, true, (130039/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (130039/1000000)⟩, ⟨569, false, (304587/500000)⟩, ⟨469, false, (596397/1000000)⟩, ⟨146, false, (619981/1000000)⟩, ⟨369, true, (139063/1000000)⟩, ⟨136, true, (28137/200000)⟩, ⟨26, true, (10847/100000)⟩, ⟨579, true, (119469/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [29, 7, 22, 54, 75, 73, 71], ⟨27, true, (109523/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 22, 48, 49, 50, 46, 44], ⟨579, true, (1209/10000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 43, 10, 49, 60, 7, 26], ⟨137, true, (12447/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 44, 1, 47, 53, 49, 19], ⟨478, true, (3971/31250)⟩⟩, ⟨.polynomial 25, [72, 4, 52], ⟨14, true, (316039/1000000)⟩⟩, ⟨.polynomial 0, [40, 69, 16], ⟨56, false, (334971/500000)⟩⟩, ⟨.polynomial 26, [16, 70, 48], ⟨78, true, (76357/250000)⟩⟩, ⟨.polynomial 27, [19, 68, 64], ⟨234, true, (75493/250000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (75493/250000)⟩, ⟨78, true, (76357/250000)⟩, ⟨56, false, (334971/500000)⟩, ⟨14, true, (316039/1000000)⟩, ⟨478, true, (3971/31250)⟩, ⟨137, true, (12447/62500)⟩, ⟨579, true, (1209/10000)⟩, ⟨27, true, (109523/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [60, 12, 48], ⟨389, true, (325063/1000000)⟩⟩, ⟨.polynomial 29, [5, 17, 48], ⟨489, true, (324887/1000000)⟩⟩, ⟨.polynomial 30, [54, 8, 51], ⟨569, true, (3069/10000)⟩⟩, ⟨.polynomial 31, [41, 25, 70, 34, 69], ⟨459, false, (69571/200000)⟩⟩, ⟨.polynomial 5, [79, 23, 78, 56, 6], ⟨578, true, (56051/500000)⟩⟩, ⟨.polynomial 6, [85, 71, 8, 28, 47], ⟨13, true, (43559/250000)⟩⟩, ⟨.polynomial 7, [0, 37, 79, 72, 51], ⟨139, true, (108379/1000000)⟩⟩, ⟨.polynomial 9, [81, 57, 79, 2, 28], ⟨568, true, (28397/250000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (28397/250000)⟩, ⟨139, true, (108379/1000000)⟩, ⟨13, true, (43559/250000)⟩, ⟨578, true, (56051/500000)⟩, ⟨459, false, (69571/200000)⟩, ⟨569, true, (3069/10000)⟩, ⟨489, true, (324887/1000000)⟩, ⟨389, true, (325063/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [71, 61, 1, 65, 45], ⟨149, true, (991/10000)⟩⟩, ⟨.polynomial 12, [68, 0, 56, 75, 8, 65, 43], ⟨379, true, (162581/1000000)⟩⟩, ⟨.polynomial 13, [92, 2, 79, 84, 24, 68, 50], ⟨46, true, (11387/100000)⟩⟩, ⟨.polynomial 15, [77, 60, 2, 72, 4, 66, 49], ⟨167, true, (25299/250000)⟩⟩, ⟨.polynomial 32, [77, 59, 73, 10, 76, 60, 48], ⟨467, true, (11741/125000)⟩⟩, ⟨.polynomial 17, [56, 85, 5], ⟨56, false, (669907/1000000)⟩⟩, ⟨.polynomial 33, [79, 75, 1], ⟨347, true, (34991/125000)⟩⟩, ⟨.polynomial 19, [53, 5, 31], ⟨347, false, (70133/125000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (70133/125000)⟩, ⟨347, true, (34991/125000)⟩, ⟨56, false, (669907/1000000)⟩, ⟨467, true, (11741/125000)⟩, ⟨167, true, (25299/250000)⟩, ⟨46, true, (11387/100000)⟩, ⟨379, true, (162581/1000000)⟩, ⟨149, true, (991/10000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨347, false, (70133/125000)⟩, ⟨347, true, (34991/125000)⟩, ⟨56, false, (669907/1000000)⟩, ⟨467, true, (11741/125000)⟩, ⟨167, true, (25299/250000)⟩, ⟨46, true, (11387/100000)⟩, ⟨379, true, (162581/1000000)⟩, ⟨149, true, (991/10000)⟩, ⟨568, true, (28397/250000)⟩, ⟨139, true, (108379/1000000)⟩, ⟨13, true, (43559/250000)⟩, ⟨459, false, (69571/200000)⟩, ⟨569, true, (3069/10000)⟩, ⟨489, true, (324887/1000000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76357/250000)⟩, ⟨14, true, (316039/1000000)⟩, ⟨137, true, (12447/62500)⟩, ⟨27, true, (109523/1000000)⟩, ⟨479, true, (20963/200000)⟩, ⟨67, true, (29857/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 21, 23, 32, 34, 37, 38, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 98, 99] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 21, [3, 19, 37], ⟨469, true, (291743/1000000)⟩⟩, ⟨.polynomial 34, [46, 22], ⟨38, true, (99003/1000000)⟩⟩, ⟨.polynomial 23, [16], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [35, 44, 60, 8, 68, 17, 59], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [6, 43, 24, 64, 63, 12], ⟨578, true, (112113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [26, 43, 62, 25, 64, 0], ⟨568, true, (11359/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 47, 59, 60, 24, 67, 21], ⟨67, true, (125261/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [34, 49, 24, 8, 72, 71, 70], ⟨27, true, (27767/250000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (27767/250000)⟩, ⟨67, true, (125261/1000000)⟩, ⟨568, true, (11359/100000)⟩, ⟨578, true, (112113/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨469, true, (291743/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [35, 50, 25, 9, 57, 15], ⟨479, true, (52643/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [9, 12, 56, 59, 74, 73, 1], ⟨26, true, (4367/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [10, 13, 57, 60, 61, 27], ⟨136, true, (29609/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 14, 58, 61, 60, 17], ⟨369, true, (141983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [38, 11, 0, 62, 39, 19], ⟨146, false, (308381/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [39, 12, 1, 63, 39], ⟨469, false, (593477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [40, 13, 2, 64, 39, 25], ⟨569, false, (149757/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 6, 21, 16, 25, 31, 73], ⟨17, true, (73547/500000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (73547/500000)⟩, ⟨569, false, (149757/250000)⟩, ⟨469, false, (593477/1000000)⟩, ⟨146, false, (308381/500000)⟩, ⟨369, true, (141983/1000000)⟩, ⟨136, true, (29609/200000)⟩, ⟨26, true, (4367/40000)⟩, ⟨479, true, (52643/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 20, 19, 58, 59, 56, 28], ⟨579, true, (125253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 54, 8, 20, 68, 6, 26], ⟨137, true, (12949/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [3, 55, 1, 57, 62, 59, 31], ⟨478, true, (129/1000)⟩⟩, ⟨.polynomial 25, [80, 3, 61], ⟨14, true, (166547/500000)⟩⟩, ⟨.polynomial 26, [13, 77, 58], ⟨78, true, (311261/1000000)⟩⟩, ⟨.polynomial 27, [17, 75, 71], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 28, [68, 10, 58], ⟨389, true, (327983/1000000)⟩⟩, ⟨.polynomial 29, [4, 14, 58], ⟨489, true, (163643/500000)⟩⟩]
def state10 : List Endpoint := [⟨489, true, (163643/500000)⟩, ⟨389, true, (327983/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (311261/1000000)⟩, ⟨14, true, (166547/500000)⟩, ⟨478, true, (129/1000)⟩, ⟨137, true, (12949/62500)⟩, ⟨579, true, (125253/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [63, 7, 61], ⟨569, true, (311253/1000000)⟩⟩, ⟨.polynomial 31, [51, 47, 77, 32, 76], ⟨459, false, (347651/1000000)⟩⟩, ⟨.polynomial 6, [89, 77, 6, 23, 56], ⟨13, true, (94197/500000)⟩⟩, ⟨.polynomial 7, [0, 34, 85, 78, 60], ⟨139, true, (27627/250000)⟩⟩, ⟨.polynomial 10, [77, 68, 0, 71, 53], ⟨149, true, (99363/1000000)⟩⟩, ⟨.polynomial 12, [74, 0, 64, 80, 6, 71, 52], ⟨379, true, (163039/1000000)⟩⟩, ⟨.polynomial 13, [94, 24, 84, 89, 20, 74, 58], ⟨46, true, (2279/20000)⟩⟩, ⟨.polynomial 15, [82, 68, 2, 78, 3, 34, 57], ⟨167, true, (101589/1000000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (101589/1000000)⟩, ⟨46, true, (2279/20000)⟩, ⟨379, true, (163039/1000000)⟩, ⟨149, true, (99363/1000000)⟩, ⟨139, true, (27627/250000)⟩, ⟨13, true, (94197/500000)⟩, ⟨459, false, (347651/1000000)⟩, ⟨569, true, (311253/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨167, true, (101589/1000000)⟩, ⟨46, true, (2279/20000)⟩, ⟨379, true, (163039/1000000)⟩, ⟨149, true, (99363/1000000)⟩, ⟨139, true, (27627/250000)⟩, ⟨13, true, (94197/500000)⟩, ⟨459, false, (347651/1000000)⟩, ⟨569, true, (311253/1000000)⟩, ⟨489, true, (163643/500000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (311261/1000000)⟩, ⟨14, true, (166547/500000)⟩, ⟨137, true, (12949/62500)⟩, ⟨479, true, (52643/500000)⟩, ⟨27, true, (27767/250000)⟩, ⟨568, true, (11359/100000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨347, true, (34991/125000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 23, 24, 26, 30, 33, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [46, 31, 43, 8, 17, 32, 20], ⟨467, true, (11797/125000)⟩⟩, ⟨.polynomial 33, [47, 44, 0], ⟨347, true, (35047/125000)⟩⟩, ⟨.polynomial 19, [24, 4, 15], ⟨347, false, (112027/200000)⟩⟩, ⟨.polynomial 21, [2, 16, 36], ⟨469, true, (146331/500000)⟩⟩, ⟨.polynomial 23, [13], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [33, 42, 58, 6, 66, 14, 57], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [31, 43, 55, 56, 20, 63, 16], ⟨67, true, (126301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [30, 45, 19, 5, 68, 67, 66], ⟨27, true, (27949/250000)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (27949/250000)⟩, ⟨67, true, (126301/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨469, true, (146331/500000)⟩, ⟨347, false, (112027/200000)⟩, ⟨347, true, (35047/125000)⟩, ⟨467, true, (11797/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [31, 46, 20, 6, 53, 11], ⟨479, true, (105421/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 8, 52, 55, 70, 69, 1], ⟨26, true, (109323/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 9, 53, 56, 57, 22], ⟨136, true, (18703/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 10, 54, 57, 56, 13], ⟨369, true, (28459/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 8, 0, 58, 35, 15], ⟨146, false, (616403/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 9, 1, 59, 35], ⟨469, false, (118633/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [36, 10, 2, 60, 35, 20], ⟨569, false, (598841/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 6, 17, 13, 20, 26, 69], ⟨17, true, (38097/250000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (38097/250000)⟩, ⟨569, false, (598841/1000000)⟩, ⟨469, false, (118633/200000)⟩, ⟨146, false, (616403/1000000)⟩, ⟨369, true, (28459/200000)⟩, ⟨136, true, (18703/125000)⟩, ⟨26, true, (109323/1000000)⟩, ⟨479, true, (105421/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 16, 15, 54, 55, 52, 23], ⟨579, true, (15741/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 50, 8, 16, 64, 6, 21], ⟨137, true, (208943/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [3, 51, 1, 53, 58, 55, 26], ⟨478, true, (16173/125000)⟩⟩, ⟨.polynomial 25, [76, 3, 57], ⟨14, true, (84597/250000)⟩⟩, ⟨.polynomial 26, [13, 73, 54], ⟨78, true, (312301/1000000)⟩⟩, ⟨.polynomial 27, [15, 71, 67], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 28, [64, 10, 54], ⟨389, true, (65659/200000)⟩⟩, ⟨.polynomial 29, [4, 14, 54], ⟨489, true, (65561/200000)⟩⟩]
def state14 : List Endpoint := [⟨489, true, (65561/200000)⟩, ⟨389, true, (65659/200000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (312301/1000000)⟩, ⟨14, true, (84597/250000)⟩, ⟨478, true, (16173/125000)⟩, ⟨137, true, (208943/1000000)⟩, ⟨579, true, (15741/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [59, 7, 57], ⟨569, true, (38991/125000)⟩⟩, ⟨.polynomial 31, [47, 43, 73, 28, 72], ⟨459, false, (86901/250000)⟩⟩, ⟨.polynomial 6, [85, 73, 6, 21, 52], ⟨13, true, (95657/500000)⟩⟩, ⟨.polynomial 7, [0, 30, 81, 74, 56], ⟨139, true, (110959/1000000)⟩⟩, ⟨.polynomial 10, [73, 64, 0, 67, 49], ⟨149, true, (49709/500000)⟩⟩, ⟨.polynomial 12, [70, 0, 60, 76, 6, 67, 48], ⟨379, true, (81549/500000)⟩⟩, ⟨.polynomial 13, [90, 45, 80, 85, 20, 70, 54], ⟨46, true, (113967/1000000)⟩⟩, ⟨.polynomial 15, [78, 64, 2, 74, 3, 30, 53], ⟨167, true, (50853/500000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (50853/500000)⟩, ⟨46, true, (113967/1000000)⟩, ⟨379, true, (81549/500000)⟩, ⟨149, true, (49709/500000)⟩, ⟨139, true, (110959/1000000)⟩, ⟨13, true, (95657/500000)⟩, ⟨459, false, (86901/250000)⟩, ⟨569, true, (38991/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨167, true, (50853/500000)⟩, ⟨46, true, (113967/1000000)⟩, ⟨379, true, (81549/500000)⟩, ⟨149, true, (49709/500000)⟩, ⟨139, true, (110959/1000000)⟩, ⟨13, true, (95657/500000)⟩, ⟨459, false, (86901/250000)⟩, ⟨569, true, (38991/125000)⟩, ⟨489, true, (65561/200000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (312301/1000000)⟩, ⟨14, true, (84597/250000)⟩, ⟨137, true, (208943/1000000)⟩, ⟨479, true, (105421/1000000)⟩, ⟨27, true, (27949/250000)⟩, ⟨347, true, (35047/125000)⟩, ⟨568, true, (11359/100000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 23, 24, 30, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 32, [46, 31, 43, 8, 15, 32, 20], ⟨467, true, (94507/1000000)⟩⟩, ⟨.polynomial 33, [47, 44, 0], ⟨347, true, (280507/1000000)⟩⟩, ⟨.polynomial 19, [24, 4, 15], ⟨347, false, (559941/1000000)⟩⟩, ⟨.polynomial 21, [2, 16, 36], ⟨469, true, (4577/15625)⟩⟩, ⟨.polynomial 23, [13], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [33, 42, 58, 6, 66, 14, 57], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [31, 43, 55, 56, 20, 63, 16], ⟨67, true, (2531/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [30, 45, 19, 5, 68, 67, 66], ⟨27, true, (27989/250000)⟩⟩]
def state16 : List Endpoint := [⟨27, true, (27989/250000)⟩, ⟨67, true, (2531/20000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨469, true, (4577/15625)⟩, ⟨347, false, (559941/1000000)⟩, ⟨347, true, (280507/1000000)⟩, ⟨467, true, (94507/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [31, 46, 20, 6, 53, 11], ⟨479, true, (105453/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 8, 52, 55, 70, 69, 1], ⟨26, true, (21871/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 9, 53, 56, 57, 22], ⟨136, true, (9373/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 10, 54, 57, 56, 13], ⟨369, true, (71177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 8, 0, 58, 35, 15], ⟨146, false, (308167/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 9, 1, 59, 35], ⟨469, false, (296553/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [36, 10, 2, 60, 35, 20], ⟨569, false, (149701/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 6, 17, 13, 20, 26, 69], ⟨17, true, (153823/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (153823/1000000)⟩, ⟨569, false, (149701/250000)⟩, ⟨469, false, (296553/500000)⟩, ⟨146, false, (308167/500000)⟩, ⟨369, true, (71177/500000)⟩, ⟨136, true, (9373/62500)⟩, ⟨26, true, (21871/200000)⟩, ⟨479, true, (105453/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 16, 15, 54, 55, 52, 23], ⟨579, true, (63017/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 50, 8, 16, 64, 6, 21], ⟨137, true, (52329/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [3, 51, 1, 53, 58, 55, 26], ⟨478, true, (129467/1000000)⟩⟩, ⟨.polynomial 25, [76, 3, 57], ⟨14, true, (339823/1000000)⟩⟩, ⟨.polynomial 26, [13, 73, 54], ⟨78, true, (6251/20000)⟩⟩, ⟨.polynomial 27, [15, 71, 67], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 28, [64, 10, 54], ⟨389, true, (164177/500000)⟩⟩, ⟨.polynomial 29, [4, 14, 54], ⟨489, true, (4099/12500)⟩⟩]
def state18 : List Endpoint := [⟨489, true, (4099/12500)⟩, ⟨389, true, (164177/500000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (6251/20000)⟩, ⟨14, true, (339823/1000000)⟩, ⟨478, true, (129467/1000000)⟩, ⟨137, true, (52329/250000)⟩, ⟨579, true, (63017/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [59, 7, 57], ⟨569, true, (156017/500000)⟩⟩, ⟨.polynomial 31, [47, 43, 73, 28, 72], ⟨459, false, (173797/500000)⟩⟩, ⟨.polynomial 6, [85, 73, 6, 21, 52], ⟨13, true, (191949/1000000)⟩⟩, ⟨.polynomial 7, [0, 30, 81, 74, 56], ⟨139, true, (111057/1000000)⟩⟩, ⟨.polynomial 10, [73, 64, 0, 67, 49], ⟨149, true, (9943/100000)⟩⟩, ⟨.polynomial 12, [70, 0, 60, 76, 6, 67, 48], ⟨379, true, (16311/100000)⟩⟩, ⟨.polynomial 13, [90, 46, 80, 85, 20, 70, 54], ⟨46, true, (11397/100000)⟩⟩, ⟨.polynomial 15, [78, 64, 2, 74, 3, 30, 53], ⟨167, true, (12717/125000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (12717/125000)⟩, ⟨46, true, (11397/100000)⟩, ⟨379, true, (16311/100000)⟩, ⟨149, true, (9943/100000)⟩, ⟨139, true, (111057/1000000)⟩, ⟨13, true, (191949/1000000)⟩, ⟨459, false, (173797/500000)⟩, ⟨569, true, (156017/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨167, true, (12717/125000)⟩, ⟨46, true, (11397/100000)⟩, ⟨379, true, (16311/100000)⟩, ⟨149, true, (9943/100000)⟩, ⟨139, true, (111057/1000000)⟩, ⟨13, true, (191949/1000000)⟩, ⟨459, false, (173797/500000)⟩, ⟨569, true, (156017/500000)⟩, ⟨489, true, (4099/12500)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (6251/20000)⟩, ⟨14, true, (339823/1000000)⟩, ⟨137, true, (52329/250000)⟩, ⟨479, true, (105453/1000000)⟩, ⟨27, true, (27989/250000)⟩, ⟨347, true, (280507/1000000)⟩, ⟨568, true, (11359/100000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 23, 24, 30, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [46, 31, 43, 8, 15, 32, 20], ⟨467, true, (4727/50000)⟩⟩, ⟨.polynomial 33, [47, 44, 0], ⟨347, true, (14027/50000)⟩⟩, ⟨.polynomial 19, [24, 4, 15], ⟨347, false, (559897/1000000)⟩⟩, ⟨.polynomial 21, [2, 16, 36], ⟨469, true, (292993/1000000)⟩⟩, ⟨.polynomial 23, [13], ⟨123, true, (305203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [33, 42, 58, 6, 66, 14, 57], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [31, 43, 55, 56, 20, 63, 16], ⟨67, true, (7913/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [30, 45, 19, 5, 68, 67, 66], ⟨27, true, (11199/100000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (11199/100000)⟩, ⟨67, true, (7913/62500)⟩, ⟨236, true, (14901/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨469, true, (292993/1000000)⟩, ⟨347, false, (559897/1000000)⟩, ⟨347, true, (14027/50000)⟩, ⟨467, true, (4727/50000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [31, 46, 20, 6, 53, 11], ⟨479, true, (105461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 8, 52, 55, 70, 69, 1], ⟨26, true, (54681/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 9, 53, 56, 57, 22], ⟨136, true, (75021/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 10, 54, 57, 56, 13], ⟨369, true, (142367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 8, 0, 58, 35, 15], ⟨146, false, (616319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 9, 1, 59, 35], ⟨469, false, (593093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [36, 10, 2, 60, 35, 20], ⟨569, false, (149699/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 6, 17, 13, 20, 26, 69], ⟨17, true, (154191/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (154191/1000000)⟩, ⟨569, false, (149699/250000)⟩, ⟨469, false, (593093/1000000)⟩, ⟨146, false, (616319/1000000)⟩, ⟨369, true, (142367/1000000)⟩, ⟨136, true, (75021/500000)⟩, ⟨26, true, (54681/500000)⟩, ⟨479, true, (105461/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [38, 7, 18, 14, 38], ⟨347, false, (559889/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 17, 16, 55, 56, 53, 24], ⟨579, true, (126051/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 51, 9, 17, 65, 7, 22], ⟨137, true, (209397/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 52, 1, 54, 59, 56, 27], ⟨478, true, (25897/200000)⟩⟩, ⟨.polynomial 25, [77, 4, 58], ⟨14, true, (340191/1000000)⟩⟩, ⟨.polynomial 26, [14, 74, 55], ⟨78, true, (9769/31250)⟩⟩, ⟨.polynomial 27, [16, 72, 68], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 28, [65, 11, 55], ⟨389, true, (328367/1000000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (328367/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (9769/31250)⟩, ⟨14, true, (340191/1000000)⟩, ⟨478, true, (25897/200000)⟩, ⟨137, true, (209397/1000000)⟩, ⟨579, true, (126051/1000000)⟩, ⟨347, false, (559889/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [4, 15, 55], ⟨489, true, (163973/500000)⟩⟩, ⟨.polynomial 30, [60, 7, 58], ⟨569, true, (312051/1000000)⟩⟩, ⟨.polynomial 35, [84, 4, 43, 82, 53], ⟨37, true, (12101/62500)⟩⟩, ⟨.polynomial 36, [74, 70, 73, 8, 10], ⟨136, true, (75029/500000)⟩⟩, ⟨.polynomial 31, [50, 46, 76, 31, 75], ⟨459, false, (43449/125000)⟩⟩, ⟨.polynomial 6, [88, 76, 8, 24, 55], ⟨13, true, (96047/500000)⟩⟩, ⟨.polynomial 7, [0, 33, 84, 77, 59], ⟨139, true, (111079/1000000)⟩⟩, ⟨.polynomial 10, [76, 67, 0, 70, 52], ⟨149, true, (99433/1000000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (99433/1000000)⟩, ⟨139, true, (111079/1000000)⟩, ⟨13, true, (96047/500000)⟩, ⟨459, false, (43449/125000)⟩, ⟨136, true, (75029/500000)⟩, ⟨37, true, (12101/62500)⟩, ⟨569, true, (312051/1000000)⟩, ⟨489, true, (163973/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨149, true, (99433/1000000)⟩, ⟨139, true, (111079/1000000)⟩, ⟨13, true, (96047/500000)⟩, ⟨459, false, (43449/125000)⟩, ⟨136, true, (75029/500000)⟩, ⟨37, true, (12101/62500)⟩, ⟨569, true, (312051/1000000)⟩, ⟨489, true, (163973/500000)⟩, ⟨389, true, (328367/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (9769/31250)⟩, ⟨14, true, (340191/1000000)⟩, ⟨137, true, (209397/1000000)⟩, ⟨26, true, (54681/500000)⟩, ⟨479, true, (105461/1000000)⟩, ⟨27, true, (11199/100000)⟩, ⟨347, true, (14027/50000)⟩, ⟨467, true, (4727/50000)⟩, ⟨568, true, (11359/100000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (1303301971/1575025000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 22, 23, 24, 30, 31, 48, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [40, 0, 30, 46, 8, 37, 19], ⟨379, true, (20389/125000)⟩⟩, ⟨.polynomial 13, [58, 19, 49, 54, 14, 40, 25], ⟨46, true, (113971/1000000)⟩⟩, ⟨.polynomial 15, [48, 34, 2, 44, 3, 19, 24], ⟨167, true, (101743/1000000)⟩⟩, ⟨.polynomial 32, [48, 33, 45, 10, 19, 34, 23], ⟨467, true, (23637/250000)⟩⟩, ⟨.polynomial 33, [49, 46, 0], ⟨347, true, (70137/250000)⟩⟩, ⟨.polynomial 19, [27, 4, 19], ⟨347, false, (559887/1000000)⟩⟩, ⟨.polynomial 21, [2, 20, 38], ⟨469, true, (293009/1000000)⟩⟩, ⟨.polynomial 23, [16], ⟨123, true, (38151/125000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (38151/125000)⟩, ⟨469, true, (293009/1000000)⟩, ⟨347, false, (559887/1000000)⟩, ⟨347, true, (70137/250000)⟩, ⟨467, true, (23637/250000)⟩, ⟨167, true, (101743/1000000)⟩, ⟨46, true, (113971/1000000)⟩, ⟨379, true, (20389/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [37, 51, 62, 13, 60, 9, 43], ⟨179, true, (47459/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [36, 45, 60, 7, 67, 18, 59], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 46, 57, 58, 25, 65, 20], ⟨67, true, (126621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [34, 48, 23, 6, 69, 68, 67], ⟨27, true, (111997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [35, 49, 24, 7, 56, 12], ⟨479, true, (105463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [7, 9, 55, 58, 57, 12], ⟨369, true, (14237/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [36, 7, 0, 59, 37, 14], ⟨146, false, (154079/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [37, 8, 1, 60, 37], ⟨469, false, (59309/100000)⟩⟩]
def state25 : List Endpoint := [⟨469, false, (59309/100000)⟩, ⟨146, false, (154079/250000)⟩, ⟨369, true, (14237/100000)⟩, ⟨479, true, (105463/1000000)⟩, ⟨27, true, (111997/1000000)⟩, ⟨67, true, (126621/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (47459/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [38, 9, 2, 61, 37, 19], ⟨569, false, (299397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 4, 16, 12, 19, 28, 69], ⟨17, true, (154283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [40, 5, 17, 13, 40], ⟨347, false, (111977/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 16, 15, 56, 57, 54, 25], ⟨579, true, (63027/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 52, 7, 16, 66, 24, 21], ⟨137, true, (41883/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 53, 1, 55, 60, 57, 28], ⟨478, true, (129489/1000000)⟩⟩, ⟨.polynomial 25, [77, 4, 59], ⟨14, true, (340283/1000000)⟩⟩, ⟨.polynomial 26, [12, 74, 56], ⟨78, true, (312621/1000000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (312621/1000000)⟩, ⟨14, true, (340283/1000000)⟩, ⟨478, true, (129489/1000000)⟩, ⟨137, true, (41883/200000)⟩, ⟨579, true, (63027/500000)⟩, ⟨347, false, (111977/200000)⟩, ⟨17, true, (154283/1000000)⟩, ⟨569, false, (299397/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨78, true, (312621/1000000)⟩, ⟨14, true, (340283/1000000)⟩, ⟨478, true, (129489/1000000)⟩, ⟨137, true, (41883/200000)⟩, ⟨579, true, (63027/500000)⟩, ⟨347, false, (111977/200000)⟩, ⟨369, true, (14237/100000)⟩, ⟨479, true, (105463/1000000)⟩, ⟨27, true, (111997/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨179, true, (47459/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨347, true, (70137/250000)⟩, ⟨467, true, (23637/250000)⟩, ⟨379, true, (20389/125000)⟩, ⟨149, true, (99433/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (271723029/1575025000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 10, 11, 12, 14, 15, 16, 19, 20, 23, 24, 43, 44, 45, 46, 47, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [9, 40, 37], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 28, [35, 7, 26], ⟨389, true, (32837/100000)⟩⟩, ⟨.polynomial 29, [4, 9, 26], ⟨489, true, (20497/62500)⟩⟩, ⟨.polynomial 30, [31, 7, 29], ⟨569, true, (156027/500000)⟩⟩, ⟨.polynomial 37, [41, 18, 40, 39, 9], ⟨369, true, (142371/1000000)⟩⟩, ⟨.polynomial 6, [51, 43, 6, 16, 27], ⟨13, true, (3002/15625)⟩⟩, ⟨.polynomial 7, [0, 21, 49, 44, 29], ⟨139, true, (22217/200000)⟩⟩, ⟨.polynomial 10, [43, 36, 0, 39, 25], ⟨149, true, (49717/500000)⟩⟩]
def state27 : List Endpoint := [⟨149, true, (49717/500000)⟩, ⟨139, true, (22217/200000)⟩, ⟨13, true, (3002/15625)⟩, ⟨369, true, (142371/1000000)⟩, ⟨569, true, (156027/500000)⟩, ⟨489, true, (20497/62500)⟩, ⟨389, true, (32837/100000)⟩, ⟨234, true, (305209/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 12, [41, 0, 32, 46, 6, 39, 24], ⟨379, true, (163113/1000000)⟩⟩, ⟨.polynomial 15, [47, 35, 1, 44, 2, 22, 28], ⟨167, true, (20349/200000)⟩⟩, ⟨.polynomial 38, [9, 20, 51, 1, 21, 17, 30], ⟨279, true, (166613/1000000)⟩⟩, ⟨.polynomial 32, [48, 35, 46, 8, 23, 36, 28], ⟨467, true, (1891/20000)⟩⟩, ⟨.polynomial 33, [49, 47, 0], ⟨347, true, (5611/20000)⟩⟩, ⟨.polynomial 21, [1, 20, 39], ⟨469, true, (293013/1000000)⟩⟩, ⟨.polynomial 23, [13], ⟨123, true, (305209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 45, 54, 55, 23, 60, 15], ⟨67, true, (126623/1000000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (126623/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨469, true, (293013/1000000)⟩, ⟨347, true, (5611/20000)⟩, ⟨467, true, (1891/20000)⟩, ⟨279, true, (166613/1000000)⟩, ⟨167, true, (20349/200000)⟩, ⟨379, true, (163113/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [36, 47, 19, 3, 64, 63, 62], ⟨27, true, (111999/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [36, 3, 12, 54, 37, 9], ⟨146, false, (308157/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [37, 25, 9, 5, 12, 19, 61], ⟨17, true, (30861/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [1, 9, 7, 50, 18, 4, 28], ⟨237, true, (178449/1000000)⟩⟩, ⟨.polynomial 25, [65, 1, 51], ⟨14, true, (68061/200000)⟩⟩, ⟨.polynomial 26, [5, 63, 48], ⟨78, true, (312623/1000000)⟩⟩, ⟨.polynomial 6, [68, 60, 1, 7, 44], ⟨13, true, (24017/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [44, 53, 62, 63, 6, 68, 1], ⟨67, true, (3957/31250)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (3957/31250)⟩, ⟨13, true, (24017/125000)⟩, ⟨78, true, (312623/1000000)⟩, ⟨14, true, (68061/200000)⟩, ⟨237, true, (178449/1000000)⟩, ⟨17, true, (30861/200000)⟩, ⟨146, false, (308157/500000)⟩, ⟨27, true, (111999/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨67, true, (3957/31250)⟩, ⟨13, true, (24017/125000)⟩, ⟨14, true, (68061/200000)⟩, ⟨237, true, (178449/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨347, true, (5611/20000)⟩, ⟨279, true, (166613/1000000)⟩, ⟨379, true, (163113/1000000)⟩, ⟨369, true, (142371/1000000)⟩, ⟨569, true, (156027/500000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨479, true, (105463/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨124, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 3, 4, 9, 11, 13, 15, 19, 20, 23, 31, 33, 43, 46, 51, 53, 55, 57, 60, 61, 62, 64, 66, 67, 68, 69, 70] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [13, 11, 7, 5, 1, 2, 24], ⟨17, true, (154311/1000000)⟩⟩, ⟨.polynomial 25, [27, 0, 18], ⟨14, true, (340311/1000000)⟩⟩, ⟨.polynomial 26, [2, 25, 17], ⟨78, true, (19539/62500)⟩⟩, ⟨.polynomial 6, [30, 24, 1, 7, 17], ⟨13, true, (96069/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [17, 15, 11, 9, 0, 2, 28], ⟨17, true, (19289/125000)⟩⟩, ⟨.polynomial 25, [31, 0, 22], ⟨14, true, (42539/125000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (42539/125000)⟩, ⟨17, true, (19289/125000)⟩, ⟨13, true, (96069/500000)⟩, ⟨78, true, (19539/62500)⟩, ⟨14, true, (340311/1000000)⟩, ⟨17, true, (154311/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-42539/125000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-305209/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-156027/500000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-178449/1000000),[])]
def factor9 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-5611/20000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-142371/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-163113/1000000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-166613/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-19539/62500),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,4,5,7) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[2, 3]), (1,[4, 9]), (-1,[2, 9]), (-1,[8])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (42539/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((42539/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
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
  · have he := hb (⟨236, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (156027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((156027/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (178449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((178449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (5611/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((5611/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (142371/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((142371/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (163113/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((163113/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (166613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((166613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (19539/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((19539/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(133961/250000)), ((31/251),(470329/1000000)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((419533/1000000),(853821/1000000)), ((189923/1000000),(29279/50000)), ((145059/500000),(682041/1000000)), ((436129/1000000),(156699/200000)), ((187253/250000),1), ((31/251),(230683/500000)), ((31/251),(273007/1000000)), ((711049/1000000),1)]

def box0 : Box := [((31/251),(536183/1000000)), ((31/251),(528279/1000000)), ((32027/62500),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((370113/1000000),(220/251)), ((79157/500000),(586671/1000000)), ((8717/40000),(716029/1000000)), ((4051/31250),(156699/200000)), ((713309/1000000),1), ((31/251),(237107/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(713309/1000000)⟩, ⟨0,11,false,(237107/500000)⟩, ⟨1,0,false,(536183/1000000)⟩, ⟨2,1,false,(528279/1000000)⟩, ⟨3,3,true,(265387/500000)⟩, ⟨3,12,false,(17307/62500)⟩, ⟨4,13,true,(13881/20000)⟩, ⟨5,7,true,(79157/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(536183/1000000)), ((31/251),(528279/1000000)), ((32027/62500),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((19471/50000),(875129/1000000)), ((32053/200000),(29279/50000)), ((261481/1000000),(351791/500000)), ((161499/500000),(156699/200000)), ((713309/1000000),1), ((31/251),(237107/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup1 : List Cut := [⟨6,7,false,(29279/50000)⟩, ⟨7,6,false,(875129/1000000)⟩, ⟨8,9,true,(236987/1000000)⟩, ⟨9,8,false,(351791/500000)⟩, ⟨10,6,true,(19471/50000)⟩, ⟨11,8,true,(261481/1000000)⟩, ⟨12,9,true,(161499/500000)⟩, ⟨13,7,true,(32053/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(536183/1000000)), ((31/251),(470329/1000000)), ((13009/25000),(220/251)), ((265387/500000),(220/251)), ((265387/500000),(220/251)), ((265387/500000),(220/251)), ((3119/8000),(875129/1000000)), ((32053/200000),(29279/50000)), ((145059/500000),(175811/250000)), ((436129/1000000),(156699/200000)), ((713309/1000000),1), ((31/251),(237107/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(3119/8000)⟩, ⟨15,8,true,(145059/500000)⟩, ⟨16,9,true,(436129/1000000)⟩, ⟨17,5,true,(265387/500000)⟩, ⟨18,2,true,(13009/25000)⟩, ⟨19,4,true,(265387/500000)⟩, ⟨20,1,false,(470329/1000000)⟩, ⟨21,8,false,(175811/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(536183/1000000)), ((31/251),(470329/1000000)), ((13009/25000),(220/251)), ((135037/250000),(220/251)), ((265387/500000),(220/251)), ((265387/500000),(220/251)), ((3119/8000),(108521/125000)), ((32053/200000),(29279/50000)), ((145059/500000),(696693/1000000)), ((436129/1000000),(156699/200000)), ((739123/1000000),1), ((31/251),(467333/1000000)), ((31/251),(55159/200000)), ((175749/250000),1)]
def cutGroup3 : List Cut := [⟨0,10,true,(716427/1000000)⟩, ⟨0,11,false,(467333/1000000)⟩, ⟨3,3,true,(135037/250000)⟩, ⟨3,12,false,(55159/200000)⟩, ⟨4,13,true,(175749/250000)⟩, ⟨7,6,false,(108521/125000)⟩, ⟨22,10,true,(739123/1000000)⟩, ⟨9,8,false,(696693/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(536183/1000000)), ((31/251),(470329/1000000)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((40689/100000),(108521/125000)), ((554/3125),(29279/50000)), ((145059/500000),(696693/1000000)), ((436129/1000000),(156699/200000)), ((739123/1000000),1), ((31/251),(230683/500000)), ((31/251),(55159/200000)), ((175749/250000),1)]
def cutGroup4 : List Cut := [⟨10,6,true,(392309/1000000)⟩, ⟨13,7,true,(554/3125)⟩, ⟨14,6,true,(40689/100000)⟩, ⟨17,5,true,(135037/250000)⟩, ⟨18,2,true,(265387/500000)⟩, ⟨19,4,true,(135037/250000)⟩, ⟨23,2,true,(135037/250000)⟩, ⟨0,11,false,(230683/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(536183/1000000)), ((31/251),(470329/1000000)), ((135037/250000),(220/251)), ((140497/250000),(220/251)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((419533/1000000),(853821/1000000)), ((189923/1000000),(29279/50000)), ((145059/500000),(682041/1000000)), ((436129/1000000),(156699/200000)), ((187253/250000),1), ((31/251),(230683/500000)), ((31/251),(273007/1000000)), ((711049/1000000),1)]
def cutGroup5 : List Cut := [⟨3,3,true,(140497/250000)⟩, ⟨3,12,false,(273007/1000000)⟩, ⟨4,13,true,(711049/1000000)⟩, ⟨7,6,false,(853821/1000000)⟩, ⟨22,10,true,(187253/250000)⟩, ⟨9,8,false,(682041/1000000)⟩, ⟨13,7,true,(189923/1000000)⟩, ⟨14,6,true,(419533/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨17,5,true,(140497/250000)⟩, ⟨24,0,false,(133961/250000)⟩, ⟨19,4,true,(140497/250000)⟩, ⟨23,2,true,(140497/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  exact coordinate_bounds p hbox hs hstate30


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,1,8) true, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,9) false, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((4919188886537/62750000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2135331923449/31375000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-59926003113/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((19526897899/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((16780332367/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11245779961417/251000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-11839733226691/251000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((6660006897/500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1896586981021/125500000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-278946567669/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (2,7,4) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (3,5,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb17 := (Bracket.fact (8,9,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (7,1,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,1,8,9⟩) ht18
      (by decide : Plucker.infer ⟨7,0,1,8,9⟩ tb18 = some (Bracket.fact (7,1,8) true))
  let tb19 := (Bracket.fact (7,1,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨158, false, (12952042843/15750250000)⟩, ⟨489, false, (10883234407/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (91741749/251000000)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (109503/250000)⟩, ⟨129, false, (44929550483/125000000000)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (5803239409259/15687500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (2066270199627/12550000000000)⟩, ⟨35, true, (140497/250000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2798207157/15750250000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (12952042843/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((12952042843/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (10883234407/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((10883234407/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (91741749/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((91741749/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (20089810882201/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((20089810882201/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (12952042843/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((12952042843/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (109503/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((109503/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (44929550483/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((44929550483/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (12952042843/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((12952042843/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5803239409259/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5803239409259/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (140497/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-140497/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (2066270199627/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-2066270199627/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (140497/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-140497/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2798207157/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2798207157/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2798207157/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2798207157/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (4,7,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 57, 30], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [7, 48, 35], ⟨379, false, (450339/1000000)⟩⟩, ⟨.polynomial 2, [75, 56, 72, 58, 23], ⟨123, true, (2267/20000)⟩⟩, ⟨.polynomial 3, [50, 40, 49, 41, 10], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [66, 32, 64, 36, 4], ⟨59, true, (55019/500000)⟩⟩, ⟨.polynomial 5, [66, 35, 65, 36, 4], ⟨578, true, (105997/1000000)⟩⟩, ⟨.polynomial 6, [76, 55, 70, 3, 19], ⟨13, true, (109717/1000000)⟩⟩, ⟨.polynomial 7, [77, 39, 65, 59, 16], ⟨15, true, (119777/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (119777/1000000)⟩, ⟨13, true, (109717/1000000)⟩, ⟨578, true, (105997/1000000)⟩, ⟨59, true, (55019/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨123, true, (2267/20000)⟩, ⟨379, false, (450339/1000000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 45, 66, 57, 27], ⟨139, true, (19853/200000)⟩⟩, ⟨.polynomial 9, [56, 31, 51, 5, 7], ⟨478, true, (15197/125000)⟩⟩, ⟨.polynomial 10, [70, 35, 67, 4, 25], ⟨568, true, (14091/125000)⟩⟩, ⟨.polynomial 11, [57, 43, 2, 50, 16], ⟨149, true, (48987/500000)⟩⟩, ⟨.polynomial 12, [54, 0, 34, 61, 53, 50, 14], ⟨379, true, (78237/500000)⟩⟩, ⟨.polynomial 13, [85, 2, 66, 73, 82, 53, 23], ⟨46, true, (113357/1000000)⟩⟩, ⟨.polynomial 14, [80, 38, 9, 58, 79, 45, 19], ⟨67, true, (20667/200000)⟩⟩, ⟨.polynomial 15, [64, 39, 3, 59, 6, 51, 21], ⟨167, true, (12599/125000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (12599/125000)⟩, ⟨67, true, (20667/200000)⟩, ⟨46, true, (113357/1000000)⟩, ⟨379, true, (78237/500000)⟩, ⟨149, true, (48987/500000)⟩, ⟨568, true, (14091/125000)⟩, ⟨478, true, (15197/125000)⟩, ⟨139, true, (19853/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 43, 70, 3, 13, 12, 23], ⟨279, true, (143281/1000000)⟩⟩, ⟨.polynomial 17, [66, 39, 55, 58, 64, 43, 18], ⟨137, true, (84253/500000)⟩⟩, ⟨.polynomial 18, [66, 40, 62, 51, 65, 41, 22], ⟨467, true, (11819/125000)⟩⟩, ⟨.polynomial 19, [36, 76, 8], ⟨56, false, (670767/1000000)⟩⟩, ⟨.polynomial 20, [5, 77, 45], ⟨78, true, (57867/200000)⟩⟩, ⟨.polynomial 21, [29, 67, 60], ⟨359, true, (87247/250000)⟩⟩, ⟨.polynomial 22, [70, 66, 3], ⟨347, true, (35069/125000)⟩⟩, ⟨.polynomial 23, [29, 10, 19], ⟨347, false, (281313/500000)⟩⟩]
def state2 : List Endpoint := [⟨347, false, (281313/500000)⟩, ⟨347, true, (35069/125000)⟩, ⟨359, true, (87247/250000)⟩, ⟨78, true, (57867/200000)⟩, ⟨56, false, (670767/1000000)⟩, ⟨467, true, (11819/125000)⟩, ⟨137, true, (84253/500000)⟩, ⟨279, true, (143281/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [5, 20, 48], ⟨469, true, (290791/1000000)⟩⟩, ⟨.polynomial 25, [15, 21, 47], ⟨489, true, (63563/200000)⟩⟩, ⟨.polynomial 26, [3, 40], ⟨247, true, (99553/1000000)⟩⟩, ⟨.polynomial 27, [83], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 28, [20], ⟨13, true, (119777/1000000)⟩⟩, ⟨.polynomial 29, [78], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [49, 68, 89, 93, 48, 46], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [49, 66, 88, 17, 104, 87, 86], ⟨236, true, (28993/250000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (119777/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨247, true, (99553/1000000)⟩, ⟨489, true, (63563/200000)⟩, ⟨469, true, (290791/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (119777/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨247, true, (99553/1000000)⟩, ⟨489, true, (63563/200000)⟩, ⟨469, true, (290791/1000000)⟩, ⟨347, false, (281313/500000)⟩, ⟨347, true, (35069/125000)⟩, ⟨359, true, (87247/250000)⟩, ⟨78, true, (57867/200000)⟩, ⟨56, false, (670767/1000000)⟩, ⟨467, true, (11819/125000)⟩, ⟨137, true, (84253/500000)⟩, ⟨279, true, (143281/1000000)⟩, ⟨167, true, (12599/125000)⟩, ⟨67, true, (20667/200000)⟩, ⟨379, true, (78237/500000)⟩, ⟨149, true, (48987/500000)⟩, ⟨568, true, (14091/125000)⟩, ⟨139, true, (19853/200000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (91741749/251000000)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2798207157/15750250000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 28, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 49, 50, 51, 52, 54, 55, 56, 57, 61, 63, 64, 67, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 89, 90, 92, 93, 95, 96, 98, 99, 100, 102, 103, 104, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [12, 42, 17, 63, 62, 20], ⟨578, true, (2237/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [2, 41, 61, 18, 63, 0], ⟨568, true, (113553/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [33, 46, 58, 59, 70, 66, 13], ⟨67, true, (24133/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 25, 18, 8, 72, 68, 64], ⟨17, true, (24681/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 49, 18, 13, 76, 75, 73], ⟨27, true, (27319/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [33, 50, 19, 14, 57, 24], ⟨479, true, (26249/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 51, 20, 15, 16, 52, 49], ⟨579, true, (120161/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [15, 20, 57, 60, 79, 78, 2], ⟨26, true, (27421/250000)⟩⟩]
def state4 : List Endpoint := [⟨26, true, (27421/250000)⟩, ⟨579, true, (120161/1000000)⟩, ⟨479, true, (26249/250000)⟩, ⟨27, true, (27319/250000)⟩, ⟨17, true, (24681/200000)⟩, ⟨67, true, (24133/200000)⟩, ⟨568, true, (113553/1000000)⟩, ⟨578, true, (2237/20000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 21, 58, 61, 11, 73, 4], ⟨16, true, (29339/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 22, 59, 62, 63, 23], ⟨136, true, (142569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [18, 23, 60, 63, 62, 28], ⟨369, true, (7029/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [38, 18, 0, 64, 39, 30], ⟨146, false, (154113/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [39, 19, 1, 65, 39], ⟨469, false, (588759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [40, 20, 2, 66, 39, 37], ⟨569, false, (601591/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [40, 7, 32, 65, 86, 84, 81], ⟨27, true, (1728/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 31, 28, 60, 61, 58, 56], ⟨579, true, (6053/50000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (6053/50000)⟩, ⟨27, true, (1728/15625)⟩, ⟨569, false, (601591/1000000)⟩, ⟨469, false, (588759/1000000)⟩, ⟨146, false, (154113/250000)⟩, ⟨369, true, (7029/50000)⟩, ⟨136, true, (142569/1000000)⟩, ⟨16, true, (29339/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 55, 10, 29, 81, 7, 77], ⟨17, true, (32989/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 56, 11, 30, 71, 7, 38], ⟨137, true, (200931/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 57, 2, 60, 65, 62, 24], ⟨478, true, (63877/500000)⟩⟩, ⟨.polynomial 30, [83, 2, 64], ⟨14, true, (79489/250000)⟩⟩, ⟨.polynomial 0, [53, 80, 18], ⟨56, false, (334971/500000)⟩⟩, ⟨.polynomial 31, [18, 81, 61], ⟨78, true, (61333/200000)⟩⟩, ⟨.polynomial 32, [22, 79, 75], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 33, [72, 12, 61], ⟨389, true, (16329/50000)⟩⟩]
def state6 : List Endpoint := [⟨389, true, (16329/50000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (61333/200000)⟩, ⟨56, false, (334971/500000)⟩, ⟨14, true, (79489/250000)⟩, ⟨478, true, (63877/500000)⟩, ⟨137, true, (200931/1000000)⟩, ⟨17, true, (32989/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨389, true, (16329/50000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (61333/200000)⟩, ⟨56, false, (334971/500000)⟩, ⟨14, true, (79489/250000)⟩, ⟨478, true, (63877/500000)⟩, ⟨137, true, (200931/1000000)⟩, ⟨579, true, (6053/50000)⟩, ⟨27, true, (1728/15625)⟩, ⟨26, true, (27421/250000)⟩, ⟨479, true, (26249/250000)⟩, ⟨67, true, (24133/200000)⟩, ⟨568, true, (113553/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨347, true, (35069/125000)⟩, ⟨467, true, (11819/125000)⟩, ⟨149, true, (48987/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 8, 9, 16, 18, 21, 22, 25, 26, 28, 33, 37, 43, 47, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 93, 95, 96] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [5, 10, 31], ⟨489, true, (1303/4000)⟩⟩, ⟨.polynomial 35, [36, 8, 34], ⟨569, true, (15353/50000)⟩⟩, ⟨.polynomial 36, [24, 16, 50, 20, 49], ⟨459, false, (5393/15625)⟩⟩, ⟨.polynomial 5, [59, 15, 58, 38, 6], ⟨578, true, (56051/500000)⟩⟩, ⟨.polynomial 6, [63, 51, 8, 19, 30], ⟨13, true, (87423/500000)⟩⟩, ⟨.polynomial 8, [0, 23, 59, 52, 34], ⟨139, true, (6779/62500)⟩⟩, ⟨.polynomial 10, [61, 40, 59, 2, 19], ⟨568, true, (28397/250000)⟩⟩, ⟨.polynomial 11, [52, 43, 1, 46, 28], ⟨149, true, (9911/100000)⟩⟩]
def state7 : List Endpoint := [⟨149, true, (9911/100000)⟩, ⟨568, true, (28397/250000)⟩, ⟨139, true, (6779/62500)⟩, ⟨13, true, (87423/500000)⟩, ⟨578, true, (56051/500000)⟩, ⟨459, false, (5393/15625)⟩, ⟨569, true, (15353/50000)⟩, ⟨489, true, (1303/4000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 12, [49, 0, 39, 55, 8, 46, 27], ⟨379, true, (40693/250000)⟩⟩, ⟨.polynomial 13, [69, 2, 59, 64, 18, 49, 33], ⟨46, true, (11543/100000)⟩⟩, ⟨.polynomial 15, [57, 43, 2, 53, 4, 27, 32], ⟨167, true, (20433/200000)⟩⟩, ⟨.polynomial 18, [57, 42, 54, 10, 27, 43, 31], ⟨467, true, (101567/1000000)⟩⟩, ⟨.polynomial 19, [39, 65, 5], ⟨56, false, (669907/1000000)⟩⟩, ⟨.polynomial 22, [59, 56, 1], ⟨347, true, (287567/1000000)⟩⟩, ⟨.polynomial 23, [36, 5, 24], ⟨347, false, (554571/1000000)⟩⟩, ⟨.polynomial 24, [3, 25, 48], ⟨469, true, (299563/1000000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (299563/1000000)⟩, ⟨347, false, (554571/1000000)⟩, ⟨347, true, (287567/1000000)⟩, ⟨56, false, (669907/1000000)⟩, ⟨467, true, (101567/1000000)⟩, ⟨167, true, (20433/200000)⟩, ⟨46, true, (11543/100000)⟩, ⟨379, true, (40693/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 37, [57, 29], ⟨38, true, (99003/1000000)⟩⟩, ⟨.polynomial 27, [18], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [46, 55, 71, 8, 79, 19, 70], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [6, 54, 30, 75, 74, 12], ⟨578, true, (112113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [33, 54, 73, 31, 75, 0], ⟨568, true, (11359/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [46, 58, 70, 71, 29, 78, 23], ⟨67, true, (62793/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [45, 60, 28, 8, 83, 82, 81], ⟨27, true, (14051/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [46, 61, 29, 9, 68, 15], ⟨479, true, (106153/1000000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (106153/1000000)⟩, ⟨27, true, (14051/125000)⟩, ⟨67, true, (62793/500000)⟩, ⟨568, true, (11359/100000)⟩, ⟨578, true, (112113/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (99003/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [9, 12, 67, 70, 85, 84, 1], ⟨26, true, (27613/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [10, 13, 68, 71, 72, 31], ⟨136, true, (150077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 14, 69, 72, 71, 17], ⟨369, true, (71839/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [49, 11, 0, 73, 50, 19], ⟨146, false, (306511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [50, 12, 1, 74, 50], ⟨469, false, (585661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [51, 13, 2, 75, 50, 26], ⟨569, false, (23863/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [52, 6, 21, 16, 25, 34, 84], ⟨17, true, (37023/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [53, 7, 22, 17, 53], ⟨379, false, (428619/1000000)⟩⟩]
def state10 : List Endpoint := [⟨379, false, (428619/1000000)⟩, ⟨17, true, (37023/250000)⟩, ⟨569, false, (23863/40000)⟩, ⟨469, false, (585661/1000000)⟩, ⟨146, false, (306511/500000)⟩, ⟨369, true, (71839/500000)⟩, ⟨136, true, (150077/1000000)⟩, ⟨26, true, (27613/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 21, 20, 70, 71, 68, 30], ⟨579, true, (62737/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 66, 9, 21, 80, 7, 27], ⟨137, true, (104493/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [4, 67, 1, 69, 74, 71, 33], ⟨478, true, (129283/1000000)⟩⟩, ⟨.polynomial 30, [92, 4, 73], ⟨14, true, (83523/250000)⟩⟩, ⟨.polynomial 31, [14, 89, 70], ⟨78, true, (155793/500000)⟩⟩, ⟨.polynomial 32, [18, 87, 83], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 33, [80, 11, 70], ⟨389, true, (164839/500000)⟩⟩, ⟨.polynomial 34, [4, 15, 70], ⟨489, true, (82109/250000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (82109/250000)⟩, ⟨389, true, (164839/500000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (155793/500000)⟩, ⟨14, true, (83523/250000)⟩, ⟨478, true, (129283/1000000)⟩, ⟨137, true, (104493/500000)⟩, ⟨579, true, (62737/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨489, true, (82109/250000)⟩, ⟨389, true, (164839/500000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (155793/500000)⟩, ⟨14, true, (83523/250000)⟩, ⟨137, true, (104493/500000)⟩, ⟨579, true, (62737/500000)⟩, ⟨379, false, (428619/1000000)⟩, ⟨26, true, (27613/250000)⟩, ⟨479, true, (106153/1000000)⟩, ⟨27, true, (14051/125000)⟩, ⟨568, true, (11359/100000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨347, true, (287567/1000000)⟩, ⟨467, true, (101567/1000000)⟩, ⟨149, true, (9911/100000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 8, 15, 16, 17, 19, 22, 23, 26, 28, 32, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [33, 6, 31], ⟨569, true, (155737/500000)⟩⟩, ⟨.polynomial 6, [57, 46, 5, 13, 25], ⟨13, true, (94369/500000)⟩⟩, ⟨.polynomial 8, [0, 18, 53, 47, 29], ⟨139, true, (27639/250000)⟩⟩, ⟨.polynomial 9, [17, 32, 42, 12, 10], ⟨478, true, (131493/1000000)⟩⟩, ⟨.polynomial 11, [47, 38, 1, 41, 23], ⟨149, true, (99369/1000000)⟩⟩, ⟨.polynomial 12, [44, 0, 34, 50, 6, 41, 22], ⟨379, true, (653/4000)⟩⟩, ⟨.polynomial 13, [63, 17, 53, 58, 14, 44, 28], ⟨46, true, (115517/1000000)⟩⟩, ⟨.polynomial 15, [52, 38, 2, 48, 4, 22, 27], ⟨167, true, (51689/500000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (51689/500000)⟩, ⟨46, true, (115517/1000000)⟩, ⟨379, true, (653/4000)⟩, ⟨149, true, (99369/1000000)⟩, ⟨478, true, (131493/1000000)⟩, ⟨139, true, (27639/250000)⟩, ⟨13, true, (94369/500000)⟩, ⟨569, true, (155737/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 18, [52, 37, 49, 8, 22, 38, 26], ⟨467, true, (1609/15625)⟩⟩, ⟨.polynomial 22, [53, 50, 0], ⟨347, true, (18061/62500)⟩⟩, ⟨.polynomial 23, [30, 4, 19], ⟨347, false, (69117/125000)⟩⟩, ⟨.polynomial 24, [2, 20, 42], ⟨469, true, (302129/1000000)⟩⟩, ⟨.polynomial 27, [14], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [39, 48, 63, 6, 71, 15, 62], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [37, 49, 60, 61, 24, 68, 17], ⟨67, true, (15817/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [36, 51, 20, 5, 73, 72, 71], ⟨27, true, (56593/500000)⟩⟩]
def state13 : List Endpoint := [⟨27, true, (56593/500000)⟩, ⟨67, true, (15817/125000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨469, true, (302129/1000000)⟩, ⟨347, false, (69117/125000)⟩, ⟨347, true, (18061/62500)⟩, ⟨467, true, (1609/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [37, 52, 21, 6, 59, 11], ⟨479, true, (53199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 8, 58, 61, 75, 74, 1], ⟨26, true, (55317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 9, 59, 62, 63, 23], ⟨136, true, (243/1600)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 10, 60, 63, 62, 13], ⟨369, true, (144183/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [40, 8, 0, 64, 41, 15], ⟨146, false, (306227/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [41, 9, 1, 65, 41], ⟨469, false, (146289/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [42, 5, 16, 12, 20, 26, 73], ⟨17, true, (4789/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [43, 6, 17, 13, 43], ⟨379, false, (85393/200000)⟩⟩]
def state14 : List Endpoint := [⟨379, false, (85393/200000)⟩, ⟨17, true, (4789/31250)⟩, ⟨469, false, (146289/250000)⟩, ⟨146, false, (306227/500000)⟩, ⟨369, true, (144183/1000000)⟩, ⟨136, true, (243/1600)⟩, ⟨26, true, (55317/500000)⟩, ⟨479, true, (53199/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 16, 15, 60, 61, 58, 23], ⟨579, true, (63087/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 56, 8, 16, 70, 6, 22], ⟨137, true, (52699/250000)⟩⟩, ⟨.polynomial 30, [80, 3, 62], ⟨14, true, (21203/62500)⟩⟩, ⟨.polynomial 31, [12, 77, 59], ⟨78, true, (39067/125000)⟩⟩, ⟨.polynomial 32, [14, 75, 72], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 33, [69, 9, 59], ⟨389, true, (330183/1000000)⟩⟩, ⟨.polynomial 34, [26, 13, 59], ⟨489, true, (330891/1000000)⟩⟩, ⟨.polynomial 35, [64, 6, 62], ⟨569, true, (156087/500000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (156087/500000)⟩, ⟨489, true, (330891/1000000)⟩, ⟨389, true, (330183/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (39067/125000)⟩, ⟨14, true, (21203/62500)⟩, ⟨137, true, (52699/250000)⟩, ⟨579, true, (63087/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨569, true, (156087/500000)⟩, ⟨489, true, (330891/1000000)⟩, ⟨389, true, (330183/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (39067/125000)⟩, ⟨14, true, (21203/62500)⟩, ⟨137, true, (52699/250000)⟩, ⟨379, false, (85393/200000)⟩, ⟨26, true, (55317/500000)⟩, ⟨479, true, (53199/500000)⟩, ⟨27, true, (56593/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨347, true, (18061/62500)⟩, ⟨467, true, (1609/15625)⟩, ⟨149, true, (99369/1000000)⟩, ⟨568, true, (11359/100000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 8, 14, 15, 16, 19, 22, 23, 27, 43, 45, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 6, [56, 45, 5, 11, 24], ⟨13, true, (191613/1000000)⟩⟩, ⟨.polynomial 8, [0, 15, 52, 46, 28], ⟨139, true, (111/1000)⟩⟩, ⟨.polynomial 9, [14, 31, 41, 11, 9], ⟨478, true, (132469/1000000)⟩⟩, ⟨.polynomial 11, [46, 37, 1, 40, 22], ⟨149, true, (99423/1000000)⟩⟩, ⟨.polynomial 12, [43, 0, 33, 49, 6, 40, 21], ⟨379, true, (163333/1000000)⟩⟩, ⟨.polynomial 13, [62, 20, 52, 57, 13, 43, 27], ⟨46, true, (57769/500000)⟩⟩, ⟨.polynomial 15, [51, 37, 2, 47, 4, 19, 26], ⟨167, true, (103629/1000000)⟩⟩, ⟨.polynomial 18, [51, 36, 48, 8, 19, 37, 25], ⟨467, true, (103537/1000000)⟩⟩]
def state16 : List Endpoint := [⟨467, true, (103537/1000000)⟩, ⟨167, true, (103629/1000000)⟩, ⟨46, true, (57769/500000)⟩, ⟨379, true, (163333/1000000)⟩, ⟨149, true, (99423/1000000)⟩, ⟨478, true, (132469/1000000)⟩, ⟨139, true, (111/1000)⟩, ⟨13, true, (191613/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [52, 49, 0], ⟨347, true, (289537/1000000)⟩⟩, ⟨.polynomial 23, [29, 4, 18], ⟨347, false, (17269/31250)⟩⟩, ⟨.polynomial 24, [2, 19, 41], ⟨469, true, (60587/200000)⟩⟩, ⟨.polynomial 27, [14], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [38, 47, 62, 6, 70, 15, 61], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 48, 59, 60, 23, 67, 17], ⟨67, true, (126779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [35, 50, 20, 5, 72, 71, 70], ⟨27, true, (1417/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [36, 51, 21, 6, 58, 11], ⟨479, true, (106479/1000000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (106479/1000000)⟩, ⟨27, true, (1417/12500)⟩, ⟨67, true, (126779/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨469, true, (60587/200000)⟩, ⟨347, false, (17269/31250)⟩, ⟨347, true, (289537/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 8, 57, 60, 74, 73, 1], ⟨26, true, (55337/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 9, 58, 61, 62, 23], ⟨136, true, (15227/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 10, 59, 62, 61, 13], ⟨369, true, (144283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [39, 8, 0, 63, 40, 15], ⟨146, false, (612341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [40, 9, 1, 64, 40], ⟨469, false, (18283/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [41, 5, 16, 12, 20, 26, 72], ⟨17, true, (77339/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [42, 6, 17, 13, 42], ⟨379, false, (426323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 16, 15, 59, 60, 57, 23], ⟨579, true, (126287/1000000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (126287/1000000)⟩, ⟨379, false, (426323/1000000)⟩, ⟨17, true, (77339/500000)⟩, ⟨469, false, (18283/31250)⟩, ⟨146, false, (612341/1000000)⟩, ⟨369, true, (144283/1000000)⟩, ⟨136, true, (15227/100000)⟩, ⟨26, true, (55337/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 55, 8, 16, 69, 6, 22], ⟨137, true, (13199/62500)⟩⟩, ⟨.polynomial 30, [79, 3, 61], ⟨14, true, (170339/500000)⟩⟩, ⟨.polynomial 31, [12, 76, 58], ⟨78, true, (312779/1000000)⟩⟩, ⟨.polynomial 32, [14, 74, 71], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 33, [68, 9, 58], ⟨389, true, (330283/1000000)⟩⟩, ⟨.polynomial 34, [26, 13, 58], ⟨489, true, (82987/250000)⟩⟩, ⟨.polynomial 35, [63, 6, 61], ⟨569, true, (312287/1000000)⟩⟩, ⟨.polynomial 6, [87, 76, 5, 19, 55], ⟨13, true, (96123/500000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (96123/500000)⟩, ⟨569, true, (312287/1000000)⟩, ⟨489, true, (82987/250000)⟩, ⟨389, true, (330283/1000000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (312779/1000000)⟩, ⟨14, true, (170339/500000)⟩, ⟨137, true, (13199/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨13, true, (96123/500000)⟩, ⟨569, true, (312287/1000000)⟩, ⟨489, true, (82987/250000)⟩, ⟨389, true, (330283/1000000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (312779/1000000)⟩, ⟨14, true, (170339/500000)⟩, ⟨137, true, (13199/62500)⟩, ⟨379, false, (426323/1000000)⟩, ⟨26, true, (55337/500000)⟩, ⟨479, true, (106479/1000000)⟩, ⟨27, true, (1417/12500)⟩, ⟨347, true, (289537/1000000)⟩, ⟨467, true, (103537/1000000)⟩, ⟨149, true, (99423/1000000)⟩, ⟨568, true, (11359/100000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 16, 17, 23, 24, 28, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 8, [0, 14, 51, 45, 27], ⟨139, true, (55549/500000)⟩⟩, ⟨.polynomial 9, [13, 30, 40, 11, 9], ⟨478, true, (33211/250000)⟩⟩, ⟨.polynomial 11, [45, 36, 1, 39, 21], ⟨149, true, (19887/200000)⟩⟩, ⟨.polynomial 12, [42, 0, 32, 48, 6, 39, 20], ⟨379, true, (3267/20000)⟩⟩, ⟨.polynomial 13, [61, 19, 51, 56, 13, 42, 26], ⟨46, true, (57771/500000)⟩⟩, ⟨.polynomial 15, [50, 36, 2, 46, 4, 18, 25], ⟨167, true, (103719/1000000)⟩⟩, ⟨.polynomial 18, [50, 35, 47, 8, 18, 36, 24], ⟨467, true, (25943/250000)⟩⟩, ⟨.polynomial 22, [51, 48, 0], ⟨347, true, (72443/250000)⟩⟩]
def state20 : List Endpoint := [⟨347, true, (72443/250000)⟩, ⟨467, true, (25943/250000)⟩, ⟨167, true, (103719/1000000)⟩, ⟨46, true, (57771/500000)⟩, ⟨379, true, (3267/20000)⟩, ⟨149, true, (19887/200000)⟩, ⟨478, true, (33211/250000)⟩, ⟨139, true, (55549/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [28, 4, 18], ⟨347, false, (55251/100000)⟩⟩, ⟨.polynomial 24, [2, 19, 40], ⟨469, true, (303251/1000000)⟩⟩, ⟨.polynomial 27, [14], ⟨123, true, (305203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [37, 46, 61, 6, 69, 15, 60], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 47, 58, 59, 23, 66, 17], ⟨67, true, (63419/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [34, 49, 20, 5, 71, 70, 69], ⟨27, true, (56699/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [35, 50, 21, 6, 57, 11], ⟨479, true, (10651/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 8, 56, 59, 73, 72, 1], ⟨26, true, (110683/1000000)⟩⟩]
def state21 : List Endpoint := [⟨26, true, (110683/1000000)⟩, ⟨479, true, (10651/100000)⟩, ⟨27, true, (56699/500000)⟩, ⟨67, true, (63419/500000)⟩, ⟨236, true, (14901/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨469, true, (303251/1000000)⟩, ⟨347, false, (55251/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 9, 57, 60, 61, 23], ⟨136, true, (152363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 10, 58, 61, 60, 13], ⟨369, true, (144311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [38, 8, 0, 62, 39, 15], ⟨146, false, (61231/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [39, 9, 1, 63, 39], ⟨469, false, (146257/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 5, 16, 12, 20, 26, 71], ⟨17, true, (155053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [41, 6, 17, 13, 41], ⟨379, false, (426057/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 16, 15, 58, 59, 56, 23], ⟨579, true, (63153/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 54, 8, 16, 68, 6, 22], ⟨137, true, (26409/125000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (26409/125000)⟩, ⟨579, true, (63153/500000)⟩, ⟨379, false, (426057/1000000)⟩, ⟨17, true, (155053/1000000)⟩, ⟨469, false, (146257/250000)⟩, ⟨146, false, (61231/100000)⟩, ⟨369, true, (144311/1000000)⟩, ⟨136, true, (152363/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [78, 3, 60], ⟨14, true, (341053/1000000)⟩⟩, ⟨.polynomial 31, [12, 75, 57], ⟨78, true, (156419/500000)⟩⟩, ⟨.polynomial 32, [14, 73, 70], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 33, [67, 9, 57], ⟨389, true, (330311/1000000)⟩⟩, ⟨.polynomial 34, [26, 13, 57], ⟨489, true, (166177/500000)⟩⟩, ⟨.polynomial 35, [62, 6, 60], ⟨569, true, (156153/500000)⟩⟩, ⟨.polynomial 6, [86, 75, 5, 19, 54], ⟨13, true, (96197/500000)⟩⟩, ⟨.polynomial 8, [0, 28, 82, 76, 58], ⟨139, true, (1389/12500)⟩⟩]
def state23 : List Endpoint := [⟨139, true, (1389/12500)⟩, ⟨13, true, (96197/500000)⟩, ⟨569, true, (156153/500000)⟩, ⟨489, true, (166177/500000)⟩, ⟨389, true, (330311/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (156419/500000)⟩, ⟨14, true, (341053/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨139, true, (1389/12500)⟩, ⟨13, true, (96197/500000)⟩, ⟨569, true, (156153/500000)⟩, ⟨489, true, (166177/500000)⟩, ⟨389, true, (330311/1000000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (156419/500000)⟩, ⟨14, true, (341053/1000000)⟩, ⟨137, true, (26409/125000)⟩, ⟨379, false, (426057/1000000)⟩, ⟨26, true, (110683/1000000)⟩, ⟨479, true, (10651/100000)⟩, ⟨27, true, (56699/500000)⟩, ⟨347, true, (72443/250000)⟩, ⟨467, true, (25943/250000)⟩, ⟨568, true, (11359/100000)⟩, ⟨38, true, (99003/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (12952042843/15750250000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 16, 17, 18, 24, 25, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 9, [13, 29, 39, 11, 9], ⟨478, true, (66499/500000)⟩⟩, ⟨.polynomial 11, [44, 35, 1, 38, 20], ⟨149, true, (49719/500000)⟩⟩, ⟨.polynomial 12, [41, 0, 31, 47, 6, 38, 19], ⟨379, true, (81677/500000)⟩⟩, ⟨.polynomial 13, [60, 18, 50, 55, 13, 41, 25], ⟨46, true, (115543/1000000)⟩⟩, ⟨.polynomial 15, [49, 35, 2, 45, 4, 18, 24], ⟨167, true, (103753/1000000)⟩⟩, ⟨.polynomial 18, [49, 34, 46, 8, 18, 35, 23], ⟨467, true, (20773/200000)⟩⟩, ⟨.polynomial 22, [50, 47, 0], ⟨347, true, (57973/200000)⟩⟩, ⟨.polynomial 23, [27, 4, 18], ⟨347, false, (22099/40000)⟩⟩]
def state24 : List Endpoint := [⟨347, false, (22099/40000)⟩, ⟨347, true, (57973/200000)⟩, ⟨467, true, (20773/200000)⟩, ⟨167, true, (103753/1000000)⟩, ⟨46, true, (115543/1000000)⟩, ⟨379, true, (81677/500000)⟩, ⟨149, true, (49719/500000)⟩, ⟨478, true, (66499/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [2, 19, 39], ⟨469, true, (2427/8000)⟩⟩, ⟨.polynomial 27, [14], ⟨123, true, (38151/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [36, 45, 60, 6, 68, 15, 59], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [34, 46, 57, 58, 23, 65, 17], ⟨67, true, (126851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [33, 48, 20, 5, 70, 69, 68], ⟨27, true, (56703/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [34, 49, 21, 6, 56, 11], ⟨479, true, (106521/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 8, 55, 58, 59, 22], ⟨136, true, (152387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [7, 9, 56, 59, 58, 12], ⟨369, true, (144321/1000000)⟩⟩]
def state25 : List Endpoint := [⟨369, true, (144321/1000000)⟩, ⟨136, true, (152387/1000000)⟩, ⟨479, true, (106521/1000000)⟩, ⟨27, true, (56703/500000)⟩, ⟨67, true, (126851/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨469, true, (2427/8000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [36, 7, 0, 60, 37, 14], ⟨146, false, (612299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [37, 8, 1, 61, 37], ⟨469, false, (292509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [38, 4, 15, 11, 19, 25, 69], ⟨17, true, (155149/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [39, 5, 16, 12, 39], ⟨347, false, (34529/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [40, 6, 17, 13, 40], ⟨379, false, (425953/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [4, 16, 15, 57, 58, 55, 23], ⟨579, true, (126309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 53, 8, 16, 67, 7, 22], ⟨137, true, (105647/500000)⟩⟩, ⟨.polynomial 30, [77, 4, 59], ⟨14, true, (341149/1000000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (341149/1000000)⟩, ⟨137, true, (105647/500000)⟩, ⟨579, true, (126309/1000000)⟩, ⟨379, false, (425953/1000000)⟩, ⟨347, false, (34529/62500)⟩, ⟨17, true, (155149/1000000)⟩, ⟨469, false, (292509/500000)⟩, ⟨146, false, (612299/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [12, 74, 56], ⟨78, true, (312851/1000000)⟩⟩, ⟨.polynomial 32, [14, 72, 69], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 33, [66, 10, 56], ⟨389, true, (330321/1000000)⟩⟩, ⟨.polynomial 34, [26, 13, 56], ⟨489, true, (332519/1000000)⟩⟩, ⟨.polynomial 35, [61, 6, 59], ⟨569, true, (312309/1000000)⟩⟩, ⟨.polynomial 38, [84, 4, 45, 82, 54], ⟨37, true, (211097/1000000)⟩⟩, ⟨.polynomial 39, [75, 71, 74, 7, 10], ⟨136, true, (76197/500000)⟩⟩, ⟨.polynomial 6, [87, 76, 7, 21, 55], ⟨13, true, (192429/1000000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (192429/1000000)⟩, ⟨136, true, (76197/500000)⟩, ⟨37, true, (211097/1000000)⟩, ⟨569, true, (312309/1000000)⟩, ⟨489, true, (332519/1000000)⟩, ⟨389, true, (330321/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (312851/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨13, true, (192429/1000000)⟩, ⟨136, true, (76197/500000)⟩, ⟨37, true, (211097/1000000)⟩, ⟨569, true, (312309/1000000)⟩, ⟨489, true, (332519/1000000)⟩, ⟨389, true, (330321/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (312851/1000000)⟩, ⟨14, true, (341149/1000000)⟩, ⟨137, true, (105647/500000)⟩, ⟨379, false, (425953/1000000)⟩, ⟨479, true, (106521/1000000)⟩, ⟨27, true, (56703/500000)⟩, ⟨347, true, (57973/200000)⟩, ⟨467, true, (20773/200000)⟩, ⟨149, true, (49719/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2798207157/15750250000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 18, 19, 25, 26, 30, 49, 50, 51, 52, 53, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [0, 15, 44, 39, 23], ⟨139, true, (55563/500000)⟩⟩, ⟨.polynomial 9, [14, 26, 35, 12, 11], ⟨478, true, (66529/500000)⟩⟩, ⟨.polynomial 11, [39, 32, 1, 35, 20], ⟨149, true, (99439/1000000)⟩⟩, ⟨.polynomial 12, [37, 0, 28, 42, 8, 35, 19], ⟨379, true, (40839/250000)⟩⟩, ⟨.polynomial 15, [43, 31, 1, 39, 3, 18, 23], ⟨167, true, (103767/1000000)⟩⟩, ⟨.polynomial 18, [43, 30, 40, 9, 18, 31, 22], ⟨467, true, (103903/1000000)⟩⟩, ⟨.polynomial 22, [44, 41, 0], ⟨347, true, (289903/1000000)⟩⟩, ⟨.polynomial 23, [26, 3, 18], ⟨347, false, (276231/500000)⟩⟩]
def state28 : List Endpoint := [⟨347, false, (276231/500000)⟩, ⟨347, true, (289903/1000000)⟩, ⟨467, true, (103903/1000000)⟩, ⟨167, true, (103767/1000000)⟩, ⟨379, true, (40839/250000)⟩, ⟨149, true, (99439/1000000)⟩, ⟨478, true, (66529/500000)⟩, ⟨139, true, (55563/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [2, 19, 35], ⟨469, true, (4741/15625)⟩⟩, ⟨.polynomial 27, [15], ⟨123, true, (305209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [34, 46, 56, 12, 54, 9, 40], ⟨179, true, (94923/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [32, 42, 51, 52, 23, 58, 18], ⟨67, true, (63427/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 44, 21, 5, 62, 61, 60], ⟨27, true, (113409/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [33, 45, 22, 6, 50, 10], ⟨479, true, (53263/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [6, 8, 49, 52, 51, 10], ⟨369, true, (5773/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [34, 6, 0, 53, 35, 12], ⟨146, false, (122459/200000)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (122459/200000)⟩, ⟨369, true, (5773/40000)⟩, ⟨479, true, (53263/500000)⟩, ⟨27, true, (113409/1000000)⟩, ⟨67, true, (63427/500000)⟩, ⟨179, true, (94923/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨469, true, (4741/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 7, 1, 54, 35], ⟨469, false, (292507/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [36, 3, 13, 10, 17, 25, 61], ⟨17, true, (77587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [37, 4, 14, 11, 37], ⟨379, false, (42591/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 14, 13, 51, 52, 49, 22], ⟨579, true, (12631/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 47, 6, 14, 59, 21, 19], ⟨137, true, (2113/10000)⟩⟩, ⟨.polynomial 30, [68, 3, 53], ⟨14, true, (170587/500000)⟩⟩, ⟨.polynomial 31, [10, 65, 50], ⟨78, true, (156427/500000)⟩⟩, ⟨.polynomial 34, [21, 9, 48], ⟨489, true, (41573/125000)⟩⟩]
def state30 : List Endpoint := [⟨489, true, (41573/125000)⟩, ⟨78, true, (156427/500000)⟩, ⟨14, true, (170587/500000)⟩, ⟨137, true, (2113/10000)⟩, ⟨579, true, (12631/100000)⟩, ⟨379, false, (42591/100000)⟩, ⟨17, true, (77587/500000)⟩, ⟨469, false, (292507/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨489, true, (41573/125000)⟩, ⟨78, true, (156427/500000)⟩, ⟨14, true, (170587/500000)⟩, ⟨137, true, (2113/10000)⟩, ⟨579, true, (12631/100000)⟩, ⟨379, false, (42591/100000)⟩, ⟨479, true, (53263/500000)⟩, ⟨27, true, (113409/1000000)⟩, ⟨179, true, (94923/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨347, true, (289903/1000000)⟩, ⟨379, true, (40839/250000)⟩, ⟨149, true, (99439/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (140497/250000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 10, 11, 13, 14, 17, 20, 21, 30, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [24, 4, 22], ⟨569, true, (31231/100000)⟩⟩, ⟨.polynomial 6, [41, 33, 3, 10, 19], ⟨13, true, (96219/500000)⟩⟩, ⟨.polynomial 9, [12, 22, 30, 8, 7], ⟨478, true, (133083/1000000)⟩⟩, ⟨.polynomial 18, [34, 23, 32, 3, 13, 24, 17], ⟨467, true, (51959/500000)⟩⟩, ⟨.polynomial 22, [35, 33, 0], ⟨347, true, (144959/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [22, 31, 38, 39, 12, 44, 6], ⟨67, true, (25371/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [22, 33, 9, 1, 36, 18], ⟨479, true, (3329/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [22, 0, 18, 2, 5, 9, 44], ⟨17, true, (7759/50000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (7759/50000)⟩, ⟨479, true, (3329/31250)⟩, ⟨67, true, (25371/200000)⟩, ⟨347, true, (144959/500000)⟩, ⟨467, true, (51959/500000)⟩, ⟨478, true, (133083/1000000)⟩, ⟨13, true, (96219/500000)⟩, ⟨569, true, (31231/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,9, false⟩, [23, 1, 19, 3, 23], ⟨379, false, (425893/1000000)⟩⟩, ⟨.polynomial 30, [48, 1, 36], ⟨14, true, (17059/50000)⟩⟩, ⟨.polynomial 31, [4, 46, 33], ⟨78, true, (62571/200000)⟩⟩, ⟨.polynomial 34, [8, 4, 31], ⟨489, true, (332611/1000000)⟩⟩, ⟨.polynomial 6, [52, 44, 2, 21, 30], ⟨13, true, (4811/25000)⟩⟩, ⟨.polynomial 9, [8, 33, 41, 6, 4], ⟨478, true, (133093/1000000)⟩⟩, ⟨.polynomial 16, [27, 22, 49, 25, 23, 7, 30], ⟨279, true, (21861/125000)⟩⟩, ⟨.polynomial 18, [46, 35, 44, 3, 10, 36, 29], ⟨467, true, (25981/250000)⟩⟩]
def state32 : List Endpoint := [⟨467, true, (25981/250000)⟩, ⟨279, true, (21861/125000)⟩, ⟨478, true, (133093/1000000)⟩, ⟨13, true, (4811/25000)⟩, ⟨489, true, (332611/1000000)⟩, ⟨78, true, (62571/200000)⟩, ⟨14, true, (17059/50000)⟩, ⟨379, false, (425893/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 22, [47, 45, 0], ⟨347, true, (72481/250000)⟩⟩, ⟨.polynomial 25, [3, 10, 37], ⟨489, true, (332621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [33, 11, 29, 1, 5, 8, 55], ⟨17, true, (77591/500000)⟩⟩, ⟨.polynomial 30, [58, 0, 46], ⟨14, true, (170591/500000)⟩⟩, ⟨.polynomial 6, [60, 52, 0, 29, 38], ⟨13, true, (192441/1000000)⟩⟩, ⟨.polynomial 8, [0, 33, 58, 53, 40], ⟨139, true, (13891/125000)⟩⟩, ⟨.polynomial 15, [54, 44, 34, 51, 0, 6, 37], ⟨167, true, (4151/40000)⟩⟩, ⟨.polynomial 18, [54, 43, 52, 5, 6, 44, 37], ⟨467, true, (51963/500000)⟩⟩]
def state33 : List Endpoint := [⟨467, true, (51963/500000)⟩, ⟨167, true, (4151/40000)⟩, ⟨139, true, (13891/125000)⟩, ⟨13, true, (192441/1000000)⟩, ⟨14, true, (170591/500000)⟩, ⟨17, true, (77591/500000)⟩, ⟨489, true, (332621/1000000)⟩, ⟨347, true, (72481/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨467, true, (51963/500000)⟩, ⟨167, true, (4151/40000)⟩, ⟨14, true, (170591/500000)⟩, ⟨279, true, (21861/125000)⟩, ⟨78, true, (62571/200000)⟩, ⟨569, true, (31231/100000)⟩, ⟨379, true, (40839/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (347/500)⟩]
theorem retainChecked34 : references state33 [0, 1, 4, 9, 13, 23, 35, 49, 51, 52, 53, 54, 55, 58, 60, 62] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [12, 10, 0], ⟨347, true, (144963/500000)⟩⟩, ⟨.polynomial 40, [9, 1, 2], ⟨146, true, (300701/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (300701/1000000)⟩, ⟨347, true, (144963/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-170591/500000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-31231/100000),[])]
def factor5 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-144963/500000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-40839/250000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-300701/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-62571/200000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-21861/125000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (170591/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((170591/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (31231/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((31231/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (144963/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((144963/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (40839/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((40839/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (300701/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((300701/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (62571/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((62571/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (21861/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((21861/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(524323/1000000)), ((31/251),(470329/1000000)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((110653/250000),(34061/40000)), ((106501/500000),(287897/500000)), ((319203/1000000),(656117/1000000)), ((229841/500000),(156699/200000)), ((399109/500000),1), ((31/251),(106471/250000)), ((31/251),(66019/250000)), ((765501/1000000),1)]

def box0 : Box := [((31/251),(535313/1000000)), ((31/251),(470329/1000000)), ((140497/250000),(220/251)), ((116761/200000),(220/251)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((419533/1000000),(106607/125000)), ((189923/1000000),(14631/25000)), ((145059/500000),(682041/1000000)), ((436129/1000000),(156699/200000)), ((190637/250000),1), ((31/251),(112059/250000)), ((31/251),(269929/1000000)), ((182453/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(112059/250000)⟩, ⟨1,0,false,(535313/1000000)⟩, ⟨2,3,true,(116761/200000)⟩, ⟨2,12,false,(269929/1000000)⟩, ⟨3,13,true,(182453/250000)⟩, ⟨4,7,false,(14631/25000)⟩, ⟨5,6,false,(106607/125000)⟩, ⟨6,10,true,(190637/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(535313/1000000)), ((31/251),(470329/1000000)), ((140497/250000),(220/251)), ((116761/200000),(220/251)), ((140497/250000),(220/251)), ((116761/200000),(220/251)), ((85261/200000),(106607/125000)), ((39339/200000),(287897/500000)), ((298393/1000000),(656117/1000000)), ((10909/25000),(156699/200000)), ((190637/250000),1), ((31/251),(112059/250000)), ((31/251),(269929/1000000)), ((182453/250000),1)]
def cutGroup1 : List Cut := [⟨7,8,false,(656117/1000000)⟩, ⟨8,8,true,(291951/1000000)⟩, ⟨9,7,false,(287897/500000)⟩, ⟨10,7,true,(39339/200000)⟩, ⟨11,6,true,(85261/200000)⟩, ⟨12,9,true,(10909/25000)⟩, ⟨13,8,true,(298393/1000000)⟩, ⟨14,5,true,(116761/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(531959/1000000)), ((31/251),(470329/1000000)), ((116761/200000),(220/251)), ((603531/1000000),(220/251)), ((116761/200000),(220/251)), ((116761/200000),(220/251)), ((85261/200000),(34061/40000)), ((39339/200000),(287897/500000)), ((298393/1000000),(656117/1000000)), ((10909/25000),(156699/200000)), ((190637/250000),1), ((31/251),(436101/1000000)), ((31/251),(53371/200000)), ((149711/200000),1)]
def cutGroup2 : List Cut := [⟨15,0,false,(531959/1000000)⟩, ⟨16,4,true,(116761/200000)⟩, ⟨17,2,true,(116761/200000)⟩, ⟨0,11,false,(436101/1000000)⟩, ⟨2,3,true,(603531/1000000)⟩, ⟨2,12,false,(53371/200000)⟩, ⟨3,13,true,(149711/200000)⟩, ⟨5,6,false,(34061/40000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(527991/1000000)), ((31/251),(470329/1000000)), ((116761/200000),(220/251)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((217663/500000),(34061/40000)), ((51429/250000),(287897/500000)), ((306587/1000000),(656117/1000000)), ((109989/250000),(156699/200000)), ((390519/500000),1), ((31/251),(436101/1000000)), ((31/251),(53371/200000)), ((149711/200000),1)]
def cutGroup3 : List Cut := [⟨6,10,true,(390519/500000)⟩, ⟨8,8,true,(306587/1000000)⟩, ⟨10,7,true,(51429/250000)⟩, ⟨11,6,true,(217663/500000)⟩, ⟨14,5,true,(603531/1000000)⟩, ⟨15,0,false,(527991/1000000)⟩, ⟨16,4,true,(603531/1000000)⟩, ⟨18,9,true,(109989/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(527991/1000000)), ((31/251),(470329/1000000)), ((603531/1000000),(220/251)), ((619823/1000000),(220/251)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((217663/500000),(34061/40000)), ((106501/500000),(287897/500000)), ((319203/1000000),(656117/1000000)), ((109989/250000),(156699/200000)), ((399109/500000),1), ((31/251),(106471/250000)), ((31/251),(66019/250000)), ((765501/1000000),1)]
def cutGroup4 : List Cut := [⟨17,2,true,(603531/1000000)⟩, ⟨0,11,false,(106471/250000)⟩, ⟨2,3,true,(619823/1000000)⟩, ⟨2,12,false,(66019/250000)⟩, ⟨3,13,true,(765501/1000000)⟩, ⟨6,10,true,(399109/500000)⟩, ⟨8,8,true,(319203/1000000)⟩, ⟨10,7,true,(106501/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨11,6,true,(110653/250000)⟩, ⟨14,5,true,(619823/1000000)⟩, ⟨15,0,false,(524323/1000000)⟩, ⟨16,4,true,(619823/1000000)⟩, ⟨18,9,true,(229841/500000)⟩, ⟨17,2,true,(619823/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  exact coordinate_bounds p hbox hs hstate34


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmmpmm
