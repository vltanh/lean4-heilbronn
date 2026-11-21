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

/-! The scalar contradiction of the CR/FS route Rppmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmppm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (3,5,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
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
  have hf18 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (1,8,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (100347551/251000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (1303301971/1575025000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44013593341/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44013593341/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (610669/1255000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((610669/1255000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,9) true (1303301971/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((1303301971/1575025000))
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
    cap_seed hs (0,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((105104220669/156875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (35881091/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((35881091/62750000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (13009/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13009/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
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
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 1 3 4 6 9
def clause : Clause := [[(-1,[346, 19]), (-1,[469, 13]), (-1,[369, 14]), (1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 39, 30], ⟨347, false, (32123/50000)⟩⟩, ⟨.polynomial 0, [10, 48, 31], ⟨379, false, (22823/50000)⟩⟩, ⟨.polynomial 1, [73, 51, 69, 56, 22], ⟨123, true, (108297/1000000)⟩⟩, ⟨.polynomial 2, [52, 45, 51, 46, 2], ⟨136, true, (113923/1000000)⟩⟩, ⟨.polynomial 3, [51, 36, 49, 38, 14], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [75, 54, 68, 2, 17], ⟨13, true, (27027/250000)⟩⟩, ⟨.polynomial 5, [0, 38, 62, 55, 22], ⟨139, true, (49533/500000)⟩⟩, ⟨.polynomial 6, [54, 28, 47, 2, 5], ⟨478, true, (59973/500000)⟩⟩]
def state0 : List Endpoint := [⟨478, true, (59973/500000)⟩, ⟨139, true, (49533/500000)⟩, ⟨13, true, (27027/250000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨136, true, (113923/1000000)⟩, ⟨123, true, (108297/1000000)⟩, ⟨379, false, (22823/50000)⟩, ⟨347, false, (32123/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [53, 35, 1, 43, 15], ⟨149, true, (97949/1000000)⟩⟩, ⟨.polynomial 8, [58, 64, 42, 75, 55, 67, 15], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 9, [1, 76, 3, 0, 55, 68, 20], ⟨69, true, (25067/250000)⟩⟩, ⟨.polynomial 10, [57, 0, 40, 77, 56, 66, 16], ⟨46, true, (144657/1000000)⟩⟩, ⟨.polynomial 11, [81, 63, 57, 82, 73, 9, 24], ⟨39, true, (142791/1000000)⟩⟩, ⟨.polynomial 12, [53, 4, 34, 62, 51, 47, 16], ⟨379, true, (31293/200000)⟩⟩, ⟨.polynomial 13, [63, 69, 77, 55, 8, 45, 34], ⟨168, true, (12033/100000)⟩⟩, ⟨.polynomial 14, [60, 70, 76, 56, 2, 46, 35], ⟨689, true, (12419/100000)⟩⟩]
def state1 : List Endpoint := [⟨689, true, (12419/100000)⟩, ⟨168, true, (12033/100000)⟩, ⟨379, true, (31293/200000)⟩, ⟨39, true, (142791/1000000)⟩, ⟨46, true, (144657/1000000)⟩, ⟨69, true, (25067/250000)⟩, ⟨46, true, (71839/500000)⟩, ⟨149, true, (97949/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 37, 7, 56, 9, 8, 25], ⟨178, true, (25047/200000)⟩⟩, ⟨.polynomial 16, [86, 40, 80, 3, 11, 12, 27], ⟨79, true, (4861/50000)⟩⟩, ⟨.polynomial 17, [72, 41, 70, 4, 15, 13, 28], ⟨279, true, (135249/1000000)⟩⟩, ⟨.polynomial 18, [68, 40, 53, 57, 66, 41, 21], ⟨137, true, (10399/62500)⟩⟩, ⟨.polynomial 19, [68, 41, 62, 49, 67, 4, 25], ⟨467, true, (20071/200000)⟩⟩, ⟨.polynomial 20, [87, 9, 69], ⟨34, true, (330657/1000000)⟩⟩, ⟨.polynomial 21, [84, 4, 17], ⟨49, true, (293459/1000000)⟩⟩, ⟨.polynomial 22, [71, 65, 2], ⟨347, true, (57271/200000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (57271/200000)⟩, ⟨49, true, (293459/1000000)⟩, ⟨34, true, (330657/1000000)⟩, ⟨467, true, (20071/200000)⟩, ⟨137, true, (10399/62500)⟩, ⟨279, true, (135249/1000000)⟩, ⟨79, true, (4861/50000)⟩, ⟨178, true, (25047/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [33, 10, 19], ⟨347, false, (142189/250000)⟩⟩, ⟨.polynomial 24, [21, 66, 10], ⟨138, true, (327253/1000000)⟩⟩, ⟨.polynomial 25, [18, 21, 47], ⟨489, true, (63237/200000)⟩⟩, ⟨.polynomial 26, [3, 40], ⟨247, true, (25403/250000)⟩⟩, ⟨.polynomial 27, [82], ⟨123, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [47, 70, 84, 95, 93, 79, 65], ⟨456, true, (32053/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 71, 85, 96, 92, 6, 22], ⟨467, true, (12883/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [49, 72, 86, 97, 8, 76, 4], ⟨469, true, (362299/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (362299/1000000)⟩, ⟨467, true, (12883/100000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨247, true, (25403/250000)⟩, ⟨489, true, (63237/200000)⟩, ⟨138, true, (327253/1000000)⟩, ⟨347, false, (142189/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [50, 73, 87, 98, 89, 12, 15], ⟨167, true, (55089/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [50, 70, 92, 95, 89, 24, 60], ⟨179, true, (46843/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [49, 29, 16, 96, 89, 65, 18], ⟨678, true, (19301/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 30, 16, 7, 105, 98, 91], ⟨17, true, (121701/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [46, 70, 16, 12, 81, 27], ⟨479, true, (26409/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 6, 79, 85, 31, 100, 1], ⟨16, true, (69137/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [13, 7, 80, 86, 87, 18], ⟨136, true, (28137/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [14, 8, 81, 87, 84, 25], ⟨369, true, (139063/1000000)⟩⟩]
def state4 : List Endpoint := [⟨369, true, (139063/1000000)⟩, ⟨136, true, (28137/200000)⟩, ⟨16, true, (69137/500000)⟩, ⟨479, true, (26409/250000)⟩, ⟨17, true, (121701/1000000)⟩, ⟨678, true, (19301/200000)⟩, ⟨179, true, (46843/500000)⟩, ⟨167, true, (55089/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨369, true, (139063/1000000)⟩, ⟨136, true, (28137/200000)⟩, ⟨16, true, (69137/500000)⟩, ⟨479, true, (26409/250000)⟩, ⟨678, true, (19301/200000)⟩, ⟨179, true, (46843/500000)⟩, ⟨167, true, (55089/500000)⟩, ⟨469, true, (362299/1000000)⟩, ⟨467, true, (12883/100000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (63237/200000)⟩, ⟨138, true, (327253/1000000)⟩, ⟨347, true, (57271/200000)⟩, ⟨34, true, (330657/1000000)⟩, ⟨79, true, (4861/50000)⟩, ⟨178, true, (25047/200000)⟩, ⟨689, true, (12419/100000)⟩, ⟨168, true, (12033/100000)⟩, ⟨379, true, (31293/200000)⟩, ⟨39, true, (142791/1000000)⟩, ⟨149, true, (97949/1000000)⟩, ⟨139, true, (49533/500000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨459, false, (100347551/251000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 22, 23, 24, 25, 26, 27, 31, 33, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 64, 65, 66, 67, 68, 71, 74, 75, 76, 81, 82, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 99, 100, 102, 103, 105, 106, 108, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [31, 7, 0, 56, 32, 21], ⟨146, false, (619981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [32, 8, 1, 57, 32], ⟨469, false, (596397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,9, true⟩, [33, 9, 2, 58, 31, 29], ⟨569, false, (304587/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [34, 6, 22, 16, 34], ⟨347, false, (566359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,8, true⟩, [35, 7, 23, 17, 59, 15], ⟨478, true, (60573/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [33, 23, 56, 6, 24, 10, 46], ⟨679, true, (651/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 12, 14, 54, 55, 51, 49], ⟨579, true, (1209/10000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 1, 10, 15, 74, 9, 70], ⟨17, true, (133503/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (133503/1000000)⟩, ⟨579, true, (1209/10000)⟩, ⟨679, true, (651/6250)⟩, ⟨478, true, (60573/500000)⟩, ⟨347, false, (566359/1000000)⟩, ⟨569, false, (304587/500000)⟩, ⟨469, false, (596397/1000000)⟩, ⟨146, false, (619981/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [33, 49, 11, 3, 65, 20, 30], ⟨137, true, (106287/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 25, 51, 55, 74, 11, 71], ⟨67, true, (63119/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [7, 4, 3, 54, 60, 57, 21], ⟨478, true, (3971/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [34, 52, 4, 53, 81, 79, 31], ⟨37, true, (215699/1000000)⟩⟩, ⟨.polynomial 28, [78, 4, 60], ⟨14, true, (319503/1000000)⟩⟩, ⟨.polynomial 29, [79, 28, 16], ⟨49, true, (18491/62500)⟩⟩, ⟨.polynomial 30, [78, 4, 58], ⟨56, true, (156119/500000)⟩⟩, ⟨.polynomial 31, [71, 67, 23], ⟨347, true, (31483/100000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (31483/100000)⟩, ⟨56, true, (156119/500000)⟩, ⟨49, true, (18491/62500)⟩, ⟨14, true, (319503/1000000)⟩, ⟨37, true, (215699/1000000)⟩, ⟨478, true, (3971/31250)⟩, ⟨67, true, (63119/500000)⟩, ⟨137, true, (106287/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [47, 0, 19], ⟨379, false, (203997/500000)⟩⟩, ⟨.polynomial 32, [69, 68, 21], ⟨378, true, (56501/200000)⟩⟩, ⟨.polynomial 33, [69, 18, 35], ⟨389, true, (356253/1000000)⟩⟩, ⟨.polynomial 34, [67, 8, 35], ⟨148, true, (345307/1000000)⟩⟩, ⟨.polynomial 35, [64, 13, 14], ⟨569, true, (15903/50000)⟩⟩, ⟨.polynomial 2, [78, 73, 77, 12, 17], ⟨136, true, (29773/200000)⟩⟩, ⟨.polynomial 36, [78, 41, 76, 74, 18], ⟨369, true, (34913/250000)⟩⟩, ⟨.polynomial 3, [7, 44, 77, 71, 55], ⟨479, true, (108819/1000000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (108819/1000000)⟩, ⟨369, true, (34913/250000)⟩, ⟨136, true, (29773/200000)⟩, ⟨569, true, (15903/50000)⟩, ⟨148, true, (345307/1000000)⟩, ⟨389, true, (356253/1000000)⟩, ⟨378, true, (56501/200000)⟩, ⟨379, false, (203997/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [95, 81, 11, 34, 58], ⟨13, true, (87669/500000)⟩⟩, ⟨.polynomial 5, [0, 46, 88, 82, 62], ⟨139, true, (54261/500000)⟩⟩, ⟨.polynomial 6, [10, 67, 8, 2, 9], ⟨478, true, (18389/125000)⟩⟩, ⟨.polynomial 37, [80, 68, 9, 20, 10], ⟨578, true, (6557/62500)⟩⟩, ⟨.polynomial 7, [82, 73, 2, 77, 57], ⟨149, true, (99117/1000000)⟩⟩, ⟨.polynomial 38, [85, 92, 36, 4, 6, 16, 60], ⟨16, true, (8811/62500)⟩⟩, ⟨.polynomial 8, [87, 92, 10, 99, 85, 0, 58], ⟨46, true, (159081/1000000)⟩⟩, ⟨.polynomial 11, [45, 89, 85, 102, 17, 41, 65], ⟨39, true, (40579/200000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (40579/200000)⟩, ⟨46, true, (159081/1000000)⟩, ⟨16, true, (8811/62500)⟩, ⟨149, true, (99117/1000000)⟩, ⟨578, true, (6557/62500)⟩, ⟨478, true, (18389/125000)⟩, ⟨139, true, (54261/500000)⟩, ⟨13, true, (87669/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨39, true, (40579/200000)⟩, ⟨46, true, (159081/1000000)⟩, ⟨149, true, (99117/1000000)⟩, ⟨578, true, (6557/62500)⟩, ⟨478, true, (18389/125000)⟩, ⟨139, true, (54261/500000)⟩, ⟨13, true, (87669/500000)⟩, ⟨479, true, (108819/1000000)⟩, ⟨136, true, (29773/200000)⟩, ⟨569, true, (15903/50000)⟩, ⟨389, true, (356253/1000000)⟩, ⟨378, true, (56501/200000)⟩, ⟨347, true, (31483/100000)⟩, ⟨56, true, (156119/500000)⟩, ⟨49, true, (18491/62500)⟩, ⟨14, true, (319503/1000000)⟩, ⟨37, true, (215699/1000000)⟩, ⟨137, true, (106287/500000)⟩, ⟨17, true, (133503/1000000)⟩, ⟨179, true, (46843/500000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨34, true, (330657/1000000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 23, 24, 37, 41, 42, 46, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [11, 2, 40, 53, 10, 45, 26], ⟨379, true, (166901/1000000)⟩⟩, ⟨.polynomial 13, [54, 59, 16, 48, 7, 45, 40], ⟨168, true, (132321/1000000)⟩⟩, ⟨.polynomial 14, [52, 60, 16, 49, 2, 46, 41], ⟨689, true, (33189/250000)⟩⟩, ⟨.polynomial 15, [56, 43, 5, 14, 8, 7, 33], ⟨178, true, (5239/40000)⟩⟩, ⟨.polynomial 16, [26, 23, 19, 3, 10, 11, 35], ⟨79, true, (117951/1000000)⟩⟩, ⟨.polynomial 17, [62, 24, 60, 4, 26, 12, 36], ⟨279, true, (81773/500000)⟩⟩, ⟨.polynomial 20, [69, 7, 58], ⟨34, true, (345081/1000000)⟩⟩, ⟨.polynomial 21, [68, 2, 14], ⟨49, true, (31977/100000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (31977/100000)⟩, ⟨34, true, (345081/1000000)⟩, ⟨279, true, (81773/500000)⟩, ⟨79, true, (117951/1000000)⟩, ⟨178, true, (5239/40000)⟩, ⟨689, true, (33189/250000)⟩, ⟨168, true, (132321/1000000)⟩, ⟨379, true, (166901/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [38, 7, 15], ⟨347, false, (27637/50000)⟩⟩, ⟨.polynomial 24, [17, 56, 7], ⟨138, true, (187093/500000)⟩⟩, ⟨.polynomial 39, [55, 14, 6], ⟨148, true, (371087/1000000)⟩⟩, ⟨.polynomial 25, [15, 18, 51], ⟨489, true, (348931/1000000)⟩⟩, ⟨.polynomial 26, [24, 46], ⟨247, true, (111717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [51, 62, 73, 29, 50, 42], ⟨378, false, (490167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 63, 74, 30, 73, 19, 56], ⟨179, true, (47323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [52, 62, 73, 78, 76, 27, 19], ⟨467, true, (137879/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (137879/1000000)⟩, ⟨179, true, (47323/500000)⟩, ⟨378, false, (490167/1000000)⟩, ⟨247, true, (111717/1000000)⟩, ⟨489, true, (348931/1000000)⟩, ⟨148, true, (371087/1000000)⟩, ⟨138, true, (187093/500000)⟩, ⟨347, false, (27637/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [53, 63, 74, 79, 8, 66, 4], ⟨469, true, (192689/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 64, 75, 80, 35, 34, 13], ⟨167, true, (144657/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [55, 65, 76, 81, 13, 17, 58], ⟨679, true, (109077/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [55, 64, 37, 80, 77, 63, 17], ⟨678, true, (1529/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 27, 14, 7, 85, 35, 79], ⟨17, true, (135263/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [52, 66, 38, 33, 71, 23], ⟨479, true, (54619/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [13, 6, 70, 74, 15, 38], ⟨36, true, (5897/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [14, 7, 71, 75, 29, 38, 2], ⟨16, true, (88129/500000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (88129/500000)⟩, ⟨36, true, (5897/62500)⟩, ⟨479, true, (54619/500000)⟩, ⟨17, true, (135263/1000000)⟩, ⟨678, true, (1529/15625)⟩, ⟨679, true, (109077/1000000)⟩, ⟨167, true, (144657/1000000)⟩, ⟨469, true, (192689/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [15, 8, 72, 76, 74, 23], ⟨369, true, (9053/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [55, 8, 0, 77, 56, 27], ⟨146, false, (613729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [56, 9, 1, 78, 56], ⟨469, false, (147653/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [57, 5, 26, 39, 57], ⟨347, false, (552321/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 73, 74, 70, 37], ⟨579, true, (127103/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 44, 5, 88], ⟨17, true, (15023/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [55, 70, 8, 34, 83, 20, 35], ⟨137, true, (113899/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 27, 34, 74, 44, 7, 89], ⟨67, true, (138257/1000000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (138257/1000000)⟩, ⟨137, true, (113899/500000)⟩, ⟨17, true, (15023/100000)⟩, ⟨579, true, (127103/1000000)⟩, ⟨347, false, (552321/1000000)⟩, ⟨469, false, (147653/250000)⟩, ⟨146, false, (613729/1000000)⟩, ⟨369, true, (9053/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨67, true, (138257/1000000)⟩, ⟨137, true, (113899/500000)⟩, ⟨17, true, (15023/100000)⟩, ⟨579, true, (127103/1000000)⟩, ⟨347, false, (552321/1000000)⟩, ⟨469, false, (147653/250000)⟩, ⟨369, true, (9053/62500)⟩, ⟨16, true, (88129/500000)⟩, ⟨36, true, (5897/62500)⟩, ⟨479, true, (54619/500000)⟩, ⟨678, true, (1529/15625)⟩, ⟨679, true, (109077/1000000)⟩, ⟨167, true, (144657/1000000)⟩, ⟨467, true, (137879/1000000)⟩, ⟨179, true, (47323/500000)⟩, ⟨378, false, (490167/1000000)⟩, ⟨148, true, (371087/1000000)⟩, ⟨79, true, (117951/1000000)⟩, ⟨689, true, (33189/250000)⟩, ⟨39, true, (40579/200000)⟩, ⟨46, true, (159081/1000000)⟩, ⟨149, true, (99117/1000000)⟩, ⟨578, true, (6557/62500)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 21, 27, 29, 32, 33, 34, 35, 52, 53, 55, 56, 57, 58, 59, 60, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [25, 38, 3, 22, 60, 59, 19], ⟨37, true, (258077/1000000)⟩⟩, ⟨.polynomial 40, [9, 21, 50], ⟨34, true, (346433/1000000)⟩⟩, ⟨.polynomial 41, [10, 57, 46], ⟨38, true, (8761/31250)⟩⟩, ⟨.polynomial 28, [61, 5, 45], ⟨14, true, (33623/100000)⟩⟩, ⟨.polynomial 29, [62, 21, 13], ⟨49, true, (320189/1000000)⟩⟩, ⟨.polynomial 30, [62, 5, 44], ⟨56, true, (324257/1000000)⟩⟩, ⟨.polynomial 31, [55, 51, 19], ⟨347, true, (323879/1000000)⟩⟩, ⟨.polynomial 0, [38, 0, 16], ⟨379, false, (395343/1000000)⟩⟩]
def state13 : List Endpoint := [⟨379, false, (395343/1000000)⟩, ⟨347, true, (323879/1000000)⟩, ⟨56, true, (324257/1000000)⟩, ⟨49, true, (320189/1000000)⟩, ⟨14, true, (33623/100000)⟩, ⟨38, true, (8761/31250)⟩, ⟨34, true, (346433/1000000)⟩, ⟨37, true, (258077/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [53, 52, 18], ⟨378, true, (17741/62500)⟩⟩, ⟨.polynomial 33, [53, 15, 27], ⟨389, true, (92651/250000)⟩⟩, ⟨.polynomial 35, [49, 13, 21], ⟨569, true, (16459/50000)⟩⟩, ⟨.polynomial 42, [10, 55, 8, 56, 26], ⟨36, true, (25539/250000)⟩⟩, ⟨.polynomial 2, [62, 57, 61, 13, 16], ⟨136, true, (38803/250000)⟩⟩, ⟨.polynomial 3, [6, 34, 60, 55, 45], ⟨479, true, (110261/1000000)⟩⟩, ⟨.polynomial 4, [75, 64, 10, 38, 47], ⟨13, true, (180663/1000000)⟩⟩, ⟨.polynomial 5, [0, 36, 71, 65, 50], ⟨139, true, (21899/200000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (21899/200000)⟩, ⟨13, true, (180663/1000000)⟩, ⟨479, true, (110261/1000000)⟩, ⟨136, true, (38803/250000)⟩, ⟨36, true, (25539/250000)⟩, ⟨569, true, (16459/50000)⟩, ⟨389, true, (92651/250000)⟩, ⟨378, true, (17741/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 6, [9, 54, 7, 2, 8], ⟨478, true, (38839/250000)⟩⟩, ⟨.polynomial 37, [63, 55, 8, 20, 9], ⟨578, true, (113137/1000000)⟩⟩, ⟨.polynomial 7, [65, 58, 2, 61, 48], ⟨149, true, (49619/500000)⟩⟩, ⟨.polynomial 43, [3, 57, 9, 33, 11], ⟨189, true, (1431/12500)⟩⟩, ⟨.polynomial 8, [70, 75, 36, 8, 68, 27, 49], ⟨46, true, (34447/200000)⟩⟩, ⟨.polynomial 11, [19, 72, 68, 82, 16, 45, 54], ⟨39, true, (42463/200000)⟩⟩, ⟨.polynomial 44, [60, 72, 2, 15, 36, 70, 53], ⟨178, true, (26657/200000)⟩⟩, ⟨.polynomial 12, [14, 4, 61, 73, 13, 65, 51], ⟨379, true, (168897/1000000)⟩⟩]
def state15 : List Endpoint := [⟨379, true, (168897/1000000)⟩, ⟨178, true, (26657/200000)⟩, ⟨39, true, (42463/200000)⟩, ⟨46, true, (34447/200000)⟩, ⟨189, true, (1431/12500)⟩, ⟨149, true, (49619/500000)⟩, ⟨578, true, (113137/1000000)⟩, ⟨478, true, (38839/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [47, 38, 13, 66, 67, 36, 29], ⟨157, true, (47579/500000)⟩⟩, ⟨.polynomial 13, [75, 80, 21, 69, 10, 66, 62], ⟨168, true, (5391/40000)⟩⟩, ⟨.polynomial 14, [73, 81, 21, 70, 4, 67, 63], ⟨689, true, (136513/1000000)⟩⟩, ⟨.polynomial 46, [25, 4, 23, 18, 12, 10, 59], ⟨78, true, (24199/125000)⟩⟩, ⟨.polynomial 16, [26, 42, 24, 4, 13, 14, 60], ⟨79, true, (4997/40000)⟩⟩, ⟨.polynomial 20, [17, 8, 78], ⟨34, true, (367391/1000000)⟩⟩, ⟨.polynomial 47, [18, 85, 74], ⟨38, true, (72039/250000)⟩⟩, ⟨.polynomial 21, [89, 2, 17], ⟨49, true, (164093/500000)⟩⟩]
def state16 : List Endpoint := [⟨49, true, (164093/500000)⟩, ⟨38, true, (72039/250000)⟩, ⟨34, true, (367391/1000000)⟩, ⟨79, true, (4997/40000)⟩, ⟨78, true, (24199/125000)⟩, ⟨689, true, (136513/1000000)⟩, ⟨168, true, (5391/40000)⟩, ⟨157, true, (47579/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 23, [63, 8, 18], ⟨347, false, (274651/500000)⟩⟩, ⟨.polynomial 24, [20, 77, 7], ⟨138, true, (382987/1000000)⟩⟩, ⟨.polynomial 39, [76, 17, 11], ⟨148, true, (381641/1000000)⟩⟩, ⟨.polynomial 25, [18, 21, 73], ⟨489, true, (358617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 80, 91, 24, 94, 29, 19], ⟨467, true, (14169/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [73, 81, 92, 25, 5, 84, 1], ⟨469, true, (393119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 82, 93, 26, 40, 39, 15], ⟨167, true, (37853/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [75, 83, 94, 27, 10, 15, 77], ⟨679, true, (13817/125000)⟩⟩]
def state17 : List Endpoint := [⟨679, true, (13817/125000)⟩, ⟨167, true, (37853/250000)⟩, ⟨469, true, (393119/1000000)⟩, ⟨467, true, (14169/100000)⟩, ⟨489, true, (358617/1000000)⟩, ⟨148, true, (381641/1000000)⟩, ⟨138, true, (382987/1000000)⟩, ⟨347, false, (274651/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨679, true, (13817/125000)⟩, ⟨167, true, (37853/250000)⟩, ⟨469, true, (393119/1000000)⟩, ⟨467, true, (14169/100000)⟩, ⟨148, true, (381641/1000000)⟩, ⟨138, true, (382987/1000000)⟩, ⟨347, false, (274651/500000)⟩, ⟨38, true, (72039/250000)⟩, ⟨34, true, (367391/1000000)⟩, ⟨79, true, (4997/40000)⟩, ⟨78, true, (24199/125000)⟩, ⟨689, true, (136513/1000000)⟩, ⟨168, true, (5391/40000)⟩, ⟨157, true, (47579/500000)⟩, ⟨379, true, (168897/1000000)⟩, ⟨178, true, (26657/200000)⟩, ⟨39, true, (42463/200000)⟩, ⟨46, true, (34447/200000)⟩, ⟨189, true, (1431/12500)⟩, ⟨149, true, (49619/500000)⟩, ⟨578, true, (113137/1000000)⟩, ⟨478, true, (38839/250000)⟩, ⟨139, true, (21899/200000)⟩, ⟨13, true, (180663/1000000)⟩, ⟨569, true, (16459/50000)⟩, ⟨347, true, (323879/1000000)⟩, ⟨56, true, (324257/1000000)⟩, ⟨14, true, (33623/100000)⟩, ⟨37, true, (258077/1000000)⟩, ⟨137, true, (113899/500000)⟩, ⟨17, true, (15023/100000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 34, 36, 39, 41, 42, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [43, 50, 30, 66, 63, 49, 12], ⟨678, true, (98159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [43, 21, 11, 66, 65, 49, 19], ⟨179, true, (95279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [42, 52, 31, 27, 57, 21], ⟨479, true, (55153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [9, 6, 56, 60, 11, 31], ⟨36, true, (21179/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 7, 57, 61, 27, 31, 34], ⟨16, true, (18957/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 8, 58, 62, 60, 19], ⟨369, true, (146093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [45, 8, 0, 63, 46, 25], ⟨146, false, (612399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [46, 9, 1, 64, 46], ⟨469, false, (589367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨469, false, (589367/1000000)⟩, ⟨146, false, (612399/1000000)⟩, ⟨369, true, (146093/1000000)⟩, ⟨16, true, (18957/100000)⟩, ⟨36, true, (21179/200000)⟩, ⟨479, true, (55153/500000)⟩, ⟨179, true, (95279/1000000)⟩, ⟨678, true, (98159/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [47, 5, 22, 33, 47], ⟨347, false, (549257/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 59, 60, 57, 33], ⟨579, true, (64433/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 37, 5, 74], ⟨17, true, (156691/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [46, 57, 8, 32, 69, 16, 33], ⟨137, true, (230281/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 27, 32, 25, 38, 7, 75], ⟨67, true, (35863/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [46, 59, 3, 33, 80, 20, 29], ⟨37, true, (133193/500000)⟩⟩, ⟨.polynomial 40, [10, 31, 71], ⟨34, true, (37113/100000)⟩⟩, ⟨.polynomial 28, [81, 4, 65], ⟨14, true, (342691/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (342691/1000000)⟩, ⟨34, true, (37113/100000)⟩, ⟨37, true, (133193/500000)⟩, ⟨67, true, (35863/250000)⟩, ⟨137, true, (230281/1000000)⟩, ⟨17, true, (156691/1000000)⟩, ⟨579, true, (64433/500000)⟩, ⟨347, false, (549257/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [82, 25, 13], ⟨49, true, (328231/1000000)⟩⟩, ⟨.polynomial 30, [82, 4, 64], ⟨56, true, (82363/250000)⟩⟩, ⟨.polynomial 31, [75, 71, 21], ⟨347, true, (32769/100000)⟩⟩, ⟨.polynomial 0, [58, 0, 16], ⟨379, false, (6101/15625)⟩⟩, ⟨.polynomial 32, [73, 72, 19], ⟨378, true, (284159/1000000)⟩⟩, ⟨.polynomial 33, [73, 15, 32], ⟨389, true, (187803/500000)⟩⟩, ⟨.polynomial 35, [69, 12, 22], ⟨569, true, (166201/500000)⟩⟩, ⟨.polynomial 48, [8, 76, 9, 80, 14], ⟨36, true, (107943/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (107943/1000000)⟩, ⟨569, true, (166201/500000)⟩, ⟨389, true, (187803/500000)⟩, ⟨378, true, (284159/1000000)⟩, ⟨379, false, (6101/15625)⟩, ⟨347, true, (32769/100000)⟩, ⟨56, true, (82363/250000)⟩, ⟨49, true, (328231/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨36, true, (107943/1000000)⟩, ⟨569, true, (166201/500000)⟩, ⟨389, true, (187803/500000)⟩, ⟨378, true, (284159/1000000)⟩, ⟨379, false, (6101/15625)⟩, ⟨347, true, (32769/100000)⟩, ⟨56, true, (82363/250000)⟩, ⟨49, true, (328231/1000000)⟩, ⟨14, true, (342691/1000000)⟩, ⟨34, true, (37113/100000)⟩, ⟨37, true, (133193/500000)⟩, ⟨137, true, (230281/1000000)⟩, ⟨17, true, (156691/1000000)⟩, ⟨579, true, (64433/500000)⟩, ⟨347, false, (549257/1000000)⟩, ⟨469, false, (589367/1000000)⟩, ⟨16, true, (18957/100000)⟩, ⟨179, true, (95279/1000000)⟩, ⟨167, true, (37853/250000)⟩, ⟨148, true, (381641/1000000)⟩, ⟨149, true, (49619/500000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 22, 25, 28, 43, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 2, [48, 43, 47, 11, 14], ⟨136, true, (78249/500000)⟩⟩, ⟨.polynomial 3, [6, 21, 46, 41, 31], ⟨479, true, (55369/500000)⟩⟩, ⟨.polynomial 4, [60, 50, 10, 24, 33], ⟨13, true, (182719/1000000)⟩⟩, ⟨.polynomial 5, [0, 23, 57, 51, 36], ⟨139, true, (21959/200000)⟩⟩, ⟨.polynomial 6, [9, 40, 7, 2, 8], ⟨478, true, (158637/1000000)⟩⟩, ⟨.polynomial 37, [49, 41, 8, 18, 9], ⟨578, true, (28983/250000)⟩⟩, ⟨.polynomial 7, [51, 44, 2, 47, 34], ⟨149, true, (3971/40000)⟩⟩, ⟨.polynomial 43, [3, 43, 9, 24, 11], ⟨189, true, (29451/250000)⟩⟩]
def state21 : List Endpoint := [⟨189, true, (29451/250000)⟩, ⟨149, true, (3971/40000)⟩, ⟨578, true, (28983/250000)⟩, ⟨478, true, (158637/1000000)⟩, ⟨139, true, (21959/200000)⟩, ⟨13, true, (182719/1000000)⟩, ⟨479, true, (55369/500000)⟩, ⟨136, true, (78249/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 8, [56, 61, 27, 8, 54, 24, 35], ⟨46, true, (178793/1000000)⟩⟩, ⟨.polynomial 11, [18, 58, 54, 67, 16, 31, 40], ⟨39, true, (43499/200000)⟩⟩, ⟨.polynomial 44, [46, 58, 2, 15, 27, 56, 39], ⟨178, true, (67599/500000)⟩⟩, ⟨.polynomial 12, [14, 4, 47, 59, 13, 51, 37], ⟨379, true, (5299/31250)⟩⟩, ⟨.polynomial 45, [33, 29, 13, 52, 53, 30, 27], ⟨157, true, (97071/1000000)⟩⟩, ⟨.polynomial 13, [61, 66, 21, 55, 10, 52, 48], ⟨168, true, (135723/1000000)⟩⟩, ⟨.polynomial 14, [59, 67, 21, 56, 4, 53, 49], ⟨689, true, (27597/200000)⟩⟩, ⟨.polynomial 46, [24, 4, 23, 18, 12, 10, 45], ⟨78, true, (25177/125000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (25177/125000)⟩, ⟨689, true, (27597/200000)⟩, ⟨168, true, (135723/1000000)⟩, ⟨157, true, (97071/1000000)⟩, ⟨379, true, (5299/31250)⟩, ⟨178, true, (67599/500000)⟩, ⟨39, true, (43499/200000)⟩, ⟨46, true, (178793/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 16, [25, 33, 24, 4, 13, 14, 46], ⟨79, true, (64863/500000)⟩⟩, ⟨.polynomial 20, [17, 8, 64], ⟨34, true, (47467/125000)⟩⟩, ⟨.polynomial 47, [18, 71, 60], ⟨38, true, (293943/1000000)⟩⟩, ⟨.polynomial 21, [75, 2, 17], ⟨49, true, (41683/125000)⟩⟩, ⟨.polynomial 23, [49, 8, 18], ⟨347, false, (274077/500000)⟩⟩, ⟨.polynomial 24, [20, 63, 7], ⟨138, true, (385221/1000000)⟩⟩, ⟨.polynomial 39, [62, 17, 11], ⟨148, true, (77367/200000)⟩⟩, ⟨.polynomial 25, [18, 21, 59], ⟨489, true, (2899/8000)⟩⟩]
def state23 : List Endpoint := [⟨489, true, (2899/8000)⟩, ⟨148, true, (77367/200000)⟩, ⟨138, true, (385221/1000000)⟩, ⟨347, false, (274077/500000)⟩, ⟨49, true, (41683/125000)⟩, ⟨38, true, (293943/1000000)⟩, ⟨34, true, (47467/125000)⟩, ⟨79, true, (64863/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 66, 77, 24, 80, 29, 19], ⟨467, true, (3589/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [59, 67, 78, 25, 5, 70, 1], ⟨469, true, (397559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 68, 79, 26, 38, 37, 15], ⟨167, true, (77079/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [61, 69, 80, 27, 10, 15, 63], ⟨679, true, (55713/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [61, 68, 40, 84, 81, 67, 14], ⟨678, true, (24569/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 23, 13, 84, 83, 67, 21], ⟨179, true, (95631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [60, 70, 41, 35, 75, 23], ⟨479, true, (110751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [10, 6, 74, 78, 13, 41], ⟨36, true, (109621/1000000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (109621/1000000)⟩, ⟨479, true, (110751/1000000)⟩, ⟨179, true, (95631/1000000)⟩, ⟨678, true, (24569/250000)⟩, ⟨679, true, (55713/500000)⟩, ⟨167, true, (77079/500000)⟩, ⟨469, true, (397559/1000000)⟩, ⟨467, true, (3589/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [11, 7, 75, 79, 29, 40, 44], ⟨16, true, (24383/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [12, 8, 76, 80, 78, 21], ⟨369, true, (146513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [63, 8, 0, 81, 64, 27], ⟨146, false, (12239/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [64, 9, 1, 82, 64], ⟨469, false, (588947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [65, 5, 24, 41, 65], ⟨347, false, (548141/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 77, 78, 75, 38], ⟨579, true, (64691/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 46, 5, 92], ⟨17, true, (159433/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [64, 75, 8, 34, 87, 17, 35], ⟨137, true, (231021/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (231021/1000000)⟩, ⟨17, true, (159433/1000000)⟩, ⟨579, true, (64691/500000)⟩, ⟨347, false, (548141/1000000)⟩, ⟨469, false, (588947/1000000)⟩, ⟨146, false, (12239/20000)⟩, ⟨369, true, (146513/1000000)⟩, ⟨16, true, (24383/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨137, true, (231021/1000000)⟩, ⟨17, true, (159433/1000000)⟩, ⟨579, true, (64691/500000)⟩, ⟨347, false, (548141/1000000)⟩, ⟨469, false, (588947/1000000)⟩, ⟨369, true, (146513/1000000)⟩, ⟨16, true, (24383/125000)⟩, ⟨36, true, (109621/1000000)⟩, ⟨479, true, (110751/1000000)⟩, ⟨179, true, (95631/1000000)⟩, ⟨678, true, (24569/250000)⟩, ⟨679, true, (55713/500000)⟩, ⟨167, true, (77079/500000)⟩, ⟨467, true, (3589/25000)⟩, ⟨148, true, (77367/200000)⟩, ⟨38, true, (293943/1000000)⟩, ⟨79, true, (64863/500000)⟩, ⟨689, true, (27597/200000)⟩, ⟨157, true, (97071/1000000)⟩, ⟨178, true, (67599/500000)⟩, ⟨39, true, (43499/200000)⟩, ⟨46, true, (178793/1000000)⟩, ⟨149, true, (3971/40000)⟩, ⟨578, true, (28983/250000)⟩, ⟨56, true, (82363/250000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 23, 25, 27, 29, 30, 31, 33, 34, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [28, 19, 23, 18, 24, 6, 57], ⟨67, true, (36483/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [28, 41, 3, 24, 62, 16, 21], ⟨37, true, (54209/200000)⟩⟩, ⟨.polynomial 40, [9, 23, 53], ⟨34, true, (190707/500000)⟩⟩, ⟨.polynomial 28, [63, 4, 47], ⟨14, true, (345433/1000000)⟩⟩, ⟨.polynomial 29, [64, 20, 12], ⟨49, true, (333477/1000000)⟩⟩, ⟨.polynomial 30, [64, 4, 46], ⟨56, true, (82983/250000)⟩⟩, ⟨.polynomial 31, [57, 53, 19], ⟨347, true, (8239/25000)⟩⟩, ⟨.polynomial 0, [40, 0, 15], ⟨379, false, (388149/1000000)⟩⟩]
def state26 : List Endpoint := [⟨379, false, (388149/1000000)⟩, ⟨347, true, (8239/25000)⟩, ⟨56, true, (82983/250000)⟩, ⟨49, true, (333477/1000000)⟩, ⟨14, true, (345433/1000000)⟩, ⟨34, true, (190707/500000)⟩, ⟨37, true, (54209/200000)⟩, ⟨67, true, (36483/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [55, 54, 18], ⟨378, true, (71069/250000)⟩⟩, ⟨.polynomial 33, [55, 14, 26], ⟨389, true, (188749/500000)⟩⟩, ⟨.polynomial 35, [51, 12, 21], ⟨569, true, (20863/62500)⟩⟩, ⟨.polynomial 48, [8, 58, 9, 62, 14], ⟨36, true, (110699/1000000)⟩⟩, ⟨.polynomial 2, [64, 59, 63, 12, 15], ⟨136, true, (156943/1000000)⟩⟩, ⟨.polynomial 3, [6, 35, 62, 57, 47], ⟨479, true, (110963/1000000)⟩⟩, ⟨.polynomial 4, [76, 66, 10, 40, 49], ⟨13, true, (22949/125000)⟩⟩, ⟨.polynomial 5, [0, 37, 73, 67, 52], ⟨139, true, (109919/1000000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (109919/1000000)⟩, ⟨13, true, (22949/125000)⟩, ⟨479, true, (110963/1000000)⟩, ⟨136, true, (156943/1000000)⟩, ⟨36, true, (110699/1000000)⟩, ⟨569, true, (20863/62500)⟩, ⟨389, true, (188749/500000)⟩, ⟨378, true, (71069/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [9, 56, 7, 2, 8], ⟨478, true, (16023/100000)⟩⟩, ⟨.polynomial 37, [65, 57, 8, 19, 9], ⟨578, true, (1463/12500)⟩⟩, ⟨.polynomial 7, [67, 60, 2, 63, 50], ⟨149, true, (9929/100000)⟩⟩, ⟨.polynomial 43, [3, 59, 9, 28, 11], ⟨189, true, (119343/1000000)⟩⟩, ⟨.polynomial 8, [72, 77, 34, 8, 70, 26, 51], ⟨46, true, (181891/1000000)⟩⟩, ⟨.polynomial 11, [18, 74, 70, 83, 16, 47, 56], ⟨39, true, (6883/31250)⟩⟩, ⟨.polynomial 44, [62, 74, 2, 15, 31, 72, 55], ⟨178, true, (27223/200000)⟩⟩, ⟨.polynomial 12, [14, 4, 63, 75, 13, 67, 53], ⟨379, true, (169823/1000000)⟩⟩]
def state28 : List Endpoint := [⟨379, true, (169823/1000000)⟩, ⟨178, true, (27223/200000)⟩, ⟨39, true, (6883/31250)⟩, ⟨46, true, (181891/1000000)⟩, ⟨189, true, (119343/1000000)⟩, ⟨149, true, (9929/100000)⟩, ⟨578, true, (1463/12500)⟩, ⟨478, true, (16023/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 45, [49, 33, 13, 68, 69, 36, 28], ⟨157, true, (6117/62500)⟩⟩, ⟨.polynomial 13, [77, 82, 21, 71, 10, 68, 64], ⟨168, true, (68063/500000)⟩⟩, ⟨.polynomial 14, [75, 83, 21, 72, 4, 69, 65], ⟨689, true, (34719/250000)⟩⟩, ⟨.polynomial 46, [24, 4, 23, 18, 12, 10, 61], ⟨78, true, (204829/1000000)⟩⟩, ⟨.polynomial 16, [25, 37, 24, 4, 13, 14, 62], ⟨79, true, (26357/200000)⟩⟩, ⟨.polynomial 20, [17, 8, 80], ⟨34, true, (38559/100000)⟩⟩, ⟨.polynomial 47, [18, 87, 76], ⟨38, true, (296699/1000000)⟩⟩, ⟨.polynomial 21, [91, 2, 17], ⟨49, true, (83937/250000)⟩⟩]
def state29 : List Endpoint := [⟨49, true, (83937/250000)⟩, ⟨38, true, (296699/1000000)⟩, ⟨34, true, (38559/100000)⟩, ⟨79, true, (26357/200000)⟩, ⟨78, true, (204829/1000000)⟩, ⟨689, true, (34719/250000)⟩, ⟨168, true, (68063/500000)⟩, ⟨157, true, (6117/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 23, [65, 8, 18], ⟨347, false, (273837/500000)⟩⟩, ⟨.polynomial 24, [20, 79, 7], ⟨138, true, (386069/1000000)⟩⟩, ⟨.polynomial 39, [78, 17, 11], ⟨148, true, (77869/200000)⟩⟩, ⟨.polynomial 25, [18, 21, 75], ⟨489, true, (364193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 82, 93, 24, 96, 29, 19], ⟨467, true, (144489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 83, 94, 25, 5, 86, 1], ⟨469, true, (399521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 84, 95, 26, 39, 38, 15], ⟨167, true, (155343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [77, 85, 96, 27, 10, 15, 79], ⟨679, true, (55901/500000)⟩⟩]
def state30 : List Endpoint := [⟨679, true, (55901/500000)⟩, ⟨167, true, (155343/1000000)⟩, ⟨469, true, (399521/1000000)⟩, ⟨467, true, (144489/1000000)⟩, ⟨489, true, (364193/1000000)⟩, ⟨148, true, (77869/200000)⟩, ⟨138, true, (386069/1000000)⟩, ⟨347, false, (273837/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨679, true, (55901/500000)⟩, ⟨167, true, (155343/1000000)⟩, ⟨469, true, (399521/1000000)⟩, ⟨467, true, (144489/1000000)⟩, ⟨148, true, (77869/200000)⟩, ⟨138, true, (386069/1000000)⟩, ⟨347, false, (273837/500000)⟩, ⟨38, true, (296699/1000000)⟩, ⟨34, true, (38559/100000)⟩, ⟨79, true, (26357/200000)⟩, ⟨78, true, (204829/1000000)⟩, ⟨689, true, (34719/250000)⟩, ⟨168, true, (68063/500000)⟩, ⟨157, true, (6117/62500)⟩, ⟨379, true, (169823/1000000)⟩, ⟨178, true, (27223/200000)⟩, ⟨39, true, (6883/31250)⟩, ⟨46, true, (181891/1000000)⟩, ⟨189, true, (119343/1000000)⟩, ⟨149, true, (9929/100000)⟩, ⟨578, true, (1463/12500)⟩, ⟨478, true, (16023/100000)⟩, ⟨139, true, (109919/1000000)⟩, ⟨13, true, (22949/125000)⟩, ⟨569, true, (20863/62500)⟩, ⟨347, true, (8239/25000)⟩, ⟨56, true, (82983/250000)⟩, ⟨14, true, (345433/1000000)⟩, ⟨37, true, (54209/200000)⟩, ⟨137, true, (231021/1000000)⟩, ⟨17, true, (159433/1000000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 34, 36, 38, 40, 41, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [43, 50, 30, 66, 63, 49, 12], ⟨678, true, (49163/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [43, 21, 11, 66, 65, 49, 19], ⟨179, true, (19159/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [42, 52, 31, 27, 57, 21], ⟨479, true, (110969/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [9, 6, 56, 60, 11, 31], ⟨36, true, (55751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 7, 57, 61, 27, 31, 34], ⟨16, true, (197391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 8, 58, 62, 60, 19], ⟨369, true, (36671/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [45, 8, 0, 63, 46, 25], ⟨146, false, (76471/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [46, 9, 1, 64, 46], ⟨469, false, (73597/125000)⟩⟩]
def state31 : List Endpoint := [⟨469, false, (73597/125000)⟩, ⟨146, false, (76471/125000)⟩, ⟨369, true, (36671/250000)⟩, ⟨16, true, (197391/1000000)⟩, ⟨36, true, (55751/500000)⟩, ⟨479, true, (110969/1000000)⟩, ⟨179, true, (19159/200000)⟩, ⟨678, true, (49163/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [47, 5, 22, 33, 47], ⟨347, false, (136917/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 59, 60, 57, 33], ⟨579, true, (129607/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 37, 5, 74], ⟨17, true, (160609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [46, 57, 8, 32, 69, 16, 33], ⟨137, true, (23133/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 27, 32, 25, 38, 7, 75], ⟨67, true, (147067/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [46, 59, 3, 33, 80, 20, 29], ⟨37, true, (136731/500000)⟩⟩, ⟨.polynomial 40, [10, 31, 71], ⟨34, true, (386393/1000000)⟩⟩, ⟨.polynomial 28, [81, 4, 65], ⟨14, true, (346609/1000000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (346609/1000000)⟩, ⟨34, true, (386393/1000000)⟩, ⟨37, true, (136731/500000)⟩, ⟨67, true, (147067/1000000)⟩, ⟨137, true, (23133/100000)⟩, ⟨17, true, (160609/1000000)⟩, ⟨579, true, (129607/1000000)⟩, ⟨347, false, (136917/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [82, 25, 13], ⟨49, true, (167877/500000)⟩⟩, ⟨.polynomial 30, [82, 4, 64], ⟨56, true, (333067/1000000)⟩⟩, ⟨.polynomial 31, [75, 71, 21], ⟨347, true, (330489/1000000)⟩⟩, ⟨.polynomial 0, [58, 0, 16], ⟨379, false, (193501/500000)⟩⟩, ⟨.polynomial 32, [73, 72, 19], ⟨378, true, (142163/500000)⟩⟩, ⟨.polynomial 33, [73, 15, 32], ⟨389, true, (1183/3125)⟩⟩, ⟨.polynomial 35, [69, 12, 22], ⟨569, true, (334409/1000000)⟩⟩, ⟨.polynomial 48, [8, 76, 9, 80, 14], ⟨36, true, (2241/20000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (2241/20000)⟩, ⟨569, true, (334409/1000000)⟩, ⟨389, true, (1183/3125)⟩, ⟨378, true, (142163/500000)⟩, ⟨379, false, (193501/500000)⟩, ⟨347, true, (330489/1000000)⟩, ⟨56, true, (333067/1000000)⟩, ⟨49, true, (167877/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨36, true, (2241/20000)⟩, ⟨569, true, (334409/1000000)⟩, ⟨389, true, (1183/3125)⟩, ⟨378, true, (142163/500000)⟩, ⟨379, false, (193501/500000)⟩, ⟨347, true, (330489/1000000)⟩, ⟨56, true, (333067/1000000)⟩, ⟨49, true, (167877/500000)⟩, ⟨14, true, (346609/1000000)⟩, ⟨34, true, (386393/1000000)⟩, ⟨37, true, (136731/500000)⟩, ⟨137, true, (23133/100000)⟩, ⟨17, true, (160609/1000000)⟩, ⟨579, true, (129607/1000000)⟩, ⟨347, false, (136917/250000)⟩, ⟨469, false, (73597/125000)⟩, ⟨16, true, (197391/1000000)⟩, ⟨179, true, (19159/200000)⟩, ⟨167, true, (155343/1000000)⟩, ⟨148, true, (77869/200000)⟩, ⟨149, true, (9929/100000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 22, 25, 28, 43, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 2, [48, 43, 47, 11, 14], ⟨136, true, (157131/1000000)⟩⟩, ⟨.polynomial 3, [6, 21, 46, 41, 31], ⟨479, true, (55537/500000)⟩⟩, ⟨.polynomial 4, [60, 50, 10, 24, 33], ⟨13, true, (91983/500000)⟩⟩, ⟨.polynomial 5, [0, 23, 57, 51, 36], ⟨139, true, (27493/250000)⟩⟩, ⟨.polynomial 6, [9, 40, 7, 2, 8], ⟨478, true, (2516/15625)⟩⟩, ⟨.polynomial 37, [49, 41, 8, 18, 9], ⟨578, true, (117569/1000000)⟩⟩, ⟨.polynomial 7, [51, 44, 2, 47, 34], ⟨149, true, (3103/31250)⟩⟩, ⟨.polynomial 43, [3, 43, 9, 24, 11], ⟨189, true, (30033/250000)⟩⟩]
def state34 : List Endpoint := [⟨189, true, (30033/250000)⟩, ⟨149, true, (3103/31250)⟩, ⟨578, true, (117569/1000000)⟩, ⟨478, true, (2516/15625)⟩, ⟨139, true, (27493/250000)⟩, ⟨13, true, (91983/500000)⟩, ⟨479, true, (55537/500000)⟩, ⟨136, true, (157131/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 8, [56, 61, 27, 8, 54, 24, 35], ⟨46, true, (18337/100000)⟩⟩, ⟨.polynomial 11, [18, 58, 54, 67, 16, 31, 40], ⟨39, true, (221509/1000000)⟩⟩, ⟨.polynomial 44, [46, 58, 2, 15, 27, 56, 39], ⟨178, true, (68291/500000)⟩⟩, ⟨.polynomial 12, [14, 4, 47, 59, 13, 51, 37], ⟨379, true, (169963/1000000)⟩⟩, ⟨.polynomial 45, [33, 29, 13, 52, 53, 30, 27], ⟨157, true, (98219/1000000)⟩⟩, ⟨.polynomial 13, [61, 66, 21, 55, 10, 52, 48], ⟨168, true, (68149/500000)⟩⟩, ⟨.polynomial 14, [59, 67, 21, 56, 4, 53, 49], ⟨689, true, (139269/1000000)⟩⟩, ⟨.polynomial 46, [24, 4, 23, 18, 12, 10, 45], ⟨78, true, (51611/250000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (51611/250000)⟩, ⟨689, true, (139269/1000000)⟩, ⟨168, true, (68149/500000)⟩, ⟨157, true, (98219/1000000)⟩, ⟨379, true, (169963/1000000)⟩, ⟨178, true, (68291/500000)⟩, ⟨39, true, (221509/1000000)⟩, ⟨46, true, (18337/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 16, [25, 33, 24, 4, 13, 14, 46], ⟨79, true, (26551/200000)⟩⟩, ⟨.polynomial 20, [17, 8, 64], ⟨34, true, (19421/50000)⟩⟩, ⟨.polynomial 47, [18, 71, 60], ⟨38, true, (5961/20000)⟩⟩, ⟨.polynomial 21, [75, 2, 17], ⟨49, true, (336829/1000000)⟩⟩, ⟨.polynomial 23, [49, 8, 18], ⟨347, false, (547423/1000000)⟩⟩, ⟨.polynomial 24, [20, 63, 7], ⟨138, true, (386429/1000000)⟩⟩, ⟨.polynomial 39, [62, 17, 11], ⟨148, true, (195303/500000)⟩⟩, ⟨.polynomial 25, [18, 21, 59], ⟨489, true, (182549/500000)⟩⟩]
def state36 : List Endpoint := [⟨489, true, (182549/500000)⟩, ⟨148, true, (195303/500000)⟩, ⟨138, true, (386429/1000000)⟩, ⟨347, false, (547423/1000000)⟩, ⟨49, true, (336829/1000000)⟩, ⟨38, true, (5961/20000)⟩, ⟨34, true, (19421/50000)⟩, ⟨79, true, (26551/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 66, 77, 24, 80, 29, 19], ⟨467, true, (28991/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [59, 67, 78, 25, 5, 70, 1], ⟨469, true, (400459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 68, 79, 26, 38, 37, 15], ⟨167, true, (155899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [61, 69, 80, 27, 10, 15, 63], ⟨679, true, (111983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [61, 68, 40, 84, 81, 67, 14], ⟨678, true, (98347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 23, 13, 84, 83, 67, 21], ⟨179, true, (47939/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [60, 70, 41, 35, 75, 23], ⟨479, true, (27769/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [10, 6, 74, 78, 13, 41], ⟨36, true, (22489/200000)⟩⟩]
def state37 : List Endpoint := [⟨36, true, (22489/200000)⟩, ⟨479, true, (27769/250000)⟩, ⟨179, true, (47939/500000)⟩, ⟨678, true, (98347/1000000)⟩, ⟨679, true, (111983/1000000)⟩, ⟨167, true, (155899/1000000)⟩, ⟨469, true, (400459/1000000)⟩, ⟨467, true, (28991/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [11, 7, 75, 79, 29, 40, 44], ⟨16, true, (24799/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [12, 8, 76, 80, 78, 21], ⟨369, true, (18347/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [63, 8, 0, 81, 64, 27], ⟨146, false, (61167/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [64, 9, 1, 82, 64], ⟨469, false, (147171/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [65, 5, 24, 41, 65], ⟨347, false, (547421/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 77, 78, 75, 38], ⟨579, true, (16213/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 46, 5, 92], ⟨17, true, (20141/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [64, 75, 8, 34, 87, 17, 35], ⟨137, true, (115733/500000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (115733/500000)⟩, ⟨17, true, (20141/125000)⟩, ⟨579, true, (16213/125000)⟩, ⟨347, false, (547421/1000000)⟩, ⟨469, false, (147171/250000)⟩, ⟨146, false, (61167/100000)⟩, ⟨369, true, (18347/125000)⟩, ⟨16, true, (24799/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨137, true, (115733/500000)⟩, ⟨17, true, (20141/125000)⟩, ⟨579, true, (16213/125000)⟩, ⟨347, false, (547421/1000000)⟩, ⟨469, false, (147171/250000)⟩, ⟨369, true, (18347/125000)⟩, ⟨16, true, (24799/125000)⟩, ⟨36, true, (22489/200000)⟩, ⟨479, true, (27769/250000)⟩, ⟨179, true, (47939/500000)⟩, ⟨678, true, (98347/1000000)⟩, ⟨679, true, (111983/1000000)⟩, ⟨167, true, (155899/1000000)⟩, ⟨467, true, (28991/200000)⟩, ⟨148, true, (195303/500000)⟩, ⟨38, true, (5961/20000)⟩, ⟨79, true, (26551/200000)⟩, ⟨689, true, (139269/1000000)⟩, ⟨157, true, (98219/1000000)⟩, ⟨178, true, (68291/500000)⟩, ⟨39, true, (221509/1000000)⟩, ⟨46, true, (18337/100000)⟩, ⟨149, true, (3103/31250)⟩, ⟨578, true, (117569/1000000)⟩, ⟨56, true, (333067/1000000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 23, 25, 27, 29, 30, 31, 33, 34, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [28, 19, 23, 18, 24, 6, 57], ⟨67, true, (147599/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [28, 41, 3, 24, 62, 16, 21], ⟨37, true, (274577/1000000)⟩⟩, ⟨.polynomial 40, [9, 23, 53], ⟨34, true, (77763/200000)⟩⟩, ⟨.polynomial 28, [63, 4, 47], ⟨14, true, (43391/125000)⟩⟩, ⟨.polynomial 29, [64, 20, 12], ⟨49, true, (336831/1000000)⟩⟩, ⟨.polynomial 30, [64, 4, 46], ⟨56, true, (333599/1000000)⟩⟩, ⟨.polynomial 31, [57, 53, 19], ⟨347, true, (66191/200000)⟩⟩, ⟨.polynomial 0, [40, 0, 15], ⟨379, false, (386429/1000000)⟩⟩]
def state39 : List Endpoint := [⟨379, false, (386429/1000000)⟩, ⟨347, true, (66191/200000)⟩, ⟨56, true, (333599/1000000)⟩, ⟨49, true, (336831/1000000)⟩, ⟨14, true, (43391/125000)⟩, ⟨34, true, (77763/200000)⟩, ⟨37, true, (274577/1000000)⟩, ⟨67, true, (147599/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 32, [55, 54, 18], ⟨378, true, (284347/1000000)⟩⟩, ⟨.polynomial 33, [55, 14, 26], ⟨389, true, (75809/200000)⟩⟩, ⟨.polynomial 35, [51, 12, 21], ⟨569, true, (334687/1000000)⟩⟩, ⟨.polynomial 48, [8, 58, 9, 62, 14], ⟨36, true, (56351/500000)⟩⟩, ⟨.polynomial 2, [64, 59, 63, 12, 15], ⟨136, true, (6289/40000)⟩⟩, ⟨.polynomial 3, [6, 35, 62, 57, 47], ⟨479, true, (111129/1000000)⟩⟩, ⟨.polynomial 4, [76, 66, 10, 40, 49], ⟨13, true, (46033/250000)⟩⟩, ⟨.polynomial 5, [0, 37, 73, 67, 52], ⟨139, true, (21999/200000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (21999/200000)⟩, ⟨13, true, (46033/250000)⟩, ⟨479, true, (111129/1000000)⟩, ⟨136, true, (6289/40000)⟩, ⟨36, true, (56351/500000)⟩, ⟨569, true, (334687/1000000)⟩, ⟨389, true, (75809/200000)⟩, ⟨378, true, (284347/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 6, [9, 56, 7, 2, 8], ⟨478, true, (161421/1000000)⟩⟩, ⟨.polynomial 37, [65, 57, 8, 19, 9], ⟨578, true, (58911/500000)⟩⟩, ⟨.polynomial 7, [67, 60, 2, 63, 50], ⟨149, true, (99299/1000000)⟩⟩, ⟨.polynomial 43, [3, 59, 9, 28, 11], ⟨189, true, (120517/1000000)⟩⟩, ⟨.polynomial 8, [72, 77, 34, 8, 70, 26, 51], ⟨46, true, (184079/1000000)⟩⟩, ⟨.polynomial 11, [18, 74, 70, 83, 16, 47, 56], ⟨39, true, (222109/1000000)⟩⟩, ⟨.polynomial 44, [62, 74, 2, 15, 31, 72, 55], ⟨178, true, (136813/1000000)⟩⟩, ⟨.polynomial 12, [14, 4, 63, 75, 13, 67, 53], ⟨379, true, (170027/1000000)⟩⟩]
def state41 : List Endpoint := [⟨379, true, (170027/1000000)⟩, ⟨178, true, (136813/1000000)⟩, ⟨39, true, (222109/1000000)⟩, ⟨46, true, (184079/1000000)⟩, ⟨189, true, (120517/1000000)⟩, ⟨149, true, (99299/1000000)⟩, ⟨578, true, (58911/500000)⟩, ⟨478, true, (161421/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 45, [49, 33, 13, 68, 69, 36, 28], ⟨157, true, (6149/62500)⟩⟩, ⟨.polynomial 13, [77, 82, 21, 71, 10, 68, 64], ⟨168, true, (68187/500000)⟩⟩, ⟨.polynomial 14, [75, 83, 21, 72, 4, 69, 65], ⟨689, true, (27891/200000)⟩⟩, ⟨.polynomial 46, [24, 4, 23, 18, 12, 10, 61], ⟨78, true, (103607/500000)⟩⟩, ⟨.polynomial 16, [25, 37, 24, 4, 13, 14, 62], ⟨79, true, (26643/200000)⟩⟩, ⟨.polynomial 20, [17, 8, 80], ⟨34, true, (389781/1000000)⟩⟩, ⟨.polynomial 47, [18, 87, 76], ⟨38, true, (149351/500000)⟩⟩, ⟨.polynomial 21, [91, 2, 17], ⟨49, true, (5271/15625)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (5271/15625)⟩, ⟨38, true, (149351/500000)⟩, ⟨34, true, (389781/1000000)⟩, ⟨79, true, (26643/200000)⟩, ⟨78, true, (103607/500000)⟩, ⟨689, true, (27891/200000)⟩, ⟨168, true, (68187/500000)⟩, ⟨157, true, (6149/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 23, [65, 8, 18], ⟨347, false, (68413/125000)⟩⟩, ⟨.polynomial 24, [20, 79, 7], ⟨138, true, (386599/1000000)⟩⟩, ⟨.polynomial 39, [78, 17, 11], ⟨148, true, (195617/500000)⟩⟩, ⟨.polynomial 25, [18, 21, 75], ⟨489, true, (7311/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 82, 93, 24, 96, 29, 19], ⟨467, true, (72593/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 83, 94, 25, 5, 86, 1], ⟨469, true, (40091/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 84, 95, 26, 39, 38, 15], ⟨167, true, (78081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [77, 85, 96, 27, 10, 15, 79], ⟨679, true, (28017/250000)⟩⟩]
def state43 : List Endpoint := [⟨679, true, (28017/250000)⟩, ⟨167, true, (78081/500000)⟩, ⟨469, true, (40091/100000)⟩, ⟨467, true, (72593/500000)⟩, ⟨489, true, (7311/20000)⟩, ⟨148, true, (195617/500000)⟩, ⟨138, true, (386599/1000000)⟩, ⟨347, false, (68413/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨679, true, (28017/250000)⟩, ⟨167, true, (78081/500000)⟩, ⟨469, true, (40091/100000)⟩, ⟨467, true, (72593/500000)⟩, ⟨148, true, (195617/500000)⟩, ⟨138, true, (386599/1000000)⟩, ⟨347, false, (68413/125000)⟩, ⟨38, true, (149351/500000)⟩, ⟨34, true, (389781/1000000)⟩, ⟨79, true, (26643/200000)⟩, ⟨78, true, (103607/500000)⟩, ⟨689, true, (27891/200000)⟩, ⟨168, true, (68187/500000)⟩, ⟨157, true, (6149/62500)⟩, ⟨379, true, (170027/1000000)⟩, ⟨178, true, (136813/1000000)⟩, ⟨39, true, (222109/1000000)⟩, ⟨46, true, (184079/1000000)⟩, ⟨189, true, (120517/1000000)⟩, ⟨149, true, (99299/1000000)⟩, ⟨578, true, (58911/500000)⟩, ⟨478, true, (161421/1000000)⟩, ⟨139, true, (21999/200000)⟩, ⟨13, true, (46033/250000)⟩, ⟨569, true, (334687/1000000)⟩, ⟨347, true, (66191/200000)⟩, ⟨56, true, (333599/1000000)⟩, ⟨14, true, (43391/125000)⟩, ⟨37, true, (274577/1000000)⟩, ⟨137, true, (115733/500000)⟩, ⟨17, true, (20141/125000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 34, 36, 38, 40, 41, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [43, 50, 30, 66, 63, 49, 12], ⟨678, true, (98357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [43, 21, 11, 66, 65, 49, 19], ⟨179, true, (95919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [42, 52, 31, 27, 57, 21], ⟨479, true, (11113/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [9, 6, 56, 60, 11, 31], ⟨36, true, (11289/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 7, 57, 61, 27, 31, 34], ⟨16, true, (49709/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 8, 58, 62, 60, 19], ⟨369, true, (73409/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [45, 8, 0, 63, 46, 25], ⟨146, false, (4893/8000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [46, 9, 1, 64, 46], ⟨469, false, (294321/500000)⟩⟩]
def state44 : List Endpoint := [⟨469, false, (294321/500000)⟩, ⟨146, false, (4893/8000)⟩, ⟨369, true, (73409/500000)⟩, ⟨16, true, (49709/250000)⟩, ⟨36, true, (11289/100000)⟩, ⟨479, true, (11113/100000)⟩, ⟨179, true, (95919/1000000)⟩, ⟨678, true, (98357/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [47, 5, 22, 33, 47], ⟨347, false, (547303/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 59, 60, 57, 33], ⟨579, true, (129749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 37, 5, 74], ⟨17, true, (80681/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [46, 57, 8, 32, 69, 16, 33], ⟨137, true, (231531/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 27, 32, 25, 38, 7, 75], ⟨67, true, (147849/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [46, 59, 3, 33, 80, 20, 29], ⟨37, true, (34389/125000)⟩⟩, ⟨.polynomial 40, [10, 31, 71], ⟨34, true, (389969/1000000)⟩⟩, ⟨.polynomial 28, [81, 4, 65], ⟨14, true, (173681/500000)⟩⟩]
def state45 : List Endpoint := [⟨14, true, (173681/500000)⟩, ⟨34, true, (389969/1000000)⟩, ⟨37, true, (34389/125000)⟩, ⟨67, true, (147849/1000000)⟩, ⟨137, true, (231531/1000000)⟩, ⟨17, true, (80681/500000)⟩, ⟨579, true, (129749/1000000)⟩, ⟨347, false, (547303/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [82, 25, 13], ⟨49, true, (67469/200000)⟩⟩, ⟨.polynomial 30, [82, 4, 64], ⟨56, true, (333849/1000000)⟩⟩, ⟨.polynomial 31, [75, 71, 21], ⟨347, true, (165593/500000)⟩⟩, ⟨.polynomial 0, [58, 0, 16], ⟨379, false, (12067/31250)⟩⟩, ⟨.polynomial 32, [73, 72, 19], ⟨378, true, (284357/1000000)⟩⟩, ⟨.polynomial 33, [73, 15, 32], ⟨389, true, (379273/1000000)⟩⟩, ⟨.polynomial 35, [69, 12, 22], ⟨569, true, (334817/1000000)⟩⟩, ⟨.polynomial 48, [8, 76, 9, 80, 14], ⟨36, true, (113013/1000000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (113013/1000000)⟩, ⟨569, true, (334817/1000000)⟩, ⟨389, true, (379273/1000000)⟩, ⟨378, true, (284357/1000000)⟩, ⟨379, false, (12067/31250)⟩, ⟨347, true, (165593/500000)⟩, ⟨56, true, (333849/1000000)⟩, ⟨49, true, (67469/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨36, true, (113013/1000000)⟩, ⟨569, true, (334817/1000000)⟩, ⟨389, true, (379273/1000000)⟩, ⟨378, true, (284357/1000000)⟩, ⟨379, false, (12067/31250)⟩, ⟨347, true, (165593/500000)⟩, ⟨56, true, (333849/1000000)⟩, ⟨49, true, (67469/200000)⟩, ⟨14, true, (173681/500000)⟩, ⟨34, true, (389969/1000000)⟩, ⟨37, true, (34389/125000)⟩, ⟨137, true, (231531/1000000)⟩, ⟨17, true, (80681/500000)⟩, ⟨579, true, (129749/1000000)⟩, ⟨347, false, (547303/1000000)⟩, ⟨469, false, (294321/500000)⟩, ⟨16, true, (49709/250000)⟩, ⟨179, true, (95919/1000000)⟩, ⟨167, true, (78081/500000)⟩, ⟨148, true, (195617/500000)⟩, ⟨149, true, (99299/1000000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 19, 22, 25, 28, 43, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 2, [48, 43, 47, 11, 14], ⟨136, true, (15727/100000)⟩⟩, ⟨.polynomial 3, [6, 21, 46, 41, 31], ⟨479, true, (27789/250000)⟩⟩, ⟨.polynomial 4, [60, 50, 10, 24, 33], ⟨13, true, (92103/500000)⟩⟩, ⟨.polynomial 5, [0, 23, 57, 51, 36], ⟨139, true, (55003/500000)⟩⟩, ⟨.polynomial 6, [9, 40, 7, 2, 8], ⟨478, true, (161619/1000000)⟩⟩, ⟨.polynomial 37, [49, 41, 8, 18, 9], ⟨578, true, (23589/200000)⟩⟩, ⟨.polynomial 7, [51, 44, 2, 47, 34], ⟨149, true, (99301/1000000)⟩⟩, ⟨.polynomial 43, [3, 43, 9, 24, 11], ⟨189, true, (60353/500000)⟩⟩]
def state47 : List Endpoint := [⟨189, true, (60353/500000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨578, true, (23589/200000)⟩, ⟨478, true, (161619/1000000)⟩, ⟨139, true, (55003/500000)⟩, ⟨13, true, (92103/500000)⟩, ⟨479, true, (27789/250000)⟩, ⟨136, true, (15727/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 8, [56, 61, 27, 8, 54, 24, 35], ⟨46, true, (184417/1000000)⟩⟩, ⟨.polynomial 11, [18, 58, 54, 67, 16, 31, 40], ⟨39, true, (44479/200000)⟩⟩, ⟨.polynomial 44, [46, 58, 2, 15, 27, 56, 39], ⟨178, true, (136927/1000000)⟩⟩, ⟨.polynomial 12, [14, 4, 47, 59, 13, 51, 37], ⟨379, true, (170057/1000000)⟩⟩, ⟨.polynomial 45, [33, 29, 13, 52, 53, 30, 27], ⟨157, true, (49231/500000)⟩⟩, ⟨.polynomial 13, [61, 66, 21, 55, 10, 52, 48], ⟨168, true, (136409/1000000)⟩⟩, ⟨.polynomial 14, [59, 67, 21, 56, 4, 53, 49], ⟨689, true, (17443/125000)⟩⟩, ⟨.polynomial 46, [24, 4, 23, 18, 12, 10, 45], ⟨78, true, (10379/50000)⟩⟩]
def state48 : List Endpoint := [⟨78, true, (10379/50000)⟩, ⟨689, true, (17443/125000)⟩, ⟨168, true, (136409/1000000)⟩, ⟨157, true, (49231/500000)⟩, ⟨379, true, (170057/1000000)⟩, ⟨178, true, (136927/1000000)⟩, ⟨39, true, (44479/200000)⟩, ⟨46, true, (184417/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 16, [25, 33, 24, 4, 13, 14, 46], ⟨79, true, (16679/125000)⟩⟩, ⟨.polynomial 20, [17, 8, 64], ⟨34, true, (39043/100000)⟩⟩, ⟨.polynomial 47, [18, 71, 60], ⟨38, true, (299013/1000000)⟩⟩, ⟨.polynomial 21, [75, 2, 17], ⟨49, true, (84397/250000)⟩⟩, ⟨.polynomial 23, [49, 8, 18], ⟨347, false, (547247/1000000)⟩⟩, ⟨.polynomial 24, [20, 63, 7], ⟨138, true, (386679/1000000)⟩⟩, ⟨.polynomial 39, [62, 17, 11], ⟨148, true, (195773/500000)⟩⟩, ⟨.polynomial 25, [18, 21, 59], ⟨489, true, (14631/40000)⟩⟩]
def state49 : List Endpoint := [⟨489, true, (14631/40000)⟩, ⟨148, true, (195773/500000)⟩, ⟨138, true, (386679/1000000)⟩, ⟨347, false, (547247/1000000)⟩, ⟨49, true, (84397/250000)⟩, ⟨38, true, (299013/1000000)⟩, ⟨34, true, (39043/100000)⟩, ⟨79, true, (16679/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [58, 66, 77, 24, 80, 29, 19], ⟨467, true, (1453/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [59, 67, 78, 25, 5, 70, 1], ⟨469, true, (200563/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [60, 68, 79, 26, 38, 37, 15], ⟨167, true, (156287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [61, 69, 80, 27, 10, 15, 63], ⟨679, true, (28027/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [61, 68, 40, 84, 81, 67, 14], ⟨678, true, (98361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [61, 23, 13, 84, 83, 67, 21], ⟨179, true, (95939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,9, false⟩, [60, 70, 41, 35, 59, 26], ⟨379, false, (192977/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [61, 71, 42, 36, 76, 24], ⟨479, true, (111157/1000000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (111157/1000000)⟩, ⟨379, false, (192977/500000)⟩, ⟨179, true, (95939/1000000)⟩, ⟨678, true, (98361/1000000)⟩, ⟨679, true, (28027/250000)⟩, ⟨167, true, (156287/1000000)⟩, ⟨469, true, (200563/500000)⟩, ⟨467, true, (1453/10000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [11, 7, 75, 79, 14, 42], ⟨36, true, (113103/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 8, 76, 80, 30, 41, 45], ⟨16, true, (49759/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [13, 9, 77, 81, 79, 22], ⟨369, true, (146839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [64, 9, 0, 82, 65, 28], ⟨146, false, (305801/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [65, 10, 1, 83, 65], ⟨469, false, (588621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [66, 5, 25, 42, 66], ⟨347, false, (273623/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 11, 13, 78, 79, 76, 39], ⟨579, true, (12977/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 11, 7, 14, 47, 5, 93], ⟨17, true, (161469/1000000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (161469/1000000)⟩, ⟨579, true, (12977/100000)⟩, ⟨347, false, (273623/500000)⟩, ⟨469, false, (588621/1000000)⟩, ⟨146, false, (305801/500000)⟩, ⟨369, true, (146839/1000000)⟩, ⟨16, true, (49759/250000)⟩, ⟨36, true, (113103/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨17, true, (161469/1000000)⟩, ⟨579, true, (12977/100000)⟩, ⟨347, false, (273623/500000)⟩, ⟨469, false, (588621/1000000)⟩, ⟨369, true, (146839/1000000)⟩, ⟨16, true, (49759/250000)⟩, ⟨36, true, (113103/1000000)⟩, ⟨479, true, (111157/1000000)⟩, ⟨379, false, (192977/500000)⟩, ⟨179, true, (95939/1000000)⟩, ⟨678, true, (98361/1000000)⟩, ⟨679, true, (28027/250000)⟩, ⟨167, true, (156287/1000000)⟩, ⟨467, true, (1453/10000)⟩, ⟨148, true, (195773/500000)⟩, ⟨138, true, (386679/1000000)⟩, ⟨38, true, (299013/1000000)⟩, ⟨79, true, (16679/125000)⟩, ⟨689, true, (17443/125000)⟩, ⟨157, true, (49231/500000)⟩, ⟨178, true, (136927/1000000)⟩, ⟨39, true, (44479/200000)⟩, ⟨46, true, (184417/1000000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨578, true, (23589/200000)⟩, ⟨478, true, (161619/1000000)⟩, ⟨139, true, (55003/500000)⟩, ⟨56, true, (333849/1000000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 21, 23, 25, 27, 29, 30, 31, 33, 34, 35, 36, 46, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [32, 42, 7, 25, 54, 15, 26], ⟨137, true, (115781/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [32, 21, 25, 20, 28, 6, 60], ⟨67, true, (2312/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [32, 44, 3, 26, 65, 18, 23], ⟨37, true, (275367/1000000)⟩⟩, ⟨.polynomial 40, [9, 25, 56], ⟨34, true, (9763/25000)⟩⟩, ⟨.polynomial 28, [66, 4, 50], ⟨14, true, (347469/1000000)⟩⟩, ⟨.polynomial 29, [67, 22, 12], ⟨49, true, (337589/1000000)⟩⟩, ⟨.polynomial 30, [67, 4, 49], ⟨56, true, (20873/62500)⟩⟩, ⟨.polynomial 31, [60, 56, 20], ⟨347, true, (3313/10000)⟩⟩]
def state52 : List Endpoint := [⟨347, true, (3313/10000)⟩, ⟨56, true, (20873/62500)⟩, ⟨49, true, (337589/1000000)⟩, ⟨14, true, (347469/1000000)⟩, ⟨34, true, (9763/25000)⟩, ⟨37, true, (275367/1000000)⟩, ⟨67, true, (2312/15625)⟩, ⟨137, true, (115781/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [57, 56, 18], ⟨378, true, (284361/1000000)⟩⟩, ⟨.polynomial 33, [57, 13, 27], ⟨389, true, (379383/1000000)⟩⟩, ⟨.polynomial 35, [53, 11, 21], ⟨569, true, (167439/500000)⟩⟩, ⟨.polynomial 48, [7, 60, 8, 64, 13], ⟨36, true, (56581/500000)⟩⟩, ⟨.polynomial 2, [66, 61, 65, 11, 14], ⟨136, true, (157291/1000000)⟩⟩, ⟨.polynomial 3, [5, 36, 64, 59, 49], ⟨479, true, (11117/100000)⟩⟩, ⟨.polynomial 4, [78, 68, 9, 43, 51], ⟨13, true, (2303/12500)⟩⟩, ⟨.polynomial 5, [0, 38, 75, 69, 54], ⟨139, true, (110011/1000000)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (110011/1000000)⟩, ⟨13, true, (2303/12500)⟩, ⟨479, true, (11117/100000)⟩, ⟨136, true, (157291/1000000)⟩, ⟨36, true, (56581/500000)⟩, ⟨569, true, (167439/500000)⟩, ⟨389, true, (379383/1000000)⟩, ⟨378, true, (284361/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 6, [8, 58, 7, 2, 24], ⟨478, true, (161737/1000000)⟩⟩, ⟨.polynomial 37, [67, 59, 8, 18, 25], ⟨578, true, (5901/50000)⟩⟩, ⟨.polynomial 43, [2, 60, 8, 27, 26], ⟨189, true, (60407/500000)⟩⟩, ⟨.polynomial 8, [73, 78, 33, 7, 71, 24, 53], ⟨46, true, (9229/50000)⟩⟩, ⟨.polynomial 11, [16, 75, 71, 84, 14, 49, 57], ⟨39, true, (222531/1000000)⟩⟩, ⟨.polynomial 44, [63, 75, 2, 13, 30, 73, 56], ⟨178, true, (136989/1000000)⟩⟩, ⟨.polynomial 12, [13, 45, 64, 76, 12, 68, 55], ⟨379, true, (170071/1000000)⟩⟩, ⟨.polynomial 45, [51, 32, 12, 69, 70, 35, 26], ⟨157, true, (98499/1000000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (98499/1000000)⟩, ⟨379, true, (170071/1000000)⟩, ⟨178, true, (136989/1000000)⟩, ⟨39, true, (222531/1000000)⟩, ⟨46, true, (9229/50000)⟩, ⟨189, true, (60407/500000)⟩, ⟨578, true, (5901/50000)⟩, ⟨478, true, (161737/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 13, [78, 83, 19, 72, 9, 69, 65], ⟨168, true, (17053/125000)⟩⟩, ⟨.polynomial 14, [76, 84, 19, 73, 4, 70, 66], ⟨689, true, (139587/1000000)⟩⟩, ⟨.polynomial 46, [22, 4, 21, 17, 11, 9, 62], ⟨78, true, (207761/1000000)⟩⟩, ⟨.polynomial 16, [23, 36, 22, 4, 12, 13, 63], ⟨79, true, (66767/500000)⟩⟩, ⟨.polynomial 20, [16, 8, 81], ⟨34, true, (195371/500000)⟩⟩, ⟨.polynomial 47, [17, 88, 77], ⟨38, true, (149581/500000)⟩⟩, ⟨.polynomial 21, [92, 2, 16], ⟨49, true, (42213/125000)⟩⟩, ⟨.polynomial 23, [66, 8, 17], ⟨347, false, (547219/1000000)⟩⟩]
def state55 : List Endpoint := [⟨347, false, (547219/1000000)⟩, ⟨49, true, (42213/125000)⟩, ⟨38, true, (149581/500000)⟩, ⟨34, true, (195371/500000)⟩, ⟨79, true, (66767/500000)⟩, ⟨78, true, (207761/1000000)⟩, ⟨689, true, (139587/1000000)⟩, ⟨168, true, (17053/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨347, false, (547219/1000000)⟩, ⟨49, true, (42213/125000)⟩, ⟨38, true, (149581/500000)⟩, ⟨34, true, (195371/500000)⟩, ⟨79, true, (66767/500000)⟩, ⟨78, true, (207761/1000000)⟩, ⟨689, true, (139587/1000000)⟩, ⟨168, true, (17053/125000)⟩, ⟨157, true, (98499/1000000)⟩, ⟨379, true, (170071/1000000)⟩, ⟨178, true, (136989/1000000)⟩, ⟨39, true, (222531/1000000)⟩, ⟨46, true, (9229/50000)⟩, ⟨189, true, (60407/500000)⟩, ⟨578, true, (5901/50000)⟩, ⟨478, true, (161737/1000000)⟩, ⟨139, true, (110011/1000000)⟩, ⟨13, true, (2303/12500)⟩, ⟨479, true, (11117/100000)⟩, ⟨136, true, (157291/1000000)⟩, ⟨36, true, (56581/500000)⟩, ⟨569, true, (167439/500000)⟩, ⟨347, true, (3313/10000)⟩, ⟨56, true, (20873/62500)⟩, ⟨14, true, (347469/1000000)⟩, ⟨37, true, (275367/1000000)⟩, ⟨137, true, (115781/500000)⟩, ⟨17, true, (161469/1000000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 29, 31, 32, 55, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 24, [19, 48, 7], ⟨138, true, (77343/200000)⟩⟩, ⟨.polynomial 25, [16, 19, 43], ⟨489, true, (365907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [42, 50, 61, 22, 64, 24, 17], ⟨467, true, (1817/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [43, 51, 62, 23, 4, 54, 1], ⟨469, true, (401233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [44, 52, 63, 24, 31, 30, 14], ⟨167, true, (156351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [45, 53, 64, 25, 9, 14, 47], ⟨679, true, (112127/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [45, 52, 33, 68, 65, 51, 13], ⟨678, true, (98363/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [45, 21, 12, 68, 67, 51, 20], ⟨179, true, (95951/1000000)⟩⟩]
def state56 : List Endpoint := [⟨179, true, (95951/1000000)⟩, ⟨678, true, (98363/1000000)⟩, ⟨679, true, (112127/1000000)⟩, ⟨167, true, (156351/1000000)⟩, ⟨469, true, (401233/1000000)⟩, ⟨467, true, (1817/12500)⟩, ⟨489, true, (365907/1000000)⟩, ⟨138, true, (77343/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,9, false⟩, [44, 54, 34, 30, 43, 24], ⟨379, false, (385831/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,3, false⟩, [9, 6, 58, 62, 12, 34], ⟨36, true, (22641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 7, 59, 63, 27, 34, 37], ⟨16, true, (24891/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 8, 60, 64, 62, 20], ⟨369, true, (146849/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [47, 8, 0, 65, 48, 40], ⟨146, false, (76449/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [48, 9, 1, 66, 48], ⟨469, false, (588611/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 9, 11, 60, 61, 58, 35], ⟨579, true, (6489/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 9, 33, 12, 39, 4, 75], ⟨17, true, (161519/1000000)⟩⟩]
def state57 : List Endpoint := [⟨17, true, (161519/1000000)⟩, ⟨579, true, (6489/50000)⟩, ⟨469, false, (588611/1000000)⟩, ⟨146, false, (76449/125000)⟩, ⟨369, true, (146849/1000000)⟩, ⟨16, true, (24891/125000)⟩, ⟨36, true, (22641/200000)⟩, ⟨379, false, (385831/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [49, 58, 34, 31, 70, 15, 32], ⟨137, true, (231577/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 27, 31, 25, 40, 6, 76], ⟨67, true, (37007/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [49, 60, 3, 32, 81, 20, 29], ⟨37, true, (8609/31250)⟩⟩, ⟨.polynomial 40, [9, 31, 72], ⟨34, true, (78157/200000)⟩⟩, ⟨.polynomial 28, [82, 4, 66], ⟨14, true, (347519/1000000)⟩⟩, ⟨.polynomial 30, [82, 3, 64], ⟨56, true, (83507/250000)⟩⟩, ⟨.polynomial 31, [75, 71, 19], ⟨347, true, (2071/6250)⟩⟩, ⟨.polynomial 32, [72, 71, 16], ⟨378, true, (284363/1000000)⟩⟩]
def state58 : List Endpoint := [⟨378, true, (284363/1000000)⟩, ⟨347, true, (2071/6250)⟩, ⟨56, true, (83507/250000)⟩, ⟨14, true, (347519/1000000)⟩, ⟨34, true, (78157/200000)⟩, ⟨37, true, (8609/31250)⟩, ⟨67, true, (37007/250000)⟩, ⟨137, true, (231577/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨378, true, (284363/1000000)⟩, ⟨347, true, (2071/6250)⟩, ⟨56, true, (83507/250000)⟩, ⟨14, true, (347519/1000000)⟩, ⟨34, true, (78157/200000)⟩, ⟨37, true, (8609/31250)⟩, ⟨137, true, (231577/1000000)⟩, ⟨17, true, (161519/1000000)⟩, ⟨579, true, (6489/50000)⟩, ⟨469, false, (588611/1000000)⟩, ⟨369, true, (146849/1000000)⟩, ⟨379, false, (385831/1000000)⟩, ⟨179, true, (95951/1000000)⟩, ⟨679, true, (112127/1000000)⟩, ⟨167, true, (156351/1000000)⟩, ⟨347, false, (547219/1000000)⟩, ⟨49, true, (42213/125000)⟩, ⟨689, true, (139587/1000000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨456, true, (32053/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 16, 18, 19, 24, 25, 30, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 33, [36, 10, 17], ⟨389, true, (94859/250000)⟩⟩, ⟨.polynomial 35, [32, 9, 14], ⟨569, true, (334907/1000000)⟩⟩, ⟨.polynomial 48, [6, 39, 7, 43, 17], ⟨36, true, (113233/1000000)⟩⟩, ⟨.polynomial 3, [4, 21, 42, 37, 28], ⟨479, true, (111177/1000000)⟩⟩, ⟨.polynomial 4, [55, 46, 7, 24, 30], ⟨13, true, (2879/15625)⟩⟩, ⟨.polynomial 5, [0, 23, 53, 47, 32], ⟨139, true, (110013/1000000)⟩⟩, ⟨.polynomial 6, [7, 36, 6, 2, 17], ⟨478, true, (161809/1000000)⟩⟩, ⟨.polynomial 37, [45, 37, 7, 15, 18], ⟨578, true, (59033/500000)⟩⟩]
def state59 : List Endpoint := [⟨578, true, (59033/500000)⟩, ⟨478, true, (161809/1000000)⟩, ⟨139, true, (110013/1000000)⟩, ⟨13, true, (2879/15625)⟩, ⟨479, true, (111177/1000000)⟩, ⟨36, true, (113233/1000000)⟩, ⟨569, true, (334907/1000000)⟩, ⟨389, true, (94859/250000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [2, 38, 7, 20, 19], ⟨189, true, (120877/1000000)⟩⟩, ⟨.polynomial 11, [13, 52, 48, 60, 25, 29, 35], ⟨39, true, (55649/250000)⟩⟩, ⟨.polynomial 44, [40, 52, 1, 11, 22, 50, 34], ⟨178, true, (2141/15625)⟩⟩, ⟨.polynomial 12, [11, 29, 41, 53, 10, 45, 34], ⟨379, true, (85039/500000)⟩⟩, ⟨.polynomial 45, [31, 24, 10, 46, 47, 26, 21], ⟨157, true, (49259/500000)⟩⟩, ⟨.polynomial 14, [52, 60, 29, 49, 3, 46, 42], ⟨689, true, (139607/1000000)⟩⟩, ⟨.polynomial 16, [18, 26, 17, 2, 9, 10, 39], ⟨79, true, (26717/200000)⟩⟩, ⟨.polynomial 17, [61, 27, 59, 3, 35, 11, 40], ⟨279, true, (20863/125000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (20863/125000)⟩, ⟨79, true, (26717/200000)⟩, ⟨689, true, (139607/1000000)⟩, ⟨157, true, (49259/500000)⟩, ⟨379, true, (85039/500000)⟩, ⟨178, true, (2141/15625)⟩, ⟨39, true, (55649/250000)⟩, ⟨189, true, (120877/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 47, [13, 63, 52], ⟨38, true, (299233/1000000)⟩⟩, ⟨.polynomial 21, [66, 2, 13], ⟨49, true, (168881/500000)⟩⟩, ⟨.polynomial 23, [42, 6, 14], ⟨347, false, (109441/200000)⟩⟩, ⟨.polynomial 49, [55, 29, 5], ⟨389, true, (5929/15625)⟩⟩, ⟨.polynomial 39, [54, 13, 9], ⟨148, true, (391833/1000000)⟩⟩, ⟨.polynomial 25, [14, 17, 51], ⟨489, true, (182993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 58, 69, 19, 25, 64, 1], ⟨146, true, (206323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 59, 70, 20, 72, 24, 16], ⟨467, true, (145393/1000000)⟩⟩]
def state61 : List Endpoint := [⟨467, true, (145393/1000000)⟩, ⟨146, true, (206323/500000)⟩, ⟨489, true, (182993/500000)⟩, ⟨148, true, (391833/1000000)⟩, ⟨389, true, (5929/15625)⟩, ⟨347, false, (109441/200000)⟩, ⟨49, true, (168881/500000)⟩, ⟨38, true, (299233/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨467, true, (145393/1000000)⟩, ⟨146, true, (206323/500000)⟩, ⟨489, true, (182993/500000)⟩, ⟨148, true, (391833/1000000)⟩, ⟨389, true, (5929/15625)⟩, ⟨347, false, (109441/200000)⟩, ⟨49, true, (168881/500000)⟩, ⟨38, true, (299233/1000000)⟩, ⟨279, true, (20863/125000)⟩, ⟨157, true, (49259/500000)⟩, ⟨379, true, (85039/500000)⟩, ⟨178, true, (2141/15625)⟩, ⟨39, true, (55649/250000)⟩, ⟨578, true, (59033/500000)⟩, ⟨13, true, (2879/15625)⟩, ⟨36, true, (113233/1000000)⟩, ⟨569, true, (334907/1000000)⟩, ⟨378, true, (284363/1000000)⟩, ⟨347, true, (2071/6250)⟩, ⟨56, true, (83507/250000)⟩, ⟨14, true, (347519/1000000)⟩, ⟨137, true, (231577/1000000)⟩, ⟨17, true, (161519/1000000)⟩, ⟨149, true, (99301/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 16, 19, 21, 22, 24, 25, 26, 27, 30, 31, 42, 44, 45, 46, 48, 49, 52, 54, 56, 58, 59, 60, 61, 63, 64, 65, 69, 70, 71, 73, 74] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [29, 34, 41, 15, 6, 36, 2], ⟨469, true, (40129/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [30, 35, 42, 16, 23, 22, 12], ⟨167, true, (78193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [7, 2, 37, 40, 16, 22, 24], ⟨16, true, (199171/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [8, 3, 38, 41, 39, 13], ⟨369, true, (73427/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [31, 3, 0, 42, 32, 27], ⟨146, false, (305793/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [0, 3, 5, 37, 45, 29, 44], ⟨237, true, (184779/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 4, 6, 38, 39, 37, 22], ⟨579, true, (25957/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 18, 20, 16, 26, 4, 48], ⟨67, true, (7403/50000)⟩⟩]
def state62 : List Endpoint := [⟨67, true, (7403/50000)⟩, ⟨579, true, (25957/200000)⟩, ⟨237, true, (184779/1000000)⟩, ⟨146, false, (305793/500000)⟩, ⟨369, true, (73427/500000)⟩, ⟨16, true, (199171/1000000)⟩, ⟨167, true, (78193/500000)⟩, ⟨469, true, (40129/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [33, 38, 1, 21, 51, 15, 20], ⟨37, true, (137773/500000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (137773/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[0]), ((-347519/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-182993/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-391833/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-334907/1000000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-184779/1000000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-284363/1000000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-2071/6250),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-7403/50000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-73427/500000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-85039/500000),[])]
def factor15 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-206323/500000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-137773/500000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-20863/125000),[])]
def factor20 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor28 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-5929/15625),[])]
def factor29 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨14, true, (347519/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((347519/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨489, true, (182993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((182993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (391833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((391833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (334907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((334907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (184779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((184779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (284363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((284363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (2071/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((2071/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (7403/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((7403/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (73427/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((73427/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (85039/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((85039/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (206323/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((206323/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (137773/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((137773/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (20863/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((20863/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨389, true, (5929/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((5929/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(33061/62500)), ((31/251),(470329/1000000)), ((57401/100000),(220/251)), ((57401/100000),(220/251)), ((57401/100000),(220/251)), ((57401/100000),(220/251)), ((516849/1000000),(414353/500000)), ((31/251),(413073/1000000)), ((73563/250000),(152211/250000)), ((45533/100000),(156699/200000)), ((11767/15625),1), ((31/251),(242331/500000)), ((31/251),(5427/20000)), ((721151/1000000),1)]

def box0 : Box := [((31/251),(33061/62500)), ((31/251),(558181/1000000)), ((32027/62500),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((370113/1000000),(220/251)), ((31/251),(586671/1000000)), ((8717/40000),(716029/1000000)), ((4051/31250),(156699/200000)), ((687239/1000000),1), ((31/251),(242331/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(33061/62500)⟩, ⟨1,1,false,(558181/1000000)⟩, ⟨2,10,true,(687239/1000000)⟩, ⟨3,3,true,(265387/500000)⟩, ⟨3,12,false,(17307/62500)⟩, ⟨4,11,false,(503009/1000000)⟩, ⟨5,11,false,(242331/500000)⟩, ⟨6,13,true,(13881/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(33061/62500)), ((31/251),(558181/1000000)), ((32027/62500),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((206443/500000),(848627/1000000)), ((31/251),(55523/100000)), ((67879/250000),(152211/250000)), ((32751/125000),(156699/200000)), ((346597/500000),1), ((31/251),(242331/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup1 : List Cut := [⟨7,7,false,(55523/100000)⟩, ⟨8,6,false,(848627/1000000)⟩, ⟨9,9,true,(122697/500000)⟩, ⟨10,10,true,(346597/500000)⟩, ⟨11,8,false,(152211/250000)⟩, ⟨12,9,true,(32751/125000)⟩, ⟨13,6,true,(206443/500000)⟩, ⟨14,8,true,(67879/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(33061/62500)), ((31/251),(558181/1000000)), ((13009/25000),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((265387/500000),(220/251)), ((206443/500000),(848627/1000000)), ((31/251),(215741/500000)), ((290409/1000000),(152211/250000)), ((371229/1000000),(156699/200000)), ((346597/500000),1), ((31/251),(242331/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup2 : List Cut := [⟨15,7,false,(463849/1000000)⟩, ⟨16,9,true,(65417/200000)⟩, ⟨17,7,false,(215741/500000)⟩, ⟨18,9,true,(352087/1000000)⟩, ⟨19,8,true,(290409/1000000)⟩, ⟨20,9,true,(371229/1000000)⟩, ⟨21,5,true,(265387/500000)⟩, ⟨22,2,true,(13009/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(33061/62500)), ((31/251),(470329/1000000)), ((265387/500000),(220/251)), ((275953/500000),(220/251)), ((265387/500000),(220/251)), ((265387/500000),(220/251)), ((206443/500000),(848627/1000000)), ((31/251),(215741/500000)), ((290409/1000000),(152211/250000)), ((52973/125000),(156699/200000)), ((356421/500000),1), ((31/251),(242331/500000)), ((31/251),(17307/62500)), ((13881/20000),1)]
def cutGroup3 : List Cut := [⟨23,4,true,(265387/500000)⟩, ⟨24,1,false,(470329/1000000)⟩, ⟨25,9,true,(95593/250000)⟩, ⟨26,9,true,(52973/125000)⟩, ⟨27,2,true,(265387/500000)⟩, ⟨2,10,true,(175749/250000)⟩, ⟨28,10,true,(356421/500000)⟩, ⟨3,3,true,(275953/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(33061/62500)), ((31/251),(470329/1000000)), ((265387/500000),(220/251)), ((275953/500000),(220/251)), ((275953/500000),(220/251)), ((275953/500000),(220/251)), ((249607/500000),(83119/100000)), ((31/251),(206927/500000)), ((290409/1000000),(152211/250000)), ((52973/125000),(156699/200000)), ((186257/250000),1), ((31/251),(242331/500000)), ((31/251),(34291/125000)), ((175749/250000),1)]
def cutGroup4 : List Cut := [⟨3,12,false,(34291/125000)⟩, ⟨6,13,true,(175749/250000)⟩, ⟨8,6,false,(83119/100000)⟩, ⟨10,10,true,(186257/250000)⟩, ⟨29,6,true,(249607/500000)⟩, ⟨17,7,false,(206927/500000)⟩, ⟨21,5,true,(275953/500000)⟩, ⟨23,4,true,(275953/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(33061/62500)), ((31/251),(470329/1000000)), ((275953/500000),(220/251)), ((57401/100000),(220/251)), ((275953/500000),(220/251)), ((275953/500000),(220/251)), ((516849/1000000),(414353/500000)), ((31/251),(206927/500000)), ((290409/1000000),(152211/250000)), ((217099/500000),(156699/200000)), ((11767/15625),1), ((31/251),(242331/500000)), ((31/251),(5427/20000)), ((721151/1000000),1)]
def cutGroup5 : List Cut := [⟨26,9,true,(217099/500000)⟩, ⟨27,2,true,(275953/500000)⟩, ⟨3,3,true,(57401/100000)⟩, ⟨3,12,false,(5427/20000)⟩, ⟨6,13,true,(721151/1000000)⟩, ⟨8,6,false,(414353/500000)⟩, ⟨10,10,true,(11767/15625)⟩, ⟨29,6,true,(516849/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨14,8,true,(73563/250000)⟩, ⟨17,7,false,(413073/1000000)⟩, ⟨21,5,true,(57401/100000)⟩, ⟨23,4,true,(57401/100000)⟩, ⟨26,9,true,(45533/100000)⟩, ⟨27,2,true,(57401/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (8,9,7) false, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((322846010748211/3937562500000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-357290527093/3921875000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1140947304013/10040000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((7575814609/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((250317051/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((41426077/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-53206595613/627500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1501594079607/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-364722076863/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1614014260789/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((8547589193/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((17417/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-8904444719/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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
  have hf18 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((8177310474481/12550000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (1,8,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (43749724069/63001000000)⟩, ⟨489, false, (679706598/984390625)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (8086368874481/12550000000000)⟩, ⟨379, false, (24908379580111/62750000000000)⟩, ⟨378, false, (234674553423/500000000000)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨347, false, (7649555831/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (42599/100000)⟩, ⟨129, false, (35611306421/100000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (1550929524949/2510000000000)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (959070475051/2510000000000)⟩, ⟨124, true, (57401/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (176344637237/1004000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨34, true, (959070475051/2510000000000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (1128637181/6300100000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43749724069/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43749724069/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (679706598/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((679706598/984390625))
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
    cap_seed hs (3,8,9) true (8086368874481/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((8086368874481/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (24908379580111/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((24908379580111/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (234674553423/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((234674553423/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (8177310474481/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((8177310474481/12550000000000))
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
    cap_seed hs (3,5,8) false (42599/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((42599/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5171462819/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5171462819/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (7649555831/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((7649555831/12600200000))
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
    cap_seed hs (3,4,5) true (42599/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((42599/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (35611306421/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((35611306421/100000000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (5171462819/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((5171462819/6300100000))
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
    cap_seed hs (0,4,5) true (1550929524949/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1550929524949/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (25176966043/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((25176966043/50000000000))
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
    cap_seed hs (0,3,4) true (3282247641/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3282247641/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (959070475051/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-959070475051/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (57401/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-57401/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (176344637237/1004000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-176344637237/1004000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (57401/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-57401/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (959070475051/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-959070475051/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (1128637181/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-1128637181/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 6 0 2 4 7
def clause : Clause := [[(-1,[24, 367]), (1,[247, 36]), (-1,[47, 236]), (-1,[27, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (4,7,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 7 3 4 6 9
def clause : Clause := [[(-1,[346, 179]), (1,[469, 137]), (-1,[369, 147]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,0,2,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 52, 38], ⟨36, false, (15877/50000)⟩⟩, ⟨.polynomial 1, [67, 50, 65, 52, 25], ⟨123, true, (11497/100000)⟩⟩, ⟨.polynomial 2, [48, 41, 47, 42, 12], ⟨136, true, (60279/500000)⟩⟩, ⟨.polynomial 3, [47, 35, 45, 36, 14], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [68, 50, 61, 2, 19], ⟨13, true, (110233/1000000)⟩⟩, ⟨.polynomial 5, [69, 34, 58, 53, 18], ⟨15, true, (124073/1000000)⟩⟩, ⟨.polynomial 6, [1, 38, 59, 52, 25], ⟨139, true, (99329/1000000)⟩⟩, ⟨.polynomial 7, [51, 32, 44, 3, 11], ⟨478, true, (137929/1000000)⟩⟩]
def state0 : List Endpoint := [⟨478, true, (137929/1000000)⟩, ⟨139, true, (99329/1000000)⟩, ⟨15, true, (124073/1000000)⟩, ⟨13, true, (110233/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨136, true, (60279/500000)⟩, ⟨123, true, (11497/100000)⟩, ⟨36, false, (15877/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 37, 1, 42, 15], ⟨149, true, (48991/500000)⟩⟩, ⟨.polynomial 9, [74, 48, 65, 59, 72, 54, 8], ⟨247, true, (53471/500000)⟩⟩, ⟨.polynomial 10, [47, 1, 35, 56, 46, 43, 12], ⟨379, true, (156477/1000000)⟩⟩, ⟨.polynomial 11, [57, 63, 68, 49, 6, 42, 34], ⟨168, true, (120853/1000000)⟩⟩, ⟨.polynomial 12, [54, 64, 67, 50, 70, 43, 35], ⟨689, true, (128151/1000000)⟩⟩, ⟨.polynomial 13, [75, 38, 68, 50, 71, 5, 22], ⟨78, true, (167633/1000000)⟩⟩, ⟨.polynomial 14, [60, 39, 5, 51, 7, 6, 23], ⟨178, true, (128621/1000000)⟩⟩, ⟨.polynomial 15, [77, 41, 72, 4, 10, 11, 26], ⟨79, true, (20667/200000)⟩⟩]
def state1 : List Endpoint := [⟨79, true, (20667/200000)⟩, ⟨178, true, (128621/1000000)⟩, ⟨78, true, (167633/1000000)⟩, ⟨689, true, (128151/1000000)⟩, ⟨168, true, (120853/1000000)⟩, ⟨379, true, (156477/1000000)⟩, ⟨247, true, (53471/500000)⟩, ⟨149, true, (48991/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 42, 65, 5, 14, 12, 27], ⟨279, true, (7281/50000)⟩⟩, ⟨.polynomial 17, [62, 42, 56, 47, 61, 4, 20], ⟨467, true, (109183/1000000)⟩⟩, ⟨.polynomial 18, [74, 2, 14], ⟨49, true, (149787/500000)⟩⟩, ⟨.polynomial 19, [31, 61, 53], ⟨359, true, (36101/100000)⟩⟩, ⟨.polynomial 20, [65, 59, 2], ⟨347, true, (295183/1000000)⟩⟩, ⟨.polynomial 21, [30, 10, 17], ⟨347, false, (561139/1000000)⟩⟩, ⟨.polynomial 22, [19, 60, 10], ⟨138, true, (334411/1000000)⟩⟩, ⟨.polynomial 23, [56, 15, 8], ⟨148, true, (7191/20000)⟩⟩]
def state2 : List Endpoint := [⟨148, true, (7191/20000)⟩, ⟨138, true, (334411/1000000)⟩, ⟨347, false, (561139/1000000)⟩, ⟨347, true, (295183/1000000)⟩, ⟨359, true, (36101/100000)⟩, ⟨49, true, (149787/500000)⟩, ⟨467, true, (109183/1000000)⟩, ⟨279, true, (7281/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 20, 49], ⟨489, true, (41771/125000)⟩⟩, ⟨.polynomial 25, [2, 30], ⟨137, true, (22623/125000)⟩⟩, ⟨.polynomial 26, [77], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 27, [21], ⟨13, true, (124073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [49, 66, 80, 88, 84, 7, 20], ⟨467, true, (138639/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [50, 67, 81, 89, 10, 71, 4], ⟨469, true, (37881/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [51, 68, 82, 90, 14, 19, 55], ⟨679, true, (13329/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [51, 66, 85, 87, 84, 22, 60], ⟨179, true, (93749/1000000)⟩⟩]
def state3 : List Endpoint := [⟨179, true, (93749/1000000)⟩, ⟨679, true, (13329/125000)⟩, ⟨469, true, (37881/100000)⟩, ⟨467, true, (138639/1000000)⟩, ⟨13, true, (124073/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨137, true, (22623/125000)⟩, ⟨489, true, (41771/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [50, 28, 16, 88, 84, 63, 19], ⟨678, true, (48491/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [50, 60, 19, 87, 54, 41], ⟨378, false, (5441/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 30, 17, 24, 98, 91, 87], ⟨17, true, (123901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [46, 68, 9, 14, 77, 26], ⟨479, true, (53317/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 69, 10, 15, 16, 70, 65], ⟨579, true, (121437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [15, 8, 76, 82, 9, 94, 2], ⟨16, true, (9353/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [16, 9, 77, 83, 80, 27], ⟨369, true, (140953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [48, 9, 0, 84, 48], ⟨469, false, (293451/500000)⟩⟩]
def state4 : List Endpoint := [⟨469, false, (293451/500000)⟩, ⟨369, true, (140953/1000000)⟩, ⟨16, true, (9353/62500)⟩, ⟨579, true, (121437/1000000)⟩, ⟨479, true, (53317/500000)⟩, ⟨17, true, (123901/1000000)⟩, ⟨378, false, (5441/12500)⟩, ⟨678, true, (48491/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨469, false, (293451/500000)⟩, ⟨369, true, (140953/1000000)⟩, ⟨16, true, (9353/62500)⟩, ⟨579, true, (121437/1000000)⟩, ⟨479, true, (53317/500000)⟩, ⟨378, false, (5441/12500)⟩, ⟨678, true, (48491/500000)⟩, ⟨179, true, (93749/1000000)⟩, ⟨679, true, (13329/125000)⟩, ⟨467, true, (138639/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨148, true, (7191/20000)⟩, ⟨138, true, (334411/1000000)⟩, ⟨347, true, (295183/1000000)⟩, ⟨79, true, (20667/200000)⟩, ⟨689, true, (128151/1000000)⟩, ⟨379, true, (156477/1000000)⟩, ⟨149, true, (48991/500000)⟩, ⟨478, true, (137929/1000000)⟩, ⟨139, true, (99329/1000000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨489, false, (679706598/984390625)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (57401/100000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (176344637237/1004000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨34, true, (959070475051/2510000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 13, 16, 17, 19, 24, 27, 29, 31, 32, 33, 40, 41, 42, 46, 47, 48, 49, 51, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 67, 68, 69, 71, 73, 74, 78, 79, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 104, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [26, 4, 16, 13, 26], ⟨347, false, (34859/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 9, 5, 10, 60, 3, 57], ⟨17, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [23, 39, 6, 20, 52, 14, 21], ⟨137, true, (13483/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [23, 40, 6, 41, 65, 64, 63], ⟨37, true, (247067/1000000)⟩⟩, ⟨.polynomial 28, [62, 2, 46], ⟨14, true, (64617/200000)⟩⟩, ⟨.polynomial 29, [63, 19, 9], ⟨49, true, (302969/1000000)⟩⟩, ⟨.polynomial 30, [55, 51, 15], ⟨347, true, (324639/1000000)⟩⟩, ⟨.polynomial 31, [33, 0, 11], ⟨379, false, (194791/500000)⟩⟩]
def state5 : List Endpoint := [⟨379, false, (194791/500000)⟩, ⟨347, true, (324639/1000000)⟩, ⟨49, true, (302969/1000000)⟩, ⟨14, true, (64617/200000)⟩, ⟨37, true, (247067/1000000)⟩, ⟨137, true, (13483/62500)⟩, ⟨17, true, (27417/200000)⟩, ⟨347, false, (34859/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [53, 52, 14], ⟨378, true, (141491/500000)⟩⟩, ⟨.polynomial 33, [53, 10, 24], ⟨389, true, (45263/125000)⟩⟩, ⟨.polynomial 34, [49, 13, 18], ⟨569, true, (321069/1000000)⟩⟩, ⟨.polynomial 35, [7, 55, 72, 56, 16], ⟨36, true, (112397/1000000)⟩⟩, ⟨.polynomial 2, [62, 57, 61, 9, 11], ⟨136, true, (15169/100000)⟩⟩, ⟨.polynomial 3, [6, 30, 60, 55, 40], ⟨479, true, (109927/1000000)⟩⟩, ⟨.polynomial 4, [78, 64, 9, 24, 43], ⟨13, true, (88239/500000)⟩⟩, ⟨.polynomial 6, [0, 32, 71, 65, 48], ⟨139, true, (54339/500000)⟩⟩]
def state6 : List Endpoint := [⟨139, true, (54339/500000)⟩, ⟨13, true, (88239/500000)⟩, ⟨479, true, (109927/1000000)⟩, ⟨136, true, (15169/100000)⟩, ⟨36, true, (112397/1000000)⟩, ⟨569, true, (321069/1000000)⟩, ⟨389, true, (45263/125000)⟩, ⟨378, true, (141491/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 7, [9, 53, 7, 2, 8], ⟨478, true, (31469/200000)⟩⟩, ⟨.polynomial 36, [63, 54, 8, 20, 9], ⟨578, true, (110409/1000000)⟩⟩, ⟨.polynomial 8, [65, 58, 2, 61, 42], ⟨149, true, (99137/1000000)⟩⟩, ⟨.polynomial 37, [3, 56, 9, 26, 11], ⟨189, true, (2827/25000)⟩⟩, ⟨.polynomial 38, [70, 75, 31, 8, 68, 22, 43], ⟨46, true, (45609/250000)⟩⟩, ⟨.polynomial 39, [84, 72, 68, 85, 15, 31, 50], ⟨39, true, (105309/500000)⟩⟩, ⟨.polynomial 40, [59, 72, 2, 15, 29, 70, 48], ⟨178, true, (133971/1000000)⟩⟩, ⟨.polynomial 10, [14, 4, 60, 73, 13, 65, 45], ⟨379, true, (83847/500000)⟩⟩]
def state7 : List Endpoint := [⟨379, true, (83847/500000)⟩, ⟨178, true, (133971/1000000)⟩, ⟨39, true, (105309/500000)⟩, ⟨46, true, (45609/250000)⟩, ⟨189, true, (2827/25000)⟩, ⟨149, true, (99137/1000000)⟩, ⟨578, true, (110409/1000000)⟩, ⟨478, true, (31469/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 11, [74, 79, 19, 68, 9, 65, 60], ⟨168, true, (133163/1000000)⟩⟩, ⟨.polynomial 12, [72, 80, 19, 69, 3, 66, 61], ⟨689, true, (134727/1000000)⟩⟩, ⟨.polynomial 41, [89, 3, 21, 17, 11, 9, 53], ⟨78, true, (97197/500000)⟩⟩, ⟨.polynomial 15, [90, 34, 22, 3, 12, 13, 54], ⟨79, true, (7801/62500)⟩⟩, ⟨.polynomial 16, [82, 35, 80, 4, 38, 14, 55], ⟨279, true, (87327/500000)⟩⟩, ⟨.polynomial 42, [17, 84, 73], ⟨38, true, (298397/1000000)⟩⟩, ⟨.polynomial 18, [88, 2, 16], ⟨49, true, (327743/1000000)⟩⟩, ⟨.polynomial 21, [57, 7, 17], ⟨347, false, (271617/500000)⟩⟩]
def state8 : List Endpoint := [⟨347, false, (271617/500000)⟩, ⟨49, true, (327743/1000000)⟩, ⟨38, true, (298397/1000000)⟩, ⟨279, true, (87327/500000)⟩, ⟨79, true, (7801/62500)⟩, ⟨78, true, (97197/500000)⟩, ⟨689, true, (134727/1000000)⟩, ⟨168, true, (133163/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, false, (271617/500000)⟩, ⟨49, true, (327743/1000000)⟩, ⟨38, true, (298397/1000000)⟩, ⟨279, true, (87327/500000)⟩, ⟨79, true, (7801/62500)⟩, ⟨78, true, (97197/500000)⟩, ⟨689, true, (134727/1000000)⟩, ⟨168, true, (133163/1000000)⟩, ⟨379, true, (83847/500000)⟩, ⟨178, true, (133971/1000000)⟩, ⟨39, true, (105309/500000)⟩, ⟨46, true, (45609/250000)⟩, ⟨189, true, (2827/25000)⟩, ⟨149, true, (99137/1000000)⟩, ⟨578, true, (110409/1000000)⟩, ⟨478, true, (31469/200000)⟩, ⟨139, true, (54339/500000)⟩, ⟨13, true, (88239/500000)⟩, ⟨479, true, (109927/1000000)⟩, ⟨136, true, (15169/100000)⟩, ⟨36, true, (112397/1000000)⟩, ⟨569, true, (321069/1000000)⟩, ⟨347, true, (324639/1000000)⟩, ⟨14, true, (64617/200000)⟩, ⟨37, true, (247067/1000000)⟩, ⟨17, true, (27417/200000)⟩, ⟨378, false, (5441/12500)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 28, 30, 37, 42, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 87, 88, 89, 90, 94, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [19, 50, 7], ⟨138, true, (377853/1000000)⟩⟩, ⟨.polynomial 23, [49, 16, 10], ⟨148, true, (96079/250000)⟩⟩, ⟨.polynomial 24, [17, 20, 46], ⟨489, true, (22517/62500)⟩⟩, ⟨.polynomial 43, [25, 40], ⟨247, true, (115197/1000000)⟩⟩, ⟨.polynomial 25, [3, 30], ⟨137, true, (108539/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [47, 57, 66, 29, 46, 37], ⟨378, false, (107063/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [47, 56, 65, 26, 68, 28, 21], ⟨467, true, (2346/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [48, 57, 66, 27, 8, 60, 4], ⟨469, true, (50331/125000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (50331/125000)⟩, ⟨467, true, (2346/15625)⟩, ⟨378, false, (107063/250000)⟩, ⟨137, true, (108539/500000)⟩, ⟨247, true, (115197/1000000)⟩, ⟨489, true, (22517/62500)⟩, ⟨148, true, (96079/250000)⟩, ⟨138, true, (377853/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 58, 67, 28, 33, 3, 17], ⟨167, true, (29979/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [50, 59, 68, 29, 13, 17, 53], ⟨679, true, (112671/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [50, 58, 35, 72, 69, 57, 17], ⟨678, true, (2449/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [49, 25, 16, 72, 71, 57, 23], ⟨179, true, (9513/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [47, 30, 15, 8, 76, 35, 72], ⟨17, true, (138847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [47, 61, 8, 35, 66, 26], ⟨479, true, (22071/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [14, 7, 65, 69, 31, 37, 1], ⟨16, true, (45197/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [15, 8, 66, 70, 71, 10], ⟨136, true, (155973/1000000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (155973/1000000)⟩, ⟨16, true, (45197/250000)⟩, ⟨479, true, (22071/200000)⟩, ⟨17, true, (138847/1000000)⟩, ⟨179, true, (9513/100000)⟩, ⟨678, true, (2449/25000)⟩, ⟨679, true, (112671/1000000)⟩, ⟨167, true, (29979/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [16, 9, 67, 71, 69, 24], ⟨369, true, (147519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [50, 9, 0, 72, 51, 30], ⟨146, false, (608441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [51, 10, 1, 73, 51], ⟨469, false, (36271/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [13, 8, 69, 70, 43, 21], ⟨36, true, (118453/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 11, 13, 68, 69, 66, 41], ⟨579, true, (6393/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 11, 7, 14, 44, 6, 81], ⟨17, true, (38591/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 12, 8, 15, 78, 6, 38], ⟨137, true, (23131/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [51, 67, 2, 37, 86, 25, 33], ⟨37, true, (137723/500000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (137723/500000)⟩, ⟨137, true, (23131/100000)⟩, ⟨17, true, (38591/250000)⟩, ⟨579, true, (6393/50000)⟩, ⟨36, true, (118453/1000000)⟩, ⟨469, false, (36271/62500)⟩, ⟨146, false, (608441/1000000)⟩, ⟨369, true, (147519/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨37, true, (137723/500000)⟩, ⟨137, true, (23131/100000)⟩, ⟨17, true, (38591/250000)⟩, ⟨579, true, (6393/50000)⟩, ⟨36, true, (118453/1000000)⟩, ⟨369, true, (147519/1000000)⟩, ⟨16, true, (45197/250000)⟩, ⟨479, true, (22071/200000)⟩, ⟨179, true, (9513/100000)⟩, ⟨678, true, (2449/25000)⟩, ⟨679, true, (112671/1000000)⟩, ⟨467, true, (2346/15625)⟩, ⟨378, false, (107063/250000)⟩, ⟨148, true, (96079/250000)⟩, ⟨79, true, (7801/62500)⟩, ⟨689, true, (134727/1000000)⟩, ⟨46, true, (45609/250000)⟩, ⟨149, true, (99137/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 7, 9, 10, 12, 13, 14, 17, 18, 22, 28, 30, 35, 37, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 44, [4, 16, 44], ⟨34, true, (393889/1000000)⟩⟩, ⟨.polynomial 0, [5, 49, 40], ⟨38, true, (304453/1000000)⟩⟩, ⟨.polynomial 28, [53, 4, 39], ⟨14, true, (85091/250000)⟩⟩, ⟨.polynomial 29, [54, 17, 10], ⟨49, true, (328171/1000000)⟩⟩, ⟨.polynomial 30, [48, 44, 15], ⟨347, true, (21009/62500)⟩⟩, ⟨.polynomial 31, [29, 0, 12], ⟨379, false, (93589/250000)⟩⟩, ⟨.polynomial 32, [46, 45, 15], ⟨378, true, (7099/25000)⟩⟩, ⟨.polynomial 33, [46, 12, 22], ⟨389, true, (187623/500000)⟩⟩]
def state12 : List Endpoint := [⟨389, true, (187623/500000)⟩, ⟨378, true, (7099/25000)⟩, ⟨379, false, (93589/250000)⟩, ⟨347, true, (21009/62500)⟩, ⟨49, true, (328171/1000000)⟩, ⟨14, true, (85091/250000)⟩, ⟨38, true, (304453/1000000)⟩, ⟨34, true, (393889/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [42, 11, 18], ⟨569, true, (333531/1000000)⟩⟩, ⟨.polynomial 35, [9, 48, 7, 49, 21], ⟨36, true, (125931/1000000)⟩⟩, ⟨.polynomial 3, [5, 27, 52, 47, 35], ⟨479, true, (13957/125000)⟩⟩, ⟨.polynomial 4, [64, 56, 8, 29, 37], ⟨13, true, (181979/1000000)⟩⟩, ⟨.polynomial 6, [0, 29, 61, 57, 41], ⟨139, true, (109673/1000000)⟩⟩, ⟨.polynomial 7, [8, 46, 6, 2, 7], ⟨478, true, (168201/1000000)⟩⟩, ⟨.polynomial 36, [55, 47, 7, 17, 8], ⟨578, true, (120089/1000000)⟩⟩, ⟨.polynomial 8, [57, 50, 2, 53, 37], ⟨149, true, (99259/1000000)⟩⟩]
def state13 : List Endpoint := [⟨149, true, (99259/1000000)⟩, ⟨578, true, (120089/1000000)⟩, ⟨478, true, (168201/1000000)⟩, ⟨139, true, (109673/1000000)⟩, ⟨13, true, (181979/1000000)⟩, ⟨479, true, (13957/125000)⟩, ⟨36, true, (125931/1000000)⟩, ⟨569, true, (333531/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [3, 49, 8, 24, 10], ⟨189, true, (122601/1000000)⟩⟩, ⟨.polynomial 38, [62, 65, 30, 7, 60, 23, 38], ⟨46, true, (39827/200000)⟩⟩, ⟨.polynomial 39, [17, 64, 60, 71, 14, 36, 44], ⟨39, true, (219891/1000000)⟩⟩, ⟨.polynomial 40, [52, 64, 2, 14, 27, 62, 43], ⟨178, true, (139611/1000000)⟩⟩, ⟨.polynomial 10, [13, 4, 53, 65, 12, 57, 40], ⟨379, true, (42373/250000)⟩⟩, ⟨.polynomial 11, [66, 69, 18, 60, 9, 57, 53], ⟨168, true, (16963/125000)⟩⟩, ⟨.polynomial 12, [64, 70, 18, 61, 3, 58, 54], ⟨689, true, (69287/500000)⟩⟩, ⟨.polynomial 41, [22, 3, 20, 16, 11, 9, 48], ⟨78, true, (20793/100000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (20793/100000)⟩, ⟨689, true, (69287/500000)⟩, ⟨168, true, (16963/125000)⟩, ⟨379, true, (42373/250000)⟩, ⟨178, true, (139611/1000000)⟩, ⟨39, true, (219891/1000000)⟩, ⟨46, true, (39827/200000)⟩, ⟨189, true, (122601/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 15, [23, 32, 21, 3, 12, 13, 49], ⟨79, true, (527/4000)⟩⟩, ⟨.polynomial 42, [15, 73, 64], ⟨38, true, (311931/1000000)⟩⟩, ⟨.polynomial 18, [77, 1, 15], ⟨49, true, (168203/500000)⟩⟩, ⟨.polynomial 21, [51, 6, 16], ⟨347, false, (539707/1000000)⟩⟩, ⟨.polynomial 23, [65, 14, 8], ⟨148, true, (100203/250000)⟩⟩, ⟨.polynomial 24, [15, 18, 62], ⟨489, true, (372857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [61, 71, 80, 30, 60, 53], ⟨378, false, (425741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 70, 79, 21, 82, 26, 17], ⟨467, true, (78357/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (78357/500000)⟩, ⟨378, false, (425741/1000000)⟩, ⟨489, true, (372857/1000000)⟩, ⟨148, true, (100203/250000)⟩, ⟨347, false, (539707/1000000)⟩, ⟨49, true, (168203/500000)⟩, ⟨38, true, (311931/1000000)⟩, ⟨79, true, (527/4000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [62, 71, 80, 22, 5, 74, 2], ⟨469, true, (411567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 72, 81, 23, 35, 34, 13], ⟨167, true, (159271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [64, 73, 82, 24, 9, 13, 67], ⟨679, true, (28571/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [64, 72, 37, 86, 83, 71, 13], ⟨678, true, (49137/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [63, 21, 12, 86, 85, 71, 19], ⟨179, true, (4807/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [62, 74, 38, 32, 79, 21], ⟨479, true, (111703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 6, 78, 82, 26, 35, 40], ⟨16, true, (194433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [11, 7, 79, 83, 84, 40], ⟨136, true, (31889/200000)⟩⟩]
def state16 : List Endpoint := [⟨136, true, (31889/200000)⟩, ⟨16, true, (194433/1000000)⟩, ⟨479, true, (111703/1000000)⟩, ⟨179, true, (4807/50000)⟩, ⟨678, true, (49137/500000)⟩, ⟨679, true, (28571/250000)⟩, ⟨167, true, (159271/1000000)⟩, ⟨469, true, (411567/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨136, true, (31889/200000)⟩, ⟨16, true, (194433/1000000)⟩, ⟨479, true, (111703/1000000)⟩, ⟨179, true, (4807/50000)⟩, ⟨678, true, (49137/500000)⟩, ⟨679, true, (28571/250000)⟩, ⟨167, true, (159271/1000000)⟩, ⟨469, true, (411567/1000000)⟩, ⟨467, true, (78357/500000)⟩, ⟨378, false, (425741/1000000)⟩, ⟨148, true, (100203/250000)⟩, ⟨347, false, (539707/1000000)⟩, ⟨38, true, (311931/1000000)⟩, ⟨79, true, (527/4000)⟩, ⟨689, true, (69287/500000)⟩, ⟨379, true, (42373/250000)⟩, ⟨39, true, (219891/1000000)⟩, ⟨46, true, (39827/200000)⟩, ⟨149, true, (99259/1000000)⟩, ⟨578, true, (120089/1000000)⟩, ⟨139, true, (109673/1000000)⟩, ⟨569, true, (333531/1000000)⟩, ⟨14, true, (85091/250000)⟩, ⟨37, true, (137723/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 24, 25, 27, 31, 37, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 8, 46, 50, 48, 15], ⟨369, true, (148793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [31, 8, 0, 51, 32, 19], ⟨146, false, (303533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [32, 9, 1, 52, 32], ⟨469, false, (289531/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [12, 7, 48, 49, 26, 15], ⟨36, true, (32077/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 47, 48, 45, 25], ⟨579, true, (16231/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 27, 6, 60], ⟨17, true, (80693/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 11, 8, 14, 57, 6, 26], ⟨137, true, (234597/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [32, 46, 2, 26, 65, 19, 23], ⟨37, true, (11381/40000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (11381/40000)⟩, ⟨137, true, (234597/1000000)⟩, ⟨17, true, (80693/500000)⟩, ⟨579, true, (16231/125000)⟩, ⟨36, true, (32077/250000)⟩, ⟨469, false, (289531/500000)⟩, ⟨146, false, (303533/500000)⟩, ⟨369, true, (148793/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [4, 25, 58], ⟨34, true, (420443/1000000)⟩⟩, ⟨.polynomial 0, [5, 63, 54], ⟨38, true, (78577/250000)⟩⟩, ⟨.polynomial 28, [67, 4, 53], ⟨14, true, (173693/500000)⟩⟩, ⟨.polynomial 29, [68, 24, 13], ⟨49, true, (336453/1000000)⟩⟩, ⟨.polynomial 30, [62, 58, 20], ⟨347, true, (171357/500000)⟩⟩, ⟨.polynomial 31, [43, 0, 15], ⟨379, false, (183219/500000)⟩⟩, ⟨.polynomial 32, [60, 59, 18], ⟨378, true, (142137/500000)⟩⟩, ⟨.polynomial 33, [60, 14, 29], ⟨389, true, (380367/1000000)⟩⟩]
def state18 : List Endpoint := [⟨389, true, (380367/1000000)⟩, ⟨378, true, (142137/500000)⟩, ⟨379, false, (183219/500000)⟩, ⟨347, true, (171357/500000)⟩, ⟨49, true, (336453/1000000)⟩, ⟨14, true, (173693/500000)⟩, ⟨38, true, (78577/250000)⟩, ⟨34, true, (420443/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 34, [56, 11, 21], ⟨569, true, (84283/250000)⟩⟩, ⟨.polynomial 35, [9, 62, 7, 63, 26], ⟨36, true, (13081/100000)⟩⟩, ⟨.polynomial 3, [5, 36, 66, 61, 49], ⟨479, true, (112447/1000000)⟩⟩, ⟨.polynomial 4, [78, 70, 8, 43, 51], ⟨13, true, (92107/500000)⟩⟩, ⟨.polynomial 6, [0, 38, 75, 71, 55], ⟨139, true, (109997/1000000)⟩⟩, ⟨.polynomial 7, [8, 60, 6, 2, 7], ⟨478, true, (43553/250000)⟩⟩, ⟨.polynomial 36, [69, 61, 7, 17, 8], ⟨578, true, (24867/200000)⟩⟩, ⟨.polynomial 8, [71, 64, 2, 67, 51], ⟨149, true, (993/10000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (993/10000)⟩, ⟨578, true, (24867/200000)⟩, ⟨478, true, (43553/250000)⟩, ⟨139, true, (109997/1000000)⟩, ⟨13, true, (92107/500000)⟩, ⟨479, true, (112447/1000000)⟩, ⟨36, true, (13081/100000)⟩, ⟨569, true, (84283/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 37, [3, 63, 8, 27, 10], ⟨189, true, (127711/1000000)⟩⟩, ⟨.polynomial 38, [76, 79, 35, 7, 74, 26, 52], ⟨46, true, (25909/125000)⟩⟩, ⟨.polynomial 39, [17, 78, 74, 85, 14, 50, 58], ⟨39, true, (45069/200000)⟩⟩, ⟨.polynomial 40, [66, 78, 2, 14, 30, 76, 57], ⟨178, true, (3571/25000)⟩⟩, ⟨.polynomial 10, [13, 4, 67, 79, 12, 71, 54], ⟨379, true, (170181/1000000)⟩⟩, ⟨.polynomial 11, [80, 83, 18, 74, 9, 71, 67], ⟨168, true, (136737/1000000)⟩⟩, ⟨.polynomial 12, [78, 84, 18, 75, 3, 72, 68], ⟨689, true, (70053/500000)⟩⟩, ⟨.polynomial 41, [22, 3, 20, 16, 11, 9, 62], ⟨78, true, (1089/5000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (1089/5000)⟩, ⟨689, true, (70053/500000)⟩, ⟨168, true, (136737/1000000)⟩, ⟨379, true, (170181/1000000)⟩, ⟨178, true, (3571/25000)⟩, ⟨39, true, (45069/200000)⟩, ⟨46, true, (25909/125000)⟩, ⟨189, true, (127711/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨78, true, (1089/5000)⟩, ⟨689, true, (70053/500000)⟩, ⟨168, true, (136737/1000000)⟩, ⟨379, true, (170181/1000000)⟩, ⟨178, true, (3571/25000)⟩, ⟨39, true, (45069/200000)⟩, ⟨46, true, (25909/125000)⟩, ⟨189, true, (127711/1000000)⟩, ⟨149, true, (993/10000)⟩, ⟨578, true, (24867/200000)⟩, ⟨478, true, (43553/250000)⟩, ⟨139, true, (109997/1000000)⟩, ⟨13, true, (92107/500000)⟩, ⟨479, true, (112447/1000000)⟩, ⟨36, true, (13081/100000)⟩, ⟨569, true, (84283/250000)⟩, ⟨347, true, (171357/500000)⟩, ⟨14, true, (173693/500000)⟩, ⟨34, true, (420443/1000000)⟩, ⟨37, true, (11381/40000)⟩, ⟨137, true, (234597/1000000)⟩, ⟨17, true, (80693/500000)⟩, ⟨179, true, (4807/50000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 23, 24, 25, 26, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 15, [18, 22, 17, 3, 12, 13, 30], ⟨79, true, (137199/1000000)⟩⟩, ⟨.polynomial 42, [15, 54, 45], ⟨38, true, (31681/100000)⟩⟩, ⟨.polynomial 18, [58, 1, 15], ⟨49, true, (171323/500000)⟩⟩, ⟨.polynomial 21, [32, 6, 16], ⟨347, false, (538227/1000000)⟩⟩, ⟨.polynomial 23, [46, 14, 8], ⟨148, true, (102513/250000)⟩⟩, ⟨.polynomial 24, [15, 18, 43], ⟨489, true, (379659/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [42, 52, 61, 25, 41, 34], ⟨378, false, (212469/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [42, 51, 60, 21, 63, 23, 17], ⟨467, true, (160217/1000000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (160217/1000000)⟩, ⟨378, false, (212469/500000)⟩, ⟨489, true, (379659/1000000)⟩, ⟨148, true, (102513/250000)⟩, ⟨347, false, (538227/1000000)⟩, ⟨49, true, (171323/500000)⟩, ⟨38, true, (31681/100000)⟩, ⟨79, true, (137199/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [43, 52, 61, 22, 5, 55, 2], ⟨469, true, (417153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [44, 53, 62, 23, 30, 29, 13], ⟨167, true, (40803/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [45, 54, 63, 24, 9, 13, 48], ⟨679, true, (115417/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [45, 53, 32, 67, 64, 52, 13], ⟨678, true, (98401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [44, 21, 12, 67, 66, 52, 19], ⟨179, true, (48341/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [43, 55, 33, 29, 60, 21], ⟨479, true, (112463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 6, 59, 63, 26, 31, 35], ⟨16, true, (626/3125)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [11, 7, 60, 64, 65, 35], ⟨136, true, (160451/1000000)⟩⟩]
def state22 : List Endpoint := [⟨136, true, (160451/1000000)⟩, ⟨16, true, (626/3125)⟩, ⟨479, true, (112463/1000000)⟩, ⟨179, true, (48341/500000)⟩, ⟨678, true, (98401/1000000)⟩, ⟨679, true, (115417/1000000)⟩, ⟨167, true, (40803/250000)⟩, ⟨469, true, (417153/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [12, 8, 61, 65, 63, 19], ⟨369, true, (149321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [46, 8, 0, 66, 47, 25], ⟨146, false, (303249/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [47, 9, 1, 67, 47], ⟨469, false, (289267/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [12, 7, 63, 64, 38, 17], ⟨36, true, (26321/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 62, 63, 60, 35], ⟨579, true, (26087/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 7, 13, 38, 6, 75], ⟨17, true, (41153/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 11, 8, 14, 72, 6, 33], ⟨137, true, (29539/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [47, 61, 2, 32, 80, 21, 28], ⟨37, true, (289219/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (289219/1000000)⟩, ⟨137, true, (29539/125000)⟩, ⟨17, true, (41153/250000)⟩, ⟨579, true, (26087/200000)⟩, ⟨36, true, (26321/200000)⟩, ⟨469, false, (289267/500000)⟩, ⟨146, false, (303249/500000)⟩, ⟨369, true, (149321/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [4, 30, 73], ⟨34, true, (431877/1000000)⟩⟩, ⟨.polynomial 0, [5, 78, 69], ⟨38, true, (63521/200000)⟩⟩, ⟨.polynomial 28, [82, 4, 68], ⟨14, true, (87653/250000)⟩⟩, ⟨.polynomial 29, [83, 26, 13], ⟨49, true, (171331/500000)⟩⟩, ⟨.polynomial 30, [77, 73, 20], ⟨347, true, (346217/1000000)⟩⟩, ⟨.polynomial 31, [58, 0, 15], ⟨379, false, (14487/40000)⟩⟩, ⟨.polynomial 32, [75, 74, 18], ⟨378, true, (284401/1000000)⟩⟩, ⟨.polynomial 33, [75, 14, 32], ⟨389, true, (382427/1000000)⟩⟩]
def state24 : List Endpoint := [⟨389, true, (382427/1000000)⟩, ⟨378, true, (284401/1000000)⟩, ⟨379, false, (14487/40000)⟩, ⟨347, true, (346217/1000000)⟩, ⟨49, true, (171331/500000)⟩, ⟨14, true, (87653/250000)⟩, ⟨38, true, (63521/200000)⟩, ⟨34, true, (431877/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨389, true, (382427/1000000)⟩, ⟨378, true, (284401/1000000)⟩, ⟨379, false, (14487/40000)⟩, ⟨347, true, (346217/1000000)⟩, ⟨49, true, (171331/500000)⟩, ⟨14, true, (87653/250000)⟩, ⟨38, true, (63521/200000)⟩, ⟨34, true, (431877/1000000)⟩, ⟨37, true, (289219/1000000)⟩, ⟨137, true, (29539/125000)⟩, ⟨17, true, (41153/250000)⟩, ⟨579, true, (26087/200000)⟩, ⟨16, true, (626/3125)⟩, ⟨179, true, (48341/500000)⟩, ⟨679, true, (115417/1000000)⟩, ⟨378, false, (212469/500000)⟩, ⟨148, true, (102513/250000)⟩, ⟨149, true, (993/10000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 19, 21, 25, 27, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 34, [34, 11, 14], ⟨569, true, (84713/250000)⟩⟩, ⟨.polynomial 35, [9, 40, 7, 41, 16], ⟨36, true, (66403/500000)⟩⟩, ⟨.polynomial 3, [5, 19, 44, 39, 27], ⟨479, true, (5643/50000)⟩⟩, ⟨.polynomial 4, [56, 48, 8, 21, 29], ⟨13, true, (185241/1000000)⟩⟩, ⟨.polynomial 6, [0, 21, 53, 49, 33], ⟨139, true, (110143/1000000)⟩⟩, ⟨.polynomial 7, [8, 38, 6, 2, 7], ⟨478, true, (88763/500000)⟩⟩, ⟨.polynomial 36, [47, 39, 7, 17, 8], ⟨578, true, (25261/200000)⟩⟩, ⟨.polynomial 8, [49, 42, 2, 45, 29], ⟨149, true, (49659/500000)⟩⟩]
def state25 : List Endpoint := [⟨149, true, (49659/500000)⟩, ⟨578, true, (25261/200000)⟩, ⟨478, true, (88763/500000)⟩, ⟨139, true, (110143/1000000)⟩, ⟨13, true, (185241/1000000)⟩, ⟨479, true, (5643/50000)⟩, ⟨36, true, (66403/500000)⟩, ⟨569, true, (84713/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [3, 41, 8, 21, 10], ⟨189, true, (13037/100000)⟩⟩, ⟨.polynomial 38, [54, 57, 25, 7, 52, 21, 30], ⟨46, true, (26403/125000)⟩⟩, ⟨.polynomial 39, [17, 56, 52, 63, 14, 28, 36], ⟨39, true, (114267/500000)⟩⟩, ⟨.polynomial 40, [44, 56, 2, 14, 24, 54, 35], ⟨178, true, (18071/125000)⟩⟩, ⟨.polynomial 10, [13, 4, 45, 57, 12, 49, 32], ⟨379, true, (170459/1000000)⟩⟩, ⟨.polynomial 11, [58, 61, 18, 52, 9, 49, 45], ⟨168, true, (34303/250000)⟩⟩, ⟨.polynomial 12, [56, 62, 18, 53, 3, 50, 46], ⟨689, true, (28231/200000)⟩⟩, ⟨.polynomial 41, [22, 3, 20, 16, 11, 9, 40], ⟨78, true, (222517/1000000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (222517/1000000)⟩, ⟨689, true, (28231/200000)⟩, ⟨168, true, (34303/250000)⟩, ⟨379, true, (170459/1000000)⟩, ⟨178, true, (18071/125000)⟩, ⟨39, true, (114267/500000)⟩, ⟨46, true, (26403/125000)⟩, ⟨189, true, (13037/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 15, [23, 29, 21, 3, 12, 13, 41], ⟨79, true, (34919/250000)⟩⟩, ⟨.polynomial 42, [15, 65, 56], ⟨38, true, (159403/500000)⟩⟩, ⟨.polynomial 18, [69, 1, 15], ⟨49, true, (5399/15625)⟩⟩, ⟨.polynomial 45, [44, 22, 56], ⟨137, false, (218639/500000)⟩⟩, ⟨.polynomial 21, [44, 7, 17], ⟨347, false, (8399/15625)⟩⟩, ⟨.polynomial 23, [58, 15, 9], ⟨148, true, (207547/500000)⟩⟩, ⟨.polynomial 24, [16, 19, 55], ⟨489, true, (191693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [54, 64, 73, 31, 53, 46], ⟨378, false, (424523/1000000)⟩⟩]
def state27 : List Endpoint := [⟨378, false, (424523/1000000)⟩, ⟨489, true, (191693/500000)⟩, ⟨148, true, (207547/500000)⟩, ⟨347, false, (8399/15625)⟩, ⟨137, false, (218639/500000)⟩, ⟨49, true, (5399/15625)⟩, ⟨38, true, (159403/500000)⟩, ⟨79, true, (34919/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 63, 72, 22, 75, 27, 18], ⟨467, true, (8103/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 64, 73, 23, 6, 67, 2], ⟨469, true, (419877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 65, 74, 24, 36, 35, 14], ⟨167, true, (82607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [57, 66, 75, 25, 10, 14, 60], ⟨679, true, (57963/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [57, 65, 38, 79, 76, 64, 14], ⟨678, true, (4923/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [56, 22, 13, 79, 78, 64, 20], ⟨179, true, (19393/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [55, 67, 39, 33, 72, 22], ⟨479, true, (112867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 6, 71, 75, 27, 36, 41], ⟨16, true, (203011/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (203011/1000000)⟩, ⟨479, true, (112867/1000000)⟩, ⟨179, true, (19393/200000)⟩, ⟨678, true, (4923/50000)⟩, ⟨679, true, (57963/500000)⟩, ⟨167, true, (82607/500000)⟩, ⟨469, true, (419877/1000000)⟩, ⟨467, true, (8103/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 7, 72, 76, 74, 19], ⟨369, true, (149561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [57, 7, 0, 77, 58, 25], ⟨146, false, (3789/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [58, 8, 1, 78, 58], ⟨469, false, (289147/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [59, 4, 22, 38, 59], ⟨347, false, (537529/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [12, 7, 75, 76, 44, 18], ⟨36, true, (133199/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 10, 12, 74, 75, 72, 36], ⟨579, true, (65357/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 10, 7, 13, 43, 6, 87], ⟨17, true, (5191/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 72, 1, 32, 91, 21, 28], ⟨37, true, (291793/1000000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (291793/1000000)⟩, ⟨17, true, (5191/31250)⟩, ⟨579, true, (65357/500000)⟩, ⟨36, true, (133199/1000000)⟩, ⟨347, false, (537529/1000000)⟩, ⟨469, false, (289147/500000)⟩, ⟨146, false, (3789/6250)⟩, ⟨369, true, (149561/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨37, true, (291793/1000000)⟩, ⟨17, true, (5191/31250)⟩, ⟨579, true, (65357/500000)⟩, ⟨36, true, (133199/1000000)⟩, ⟨347, false, (537529/1000000)⟩, ⟨469, false, (289147/500000)⟩, ⟨146, false, (3789/6250)⟩, ⟨369, true, (149561/1000000)⟩, ⟨16, true, (203011/1000000)⟩, ⟨479, true, (112867/1000000)⟩, ⟨179, true, (19393/200000)⟩, ⟨678, true, (4923/50000)⟩, ⟨679, true, (57963/500000)⟩, ⟨167, true, (82607/500000)⟩, ⟨467, true, (8103/50000)⟩, ⟨378, false, (424523/1000000)⟩, ⟨148, true, (207547/500000)⟩, ⟨137, false, (218639/500000)⟩, ⟨79, true, (34919/250000)⟩, ⟨689, true, (28231/200000)⟩, ⟨379, true, (170459/1000000)⟩, ⟨46, true, (26403/125000)⟩, ⟨149, true, (49659/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 23, 25, 27, 30, 32, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 44, [3, 21, 48], ⟨34, true, (437423/1000000)⟩⟩, ⟨.polynomial 0, [4, 53, 44], ⟨38, true, (319199/1000000)⟩⟩, ⟨.polynomial 28, [57, 3, 43], ⟨14, true, (22007/62500)⟩⟩, ⟨.polynomial 29, [58, 21, 12], ⟨49, true, (345543/1000000)⟩⟩, ⟨.polynomial 30, [52, 48, 18], ⟨347, true, (17403/50000)⟩⟩, ⟨.polynomial 31, [33, 0, 14], ⟨379, false, (44991/125000)⟩⟩, ⟨.polynomial 32, [50, 49, 17], ⟨378, true, (14223/50000)⟩⟩, ⟨.polynomial 33, [50, 14, 26], ⟨389, true, (95929/250000)⟩⟩]
def state30 : List Endpoint := [⟨389, true, (95929/250000)⟩, ⟨378, true, (14223/50000)⟩, ⟨379, false, (44991/125000)⟩, ⟨347, true, (17403/50000)⟩, ⟨49, true, (345543/1000000)⟩, ⟨14, true, (22007/62500)⟩, ⟨38, true, (319199/1000000)⟩, ⟨34, true, (437423/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 34, [46, 10, 20], ⟨569, true, (8491/25000)⟩⟩, ⟨.polynomial 35, [9, 52, 7, 53, 24], ⟨36, true, (133849/1000000)⟩⟩, ⟨.polynomial 46, [58, 30, 56, 54, 14], ⟨369, true, (149563/1000000)⟩⟩, ⟨.polynomial 4, [68, 60, 8, 34, 41], ⟨13, true, (92859/500000)⟩⟩, ⟨.polynomial 6, [0, 34, 65, 61, 45], ⟨139, true, (11021/100000)⟩⟩, ⟨.polynomial 47, [8, 23, 33, 54, 30], ⟨479, true, (56717/500000)⟩⟩, ⟨.polynomial 7, [9, 51, 7, 0, 8], ⟨478, true, (179583/1000000)⟩⟩, ⟨.polynomial 36, [60, 52, 8, 17, 9], ⟨578, true, (15917/125000)⟩⟩]
def state31 : List Endpoint := [⟨578, true, (15917/125000)⟩, ⟨478, true, (179583/1000000)⟩, ⟨479, true, (56717/500000)⟩, ⟨139, true, (11021/100000)⟩, ⟨13, true, (92859/500000)⟩, ⟨369, true, (149563/1000000)⟩, ⟨36, true, (133849/1000000)⟩, ⟨569, true, (8491/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 8, [62, 55, 3, 58, 42], ⟨149, true, (49663/500000)⟩⟩, ⟨.polynomial 37, [4, 54, 9, 27, 11], ⟨189, true, (2637/20000)⟩⟩, ⟨.polynomial 38, [67, 70, 34, 8, 65, 26, 43], ⟨46, true, (2133/10000)⟩⟩, ⟨.polynomial 39, [18, 69, 65, 76, 15, 42, 49], ⟨39, true, (5751/25000)⟩⟩, ⟨.polynomial 40, [57, 69, 2, 15, 30, 67, 48], ⟨178, true, (1819/12500)⟩⟩, ⟨.polynomial 48, [65, 4, 33, 70, 10, 62, 27], ⟨379, true, (21361/125000)⟩⟩, ⟨.polynomial 49, [70, 32, 11, 63, 68, 35, 27], ⟨137, true, (59479/250000)⟩⟩, ⟨.polynomial 12, [69, 75, 19, 66, 3, 63, 59], ⟨689, true, (35411/250000)⟩⟩]
def state32 : List Endpoint := [⟨689, true, (35411/250000)⟩, ⟨137, true, (59479/250000)⟩, ⟨379, true, (21361/125000)⟩, ⟨178, true, (1819/12500)⟩, ⟨39, true, (5751/25000)⟩, ⟨46, true, (2133/10000)⟩, ⟨189, true, (2637/20000)⟩, ⟨149, true, (49663/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [23, 3, 21, 17, 12, 9, 53], ⟨78, true, (4499/20000)⟩⟩, ⟨.polynomial 15, [24, 35, 22, 3, 13, 11, 54], ⟨79, true, (141077/1000000)⟩⟩, ⟨.polynomial 42, [16, 78, 69], ⟨38, true, (319849/1000000)⟩⟩, ⟨.polynomial 18, [82, 1, 13], ⟨49, true, (347511/1000000)⟩⟩, ⟨.polynomial 45, [57, 23, 69], ⟨137, false, (87087/200000)⟩⟩, ⟨.polynomial 21, [57, 7, 15], ⟨347, false, (536533/1000000)⟩⟩, ⟨.polynomial 23, [71, 15, 9], ⟨148, true, (418103/1000000)⟩⟩, ⟨.polynomial 24, [16, 17, 68], ⟨489, true, (386017/1000000)⟩⟩]
def state33 : List Endpoint := [⟨489, true, (386017/1000000)⟩, ⟨148, true, (418103/1000000)⟩, ⟨347, false, (536533/1000000)⟩, ⟨137, false, (87087/200000)⟩, ⟨49, true, (347511/1000000)⟩, ⟨38, true, (319849/1000000)⟩, ⟨79, true, (141077/1000000)⟩, ⟨78, true, (4499/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [67, 77, 86, 32, 66, 59], ⟨378, false, (84859/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 76, 85, 23, 88, 28, 18], ⟨467, true, (81561/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [68, 77, 86, 24, 6, 80, 2], ⟨469, true, (21087/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 78, 87, 25, 36, 12, 14], ⟨167, true, (41597/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [70, 79, 88, 26, 10, 14, 73], ⟨679, true, (14533/125000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [69, 23, 11, 92, 89, 77, 13], ⟨678, true, (98511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 22, 13, 92, 91, 77, 20], ⟨179, true, (48561/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [9, 5, 83, 87, 27, 36, 40], ⟨16, true, (204313/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (204313/1000000)⟩, ⟨179, true, (48561/500000)⟩, ⟨678, true, (98511/1000000)⟩, ⟨679, true, (14533/125000)⟩, ⟨167, true, (41597/250000)⟩, ⟨469, true, (21087/50000)⟩, ⟨467, true, (81561/500000)⟩, ⟨378, false, (84859/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨16, true, (204313/1000000)⟩, ⟨179, true, (48561/500000)⟩, ⟨678, true, (98511/1000000)⟩, ⟨679, true, (14533/125000)⟩, ⟨167, true, (41597/250000)⟩, ⟨469, true, (21087/50000)⟩, ⟨467, true, (81561/500000)⟩, ⟨378, false, (84859/200000)⟩, ⟨148, true, (418103/1000000)⟩, ⟨347, false, (536533/1000000)⟩, ⟨137, false, (87087/200000)⟩, ⟨49, true, (347511/1000000)⟩, ⟨38, true, (319849/1000000)⟩, ⟨689, true, (35411/250000)⟩, ⟨379, true, (21361/125000)⟩, ⟨39, true, (5751/25000)⟩, ⟨46, true, (2133/10000)⟩, ⟨149, true, (49663/500000)⟩, ⟨578, true, (15917/125000)⟩, ⟨479, true, (56717/500000)⟩, ⟨569, true, (8491/25000)⟩, ⟨14, true, (22007/62500)⟩, ⟨37, true, (291793/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 18, 20, 21, 23, 24, 26, 31, 37, 40, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [9, 6, 44, 48, 46, 14], ⟨369, true, (29983/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [29, 6, 0, 49, 29], ⟨369, false, (61223/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [30, 7, 1, 50, 31, 19], ⟨146, false, (605861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [31, 8, 2, 51, 31], ⟨469, false, (28897/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [11, 6, 47, 48, 26, 16], ⟨36, true, (8379/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 9, 11, 46, 47, 44, 25], ⟨579, true, (130859/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 9, 25, 12, 27, 6, 59], ⟨17, true, (166973/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [31, 44, 1, 25, 63, 19, 22], ⟨37, true, (293029/1000000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (293029/1000000)⟩, ⟨17, true, (166973/1000000)⟩, ⟨579, true, (130859/1000000)⟩, ⟨36, true, (8379/62500)⟩, ⟨469, false, (28897/50000)⟩, ⟨146, false, (605861/1000000)⟩, ⟨369, false, (61223/200000)⟩, ⟨369, true, (29983/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [3, 24, 56], ⟨34, true, (110091/250000)⟩⟩, ⟨.polynomial 0, [4, 61, 52], ⟨38, true, (5001/15625)⟩⟩, ⟨.polynomial 28, [65, 3, 51], ⟨14, true, (352973/1000000)⟩⟩, ⟨.polynomial 30, [59, 55, 17], ⟨347, true, (174561/500000)⟩⟩, ⟨.polynomial 31, [40, 0, 31], ⟨379, false, (358299/1000000)⟩⟩, ⟨.polynomial 32, [57, 56, 15], ⟨378, true, (284511/1000000)⟩⟩, ⟨.polynomial 33, [57, 13, 27], ⟨389, true, (384559/1000000)⟩⟩, ⟨.polynomial 34, [53, 9, 18], ⟨569, true, (340123/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (340123/1000000)⟩, ⟨389, true, (384559/1000000)⟩, ⟨378, true, (284511/1000000)⟩, ⟨379, false, (358299/1000000)⟩, ⟨347, true, (174561/500000)⟩, ⟨14, true, (352973/1000000)⟩, ⟨38, true, (5001/15625)⟩, ⟨34, true, (110091/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 35, [8, 59, 6, 60, 23], ⟨36, true, (67191/500000)⟩⟩, ⟨.polynomial 4, [74, 66, 6, 40, 47], ⟨13, true, (23249/125000)⟩⟩, ⟨.polynomial 6, [0, 35, 71, 67, 51], ⟨139, true, (13781/125000)⟩⟩, ⟨.polynomial 50, [67, 22, 63, 24, 17], ⟨467, true, (163449/1000000)⟩⟩, ⟨.polynomial 47, [8, 21, 34, 61, 30], ⟨479, true, (1787/15625)⟩⟩, ⟨.polynomial 7, [9, 58, 7, 0, 8], ⟨478, true, (181433/1000000)⟩⟩, ⟨.polynomial 36, [67, 59, 8, 16, 9], ⟨578, true, (8003/62500)⟩⟩, ⟨.polynomial 8, [69, 62, 4, 65, 49], ⟨149, true, (99331/1000000)⟩⟩]
def state37 : List Endpoint := [⟨149, true, (99331/1000000)⟩, ⟨578, true, (8003/62500)⟩, ⟨478, true, (181433/1000000)⟩, ⟨479, true, (1787/15625)⟩, ⟨467, true, (163449/1000000)⟩, ⟨139, true, (13781/125000)⟩, ⟨13, true, (23249/125000)⟩, ⟨36, true, (67191/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [5, 61, 9, 25, 11], ⟨189, true, (16607/125000)⟩⟩, ⟨.polynomial 38, [74, 77, 33, 8, 72, 25, 50], ⟨46, true, (107223/500000)⟩⟩, ⟨.polynomial 39, [17, 76, 72, 83, 37, 49, 56], ⟨39, true, (115489/500000)⟩⟩, ⟨.polynomial 40, [64, 76, 2, 15, 28, 74, 55], ⟨178, true, (146137/1000000)⟩⟩, ⟨.polynomial 48, [72, 4, 31, 77, 27, 69, 25], ⟨379, true, (171437/1000000)⟩⟩, ⟨.polynomial 49, [77, 30, 28, 70, 75, 33, 25], ⟨137, true, (239553/1000000)⟩⟩, ⟨.polynomial 12, [76, 82, 41, 73, 3, 70, 66], ⟨689, true, (8873/62500)⟩⟩, ⟨.polynomial 41, [22, 3, 20, 17, 13, 9, 60], ⟨78, true, (3539/15625)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (3539/15625)⟩, ⟨689, true, (8873/62500)⟩, ⟨137, true, (239553/1000000)⟩, ⟨379, true, (171437/1000000)⟩, ⟨178, true, (146137/1000000)⟩, ⟨39, true, (115489/500000)⟩, ⟨46, true, (107223/500000)⟩, ⟨189, true, (16607/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨78, true, (3539/15625)⟩, ⟨689, true, (8873/62500)⟩, ⟨137, true, (239553/1000000)⟩, ⟨379, true, (171437/1000000)⟩, ⟨178, true, (146137/1000000)⟩, ⟨39, true, (115489/500000)⟩, ⟨46, true, (107223/500000)⟩, ⟨189, true, (16607/125000)⟩, ⟨149, true, (99331/1000000)⟩, ⟨578, true, (8003/62500)⟩, ⟨478, true, (181433/1000000)⟩, ⟨479, true, (1787/15625)⟩, ⟨467, true, (163449/1000000)⟩, ⟨13, true, (23249/125000)⟩, ⟨36, true, (67191/500000)⟩, ⟨569, true, (340123/1000000)⟩, ⟨14, true, (352973/1000000)⟩, ⟨34, true, (110091/250000)⟩, ⟨37, true, (293029/1000000)⟩, ⟨17, true, (166973/1000000)⟩, ⟨179, true, (48561/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 21, 23, 24, 25, 33, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 15, [17, 20, 16, 3, 13, 11, 27], ⟨79, true, (142103/1000000)⟩⟩, ⟨.polynomial 42, [15, 51, 42], ⟨38, true, (160191/500000)⟩⟩, ⟨.polynomial 18, [55, 1, 13], ⟨49, true, (349471/1000000)⟩⟩, ⟨.polynomial 20, [49, 45, 15], ⟨347, true, (349449/1000000)⟩⟩, ⟨.polynomial 21, [30, 7, 15], ⟨347, false, (10701/20000)⟩⟩, ⟨.polynomial 23, [44, 15, 9], ⟨148, true, (42057/100000)⟩⟩, ⟨.polynomial 24, [16, 17, 41], ⟨489, true, (388801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [40, 50, 59, 25, 39, 32], ⟨378, false, (212093/500000)⟩⟩]
def state39 : List Endpoint := [⟨378, false, (212093/500000)⟩, ⟨489, true, (388801/1000000)⟩, ⟨148, true, (42057/100000)⟩, ⟨347, false, (10701/20000)⟩, ⟨347, true, (349449/1000000)⟩, ⟨49, true, (349471/1000000)⟩, ⟨38, true, (160191/500000)⟩, ⟨79, true, (142103/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [40, 49, 58, 22, 61, 4, 18], ⟨467, true, (40991/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [41, 50, 59, 23, 6, 53, 2], ⟨469, true, (423599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [42, 51, 60, 24, 29, 12, 14], ⟨167, true, (83619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [43, 52, 61, 25, 10, 14, 46], ⟨679, true, (23311/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [42, 23, 11, 65, 62, 50, 13], ⟨678, true, (98547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [42, 22, 13, 65, 64, 50, 20], ⟨179, true, (24307/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [41, 53, 16, 10, 41], ⟨137, false, (217023/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 6, 57, 61, 28, 31, 34], ⟨16, true, (20513/100000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (20513/100000)⟩, ⟨137, false, (217023/500000)⟩, ⟨179, true, (24307/250000)⟩, ⟨678, true, (98547/1000000)⟩, ⟨679, true, (23311/200000)⟩, ⟨167, true, (83619/500000)⟩, ⟨469, true, (423599/1000000)⟩, ⟨467, true, (40991/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [11, 7, 58, 62, 60, 19], ⟨369, true, (75213/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [43, 7, 0, 63, 43], ⟨369, false, (4754/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [44, 8, 1, 64, 45, 26], ⟨146, false, (121063/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [45, 9, 2, 65, 45], ⟨469, false, (577429/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [12, 7, 61, 62, 38, 18], ⟨36, true, (67243/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 12, 60, 61, 58, 36], ⟨579, true, (130967/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 33, 13, 38, 6, 73], ⟨17, true, (41921/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 58, 1, 32, 77, 21, 28], ⟨37, true, (293779/1000000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (293779/1000000)⟩, ⟨17, true, (41921/250000)⟩, ⟨579, true, (130967/1000000)⟩, ⟨36, true, (67243/500000)⟩, ⟨469, false, (577429/1000000)⟩, ⟨146, false, (121063/200000)⟩, ⟨369, false, (4754/15625)⟩, ⟨369, true, (75213/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [3, 30, 70], ⟨34, true, (110483/250000)⟩⟩, ⟨.polynomial 0, [4, 75, 66], ⟨38, true, (160243/500000)⟩⟩, ⟨.polynomial 28, [79, 3, 65], ⟨14, true, (88421/250000)⟩⟩, ⟨.polynomial 30, [73, 69, 18], ⟨347, true, (87491/250000)⟩⟩, ⟨.polynomial 31, [54, 0, 39], ⟨379, false, (356523/1000000)⟩⟩, ⟨.polynomial 32, [71, 70, 16], ⟨378, true, (284547/1000000)⟩⟩, ⟨.polynomial 33, [71, 13, 31], ⟨389, true, (192697/500000)⟩⟩, ⟨.polynomial 34, [67, 9, 19], ⟨569, true, (170261/500000)⟩⟩]
def state42 : List Endpoint := [⟨569, true, (170261/500000)⟩, ⟨389, true, (192697/500000)⟩, ⟨378, true, (284547/1000000)⟩, ⟨379, false, (356523/1000000)⟩, ⟨347, true, (87491/250000)⟩, ⟨14, true, (88421/250000)⟩, ⟨38, true, (160243/500000)⟩, ⟨34, true, (110483/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 35, [8, 73, 6, 74, 24], ⟨36, true, (134673/1000000)⟩⟩, ⟨.polynomial 4, [88, 80, 6, 54, 61], ⟨13, true, (93109/500000)⟩⟩, ⟨.polynomial 6, [0, 42, 85, 81, 65], ⟨139, true, (110279/1000000)⟩⟩, ⟨.polynomial 50, [81, 23, 77, 25, 17], ⟨467, true, (33021/200000)⟩⟩, ⟨.polynomial 47, [8, 22, 39, 75, 21], ⟨479, true, (921/8000)⟩⟩, ⟨.polynomial 7, [9, 72, 7, 0, 8], ⟨478, true, (45793/250000)⟩⟩, ⟨.polynomial 36, [81, 73, 8, 16, 9], ⟨578, true, (64393/500000)⟩⟩, ⟨.polynomial 8, [83, 76, 4, 79, 63], ⟨149, true, (49667/500000)⟩⟩]
def state43 : List Endpoint := [⟨149, true, (49667/500000)⟩, ⟨578, true, (64393/500000)⟩, ⟨478, true, (45793/250000)⟩, ⟨479, true, (921/8000)⟩, ⟨467, true, (33021/200000)⟩, ⟨139, true, (110279/1000000)⟩, ⟨13, true, (93109/500000)⟩, ⟨36, true, (134673/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨149, true, (49667/500000)⟩, ⟨578, true, (64393/500000)⟩, ⟨478, true, (45793/250000)⟩, ⟨479, true, (921/8000)⟩, ⟨467, true, (33021/200000)⟩, ⟨139, true, (110279/1000000)⟩, ⟨13, true, (93109/500000)⟩, ⟨36, true, (134673/1000000)⟩, ⟨569, true, (170261/500000)⟩, ⟨389, true, (192697/500000)⟩, ⟨378, true, (284547/1000000)⟩, ⟨379, false, (356523/1000000)⟩, ⟨347, true, (87491/250000)⟩, ⟨14, true, (88421/250000)⟩, ⟨34, true, (110483/250000)⟩, ⟨37, true, (293779/1000000)⟩, ⟨17, true, (41921/250000)⟩, ⟨469, false, (577429/1000000)⟩, ⟨146, false, (121063/200000)⟩, ⟨369, true, (75213/500000)⟩, ⟨16, true, (20513/100000)⟩, ⟨179, true, (24307/250000)⟩, ⟨679, true, (23311/200000)⟩, ⟨167, true, (83619/500000)⟩, ⟨148, true, (42057/100000)⟩, ⟨49, true, (349471/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨138, false, (8177310474481/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 23, 24, 26, 28, 29, 34, 37, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 37, [5, 40, 9, 21, 11], ⟨189, true, (33467/250000)⟩⟩, ⟨.polynomial 38, [53, 56, 25, 8, 51, 21, 29], ⟨46, true, (215259/1000000)⟩⟩, ⟨.polynomial 39, [16, 55, 51, 62, 27, 28, 35], ⟨39, true, (28971/125000)⟩⟩, ⟨.polynomial 40, [43, 55, 2, 15, 24, 53, 34], ⟨178, true, (36679/250000)⟩⟩, ⟨.polynomial 48, [51, 4, 26, 56, 23, 48, 22], ⟨379, true, (43001/250000)⟩⟩, ⟨.polynomial 49, [56, 26, 24, 49, 54, 28, 22], ⟨137, true, (120443/500000)⟩⟩, ⟨.polynomial 12, [55, 61, 31, 52, 3, 49, 45], ⟨689, true, (5691/40000)⟩⟩, ⟨.polynomial 41, [21, 3, 20, 17, 13, 9, 39], ⟨78, true, (227711/1000000)⟩⟩]
def state44 : List Endpoint := [⟨78, true, (227711/1000000)⟩, ⟨689, true, (5691/40000)⟩, ⟨137, true, (120443/500000)⟩, ⟨379, true, (43001/250000)⟩, ⟨178, true, (36679/250000)⟩, ⟨39, true, (28971/125000)⟩, ⟨46, true, (215259/1000000)⟩, ⟨189, true, (33467/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 15, [22, 29, 21, 3, 14, 11, 40], ⟨79, true, (142889/1000000)⟩⟩, ⟨.polynomial 42, [16, 64, 55], ⟨38, true, (320673/1000000)⟩⟩, ⟨.polynomial 18, [68, 1, 13], ⟨49, true, (175507/500000)⟩⟩, ⟨.polynomial 20, [62, 58, 15], ⟨347, true, (70221/200000)⟩⟩, ⟨.polynomial 21, [43, 7, 15], ⟨347, false, (266863/500000)⟩⟩, ⟨.polynomial 21, [1, 44, 16], ⟨379, false, (2837/8000)⟩⟩, ⟨.polynomial 24, [16, 17, 54], ⟨489, true, (391297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [53, 63, 72, 30, 52, 45], ⟨378, false, (424119/1000000)⟩⟩]
def state45 : List Endpoint := [⟨378, false, (424119/1000000)⟩, ⟨489, true, (391297/1000000)⟩, ⟨379, false, (2837/8000)⟩, ⟨347, false, (266863/500000)⟩, ⟨347, true, (70221/200000)⟩, ⟨49, true, (175507/500000)⟩, ⟨38, true, (320673/1000000)⟩, ⟨79, true, (142889/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [53, 62, 71, 23, 5, 65, 1], ⟨469, true, (212567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 63, 72, 24, 33, 11, 13], ⟨167, true, (167981/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [55, 64, 73, 25, 9, 13, 58], ⟨679, true, (23361/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [54, 22, 10, 77, 74, 62, 12], ⟨678, true, (49291/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [54, 21, 12, 77, 76, 62, 19], ⟨179, true, (12167/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [53, 65, 15, 9, 53], ⟨137, false, (43239/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [9, 26, 69, 73, 28, 35, 38], ⟨16, true, (205827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [10, 27, 70, 74, 72, 18], ⟨369, true, (75449/500000)⟩⟩]
def state46 : List Endpoint := [⟨369, true, (75449/500000)⟩, ⟨16, true, (205827/1000000)⟩, ⟨137, false, (43239/100000)⟩, ⟨179, true, (12167/125000)⟩, ⟨678, true, (49291/500000)⟩, ⟨679, true, (23361/200000)⟩, ⟨167, true, (167981/1000000)⟩, ⟨469, true, (212567/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [55, 7, 0, 75, 55], ⟨369, false, (302721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [56, 8, 1, 76, 57, 25], ⟨146, false, (60481/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [57, 9, 2, 77, 57], ⟨469, false, (576957/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [11, 7, 73, 74, 42, 17], ⟨36, true, (26947/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 32, 72, 73, 70, 36], ⟨579, true, (6553/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 32, 33, 42, 6, 85], ⟨17, true, (5259/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 70, 1, 31, 89, 20, 27], ⟨37, true, (294381/1000000)⟩⟩, ⟨.polynomial 44, [3, 29, 82], ⟨34, true, (221497/500000)⟩⟩]
def state47 : List Endpoint := [⟨34, true, (221497/500000)⟩, ⟨37, true, (294381/1000000)⟩, ⟨17, true, (5259/31250)⟩, ⟨579, true, (6553/50000)⟩, ⟨36, true, (26947/200000)⟩, ⟨469, false, (576957/1000000)⟩, ⟨146, false, (60481/100000)⟩, ⟨369, false, (302721/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨34, true, (221497/500000)⟩, ⟨37, true, (294381/1000000)⟩, ⟨17, true, (5259/31250)⟩, ⟨579, true, (6553/50000)⟩, ⟨36, true, (26947/200000)⟩, ⟨469, false, (576957/1000000)⟩, ⟨146, false, (60481/100000)⟩, ⟨369, false, (302721/1000000)⟩, ⟨369, true, (75449/500000)⟩, ⟨137, false, (43239/100000)⟩, ⟨179, true, (12167/125000)⟩, ⟨678, true, (49291/500000)⟩, ⟨679, true, (23361/200000)⟩, ⟨167, true, (167981/1000000)⟩, ⟨469, true, (212567/500000)⟩, ⟨378, false, (424119/1000000)⟩, ⟨379, false, (2837/8000)⟩, ⟨347, true, (70221/200000)⟩, ⟨49, true, (175507/500000)⟩, ⟨689, true, (5691/40000)⟩, ⟨379, true, (43001/250000)⟩, ⟨149, true, (49667/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (42599/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (5171462819/6300100000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (25176966043/50000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3282247641/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 25, 27, 32, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 0, [4, 50, 41], ⟨38, true, (64147/200000)⟩⟩, ⟨.polynomial 28, [54, 3, 40], ⟨14, true, (22143/62500)⟩⟩, ⟨.polynomial 32, [44, 43, 13], ⟨378, true, (142291/500000)⟩⟩, ⟨.polynomial 33, [44, 11, 22], ⟨389, true, (386173/1000000)⟩⟩, ⟨.polynomial 34, [40, 7, 16], ⟨569, true, (68173/200000)⟩⟩, ⟨.polynomial 35, [6, 46, 4, 47, 20], ⟨36, true, (134881/1000000)⟩⟩, ⟨.polynomial 4, [61, 53, 4, 28, 34], ⟨13, true, (186411/1000000)⟩⟩, ⟨.polynomial 6, [0, 28, 58, 54, 38], ⟨139, true, (22061/200000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (22061/200000)⟩, ⟨13, true, (186411/1000000)⟩, ⟨36, true, (134881/1000000)⟩, ⟨569, true, (68173/200000)⟩, ⟨389, true, (386173/1000000)⟩, ⟨378, true, (142291/500000)⟩, ⟨14, true, (22143/62500)⟩, ⟨38, true, (64147/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 50, [54, 20, 50, 22, 15], ⟨467, true, (166491/1000000)⟩⟩, ⟨.polynomial 47, [26, 19, 29, 48, 18], ⟨479, true, (116033/1000000)⟩⟩, ⟨.polynomial 7, [27, 45, 7, 0, 26], ⟨478, true, (185191/1000000)⟩⟩, ⟨.polynomial 36, [54, 46, 8, 14, 27], ⟨578, true, (129563/1000000)⟩⟩, ⟨.polynomial 8, [56, 49, 4, 52, 36], ⟨149, true, (49669/500000)⟩⟩, ⟨.polynomial 37, [5, 48, 9, 23, 29], ⟨189, true, (67461/500000)⟩⟩, ⟨.polynomial 39, [14, 62, 58, 69, 32, 36, 42], ⟨39, true, (58093/250000)⟩⟩, ⟨.polynomial 40, [50, 62, 1, 32, 25, 60, 41], ⟨178, true, (73683/500000)⟩⟩]
def state49 : List Endpoint := [⟨178, true, (73683/500000)⟩, ⟨39, true, (58093/250000)⟩, ⟨189, true, (67461/500000)⟩, ⟨149, true, (49669/500000)⟩, ⟨578, true, (129563/1000000)⟩, ⟨478, true, (185191/1000000)⟩, ⟨479, true, (116033/1000000)⟩, ⟨467, true, (166491/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 48, [58, 3, 28, 63, 24, 55, 22], ⟨379, true, (43127/250000)⟩⟩, ⟨.polynomial 49, [63, 27, 25, 56, 61, 30, 22], ⟨137, true, (242071/1000000)⟩⟩, ⟨.polynomial 12, [62, 68, 36, 59, 3, 56, 52], ⟨689, true, (28503/200000)⟩⟩, ⟨.polynomial 41, [19, 3, 17, 16, 12, 8, 46], ⟨78, true, (114449/500000)⟩⟩, ⟨.polynomial 15, [20, 30, 18, 3, 13, 10, 47], ⟨79, true, (71801/500000)⟩⟩, ⟨.polynomial 42, [15, 71, 62], ⟨38, true, (320881/1000000)⟩⟩, ⟨.polynomial 18, [75, 1, 12], ⟨49, true, (70527/200000)⟩⟩, ⟨.polynomial 20, [69, 65, 14], ⟨347, true, (352491/1000000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (352491/1000000)⟩, ⟨49, true, (70527/200000)⟩, ⟨38, true, (320881/1000000)⟩, ⟨79, true, (71801/500000)⟩, ⟨78, true, (114449/500000)⟩, ⟨689, true, (28503/200000)⟩, ⟨137, true, (242071/1000000)⟩, ⟨379, true, (43127/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 21, [50, 7, 14], ⟨347, false, (266157/500000)⟩⟩, ⟨.polynomial 21, [1, 51, 15], ⟨379, false, (352331/1000000)⟩⟩, ⟨.polynomial 24, [15, 16, 61], ⟨489, true, (24639/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [60, 70, 79, 28, 59, 52], ⟨378, false, (212033/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [60, 69, 78, 22, 5, 72, 1], ⟨469, true, (213411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 70, 79, 23, 31, 11, 13], ⟨167, true, (168721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [62, 71, 80, 24, 9, 13, 65], ⟨679, true, (11703/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [61, 21, 10, 84, 81, 69, 12], ⟨678, true, (98609/1000000)⟩⟩]
def state51 : List Endpoint := [⟨678, true, (98609/1000000)⟩, ⟨679, true, (11703/100000)⟩, ⟨167, true, (168721/1000000)⟩, ⟨469, true, (213411/500000)⟩, ⟨378, false, (212033/500000)⟩, ⟨489, true, (24639/62500)⟩, ⟨379, false, (352331/1000000)⟩, ⟨347, false, (266157/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨678, true, (98609/1000000)⟩, ⟨679, true, (11703/100000)⟩, ⟨167, true, (168721/1000000)⟩, ⟨469, true, (213411/500000)⟩, ⟨378, false, (212033/500000)⟩, ⟨379, false, (352331/1000000)⟩, ⟨347, false, (266157/500000)⟩, ⟨347, true, (352491/1000000)⟩, ⟨38, true, (320881/1000000)⟩, ⟨78, true, (114449/500000)⟩, ⟨689, true, (28503/200000)⟩, ⟨137, true, (242071/1000000)⟩, ⟨379, true, (43127/250000)⟩, ⟨39, true, (58093/250000)⟩, ⟨189, true, (67461/500000)⟩, ⟨149, true, (49669/500000)⟩, ⟨578, true, (129563/1000000)⟩, ⟨479, true, (116033/1000000)⟩, ⟨467, true, (166491/1000000)⟩, ⟨13, true, (186411/1000000)⟩, ⟨569, true, (68173/200000)⟩, ⟨14, true, (22143/62500)⟩, ⟨37, true, (294381/1000000)⟩, ⟨17, true, (5259/31250)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (43749724069/63001000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (57401/100000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 27, 30, 33, 34, 54, 55, 56, 58, 59, 60, 61, 63, 67, 69, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [30, 16, 9, 45, 44, 33, 14], ⟨179, true, (12181/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [29, 35, 12, 8, 29], ⟨137, false, (107751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [8, 20, 39, 42, 21, 23, 25], ⟨16, true, (51613/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [9, 21, 40, 43, 41, 15], ⟨369, true, (75693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [31, 7, 0, 44, 31], ⟨369, false, (301033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [32, 8, 1, 45, 33, 20], ⟨146, false, (604289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [33, 9, 2, 46, 33], ⟨469, false, (576469/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [11, 7, 43, 44, 29, 15], ⟨36, true, (13493/100000)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (13493/100000)⟩, ⟨469, false, (576469/1000000)⟩, ⟨146, false, (604289/1000000)⟩, ⟨369, false, (301033/1000000)⟩, ⟨369, true, (75693/500000)⟩, ⟨16, true, (51613/250000)⟩, ⟨137, false, (107751/250000)⟩, ⟨179, true, (12181/125000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 10, 26, 42, 43, 41, 28], ⟨579, true, (65573/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 10, 26, 27, 30, 6, 53], ⟨17, true, (2111/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [35, 42, 1, 26, 57, 18, 23], ⟨37, true, (7371/25000)⟩⟩, ⟨.polynomial 0, [3, 54, 47], ⟨38, true, (32093/100000)⟩⟩, ⟨.polynomial 28, [58, 2, 46], ⟨14, true, (1109/3125)⟩⟩, ⟨.polynomial 32, [50, 49, 13], ⟨378, true, (284609/1000000)⟩⟩, ⟨.polynomial 33, [50, 10, 24], ⟨389, true, (386901/1000000)⟩⟩, ⟨.polynomial 35, [4, 51, 3, 52, 19], ⟨36, true, (135041/1000000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (135041/1000000)⟩, ⟨389, true, (386901/1000000)⟩, ⟨378, true, (284609/1000000)⟩, ⟨14, true, (1109/3125)⟩, ⟨38, true, (32093/100000)⟩, ⟨37, true, (7371/25000)⟩, ⟨17, true, (2111/12500)⟩, ⟨579, true, (65573/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 4, [64, 57, 3, 40, 45], ⟨13, true, (186599/1000000)⟩⟩, ⟨.polynomial 6, [0, 32, 61, 58, 48], ⟨139, true, (110331/1000000)⟩⟩, ⟨.polynomial 50, [58, 19, 55, 21, 13], ⟨467, true, (33603/200000)⟩⟩, ⟨.polynomial 47, [26, 18, 31, 53, 17], ⟨479, true, (116919/1000000)⟩⟩, ⟨.polynomial 7, [27, 52, 6, 0, 25], ⟨478, true, (5859/31250)⟩⟩, ⟨.polynomial 8, [59, 54, 3, 56, 47], ⟨149, true, (99341/1000000)⟩⟩, ⟨.polynomial 37, [4, 54, 7, 21, 27], ⟨189, true, (136131/1000000)⟩⟩, ⟨.polynomial 40, [55, 64, 0, 30, 22, 62, 50], ⟨178, true, (237/1600)⟩⟩]
def state54 : List Endpoint := [⟨178, true, (237/1600)⟩, ⟨189, true, (136131/1000000)⟩, ⟨149, true, (99341/1000000)⟩, ⟨478, true, (5859/31250)⟩, ⟨479, true, (116919/1000000)⟩, ⟨467, true, (33603/200000)⟩, ⟨139, true, (110331/1000000)⟩, ⟨13, true, (186599/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨178, true, (237/1600)⟩, ⟨149, true, (99341/1000000)⟩, ⟨478, true, (5859/31250)⟩, ⟨479, true, (116919/1000000)⟩, ⟨467, true, (33603/200000)⟩, ⟨36, true, (135041/1000000)⟩, ⟨378, true, (284609/1000000)⟩, ⟨14, true, (1109/3125)⟩, ⟨146, false, (604289/1000000)⟩, ⟨369, true, (75693/500000)⟩, ⟨679, true, (11703/100000)⟩, ⟨349, false, (5171462819/6300100000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 2, 3, 4, 5, 8, 10, 11, 18, 20, 25, 51, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 72, 73] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 48, [16, 1, 10, 20, 9, 14, 8], ⟨379, true, (17299/100000)⟩⟩, ⟨.polynomial 42, [6, 23, 16], ⟨38, true, (321041/1000000)⟩⟩, ⟨.polynomial 20, [21, 18, 6], ⟨347, true, (70803/200000)⟩⟩, ⟨.polynomial 21, [14, 2, 6], ⟨347, false, (265473/500000)⟩⟩, ⟨.polynomial 23, [18, 6, 4], ⟨148, true, (428613/1000000)⟩⟩, ⟨.polynomial 24, [7, 8, 17], ⟨489, true, (397407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [2, 10, 22, 25, 23, 5], ⟨369, true, (151861/1000000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (151861/1000000)⟩, ⟨489, true, (397407/1000000)⟩, ⟨148, true, (428613/1000000)⟩, ⟨347, false, (265473/500000)⟩, ⟨347, true, (70803/200000)⟩, ⟨38, true, (321041/1000000)⟩, ⟨379, true, (17299/100000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-321041/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-1109/3125),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-397407/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-428613/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-284609/1000000),[])]
def factor10 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-70803/200000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-151861/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-17299/100000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (321041/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((321041/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (1109/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((1109/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨489, true, (397407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((397407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (428613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((428613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (284609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((284609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (70803/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((70803/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (151861/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((151861/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (17299/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((17299/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31561/250000),(64103/125000)), ((31103/250000),(446819/1000000)), ((157101/250000),(860877/1000000)), ((157101/250000),(860877/1000000)), ((157101/250000),(860877/1000000)), ((157101/250000),(218439/250000)), ((291099/500000),(407471/500000)), ((31561/250000),(378741/1000000)), ((68723/200000),(288401/500000)), ((531833/1000000),(97227/125000)), ((20461/25000),1), ((12229/62500),(437481/1000000)), ((31103/250000),(128833/500000)), ((776611/1000000),1)]

def box0 : Box := [((31/251),(104323/200000)), ((31/251),(470329/1000000)), ((57401/100000),(217243/250000)), ((594911/1000000),(220/251)), ((57401/100000),(220/251)), ((57401/100000),(220/251)), ((516849/1000000),(414353/500000)), ((31/251),(413073/1000000)), ((73563/250000),(152211/250000)), ((45533/100000),(156699/200000)), ((380573/500000),1), ((83363/500000),(223941/500000)), ((31/251),(53647/200000)), ((721151/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(83363/500000)⟩, ⟨1,0,false,(104323/200000)⟩, ⟨2,2,false,(217243/250000)⟩, ⟨2,10,true,(380573/500000)⟩, ⟨3,3,true,(594911/1000000)⟩, ⟨3,12,false,(53647/200000)⟩, ⟨4,11,false,(228373/500000)⟩, ⟨5,11,false,(223941/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(104323/200000)), ((31/251),(470329/1000000)), ((57401/100000),(217243/250000)), ((594911/1000000),(220/251)), ((57401/100000),(220/251)), ((57401/100000),(220/251)), ((527761/1000000),(824619/1000000)), ((62377/500000),(413073/1000000)), ((62713/200000),(582199/1000000)), ((45533/100000),(156699/200000)), ((777343/1000000),1), ((83363/500000),(223941/500000)), ((31/251),(53647/200000)), ((37007/50000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(37007/50000)⟩, ⟨7,7,true,(62377/500000)⟩, ⟨8,6,false,(824619/1000000)⟩, ⟨9,10,true,(777343/1000000)⟩, ⟨10,8,false,(582199/1000000)⟩, ⟨11,6,true,(262231/500000)⟩, ⟨12,6,true,(527761/1000000)⟩, ⟨13,8,true,(62713/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62377/500000),(104323/200000)), ((31/251),(470329/1000000)), ((57401/100000),(217243/250000)), ((594911/1000000),(437623/500000)), ((57401/100000),(217243/250000)), ((594911/1000000),(437623/500000)), ((527761/1000000),(824619/1000000)), ((62377/500000),(194851/500000)), ((62713/200000),(582199/1000000)), ((60013/125000),(156699/200000)), ((777343/1000000),1), ((83363/500000),(223941/500000)), ((61959/500000),(53647/200000)), ((37007/50000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(194851/500000)⟩, ⟨15,9,true,(60013/125000)⟩, ⟨16,5,true,(594911/1000000)⟩, ⟨17,4,false,(217243/250000)⟩, ⟨18,0,true,(62377/500000)⟩, ⟨19,3,false,(437623/500000)⟩, ⟨20,5,false,(437623/500000)⟩, ⟨21,12,true,(61959/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((124823/1000000),(104323/200000)), ((12393/100000),(229079/500000)), ((594911/1000000),(217243/250000)), ((594911/1000000),(217243/250000)), ((594911/1000000),(217243/250000)), ((594911/1000000),(437623/500000)), ((527761/1000000),(824619/1000000)), ((62377/500000),(194851/500000)), ((62713/200000),(582199/1000000)), ((6309/12500),(156699/200000)), ((777343/1000000),1), ((83363/500000),(223941/500000)), ((61959/500000),(53647/200000)), ((37007/50000),1)]
def cutGroup3 : List Cut := [⟨22,1,true,(61959/500000)⟩, ⟨23,3,false,(217243/250000)⟩, ⟨23,4,true,(594911/1000000)⟩, ⟨24,1,false,(229079/500000)⟩, ⟨25,9,true,(6309/12500)⟩, ⟨26,2,true,(594911/1000000)⟩, ⟨27,0,true,(124823/1000000)⟩, ⟨28,1,true,(12393/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((124823/1000000),(260183/500000)), ((12393/100000),(229079/500000)), ((594911/1000000),(108017/125000)), ((613423/1000000),(217243/250000)), ((594911/1000000),(217243/250000)), ((594911/1000000),(437623/500000)), ((527761/1000000),(824619/1000000)), ((62377/500000),(194851/500000)), ((62713/200000),(582199/1000000)), ((6309/12500),(156699/200000)), ((393963/500000),1), ((36893/200000),(223533/500000)), ((12393/100000),(262437/1000000)), ((37007/50000),1)]
def cutGroup4 : List Cut := [⟨0,11,true,(36893/200000)⟩, ⟨1,0,false,(260183/500000)⟩, ⟨29,12,true,(12393/100000)⟩, ⟨2,2,false,(108017/125000)⟩, ⟨2,10,true,(393963/500000)⟩, ⟨3,3,true,(613423/1000000)⟩, ⟨3,12,false,(262437/1000000)⟩, ⟨4,11,false,(223533/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((124823/1000000),(260183/500000)), ((12393/100000),(229079/500000)), ((594911/1000000),(108017/125000)), ((613423/1000000),(217243/250000)), ((594911/1000000),(217243/250000)), ((594911/1000000),(35007/40000)), ((28097/50000),(818043/1000000)), ((3141/25000),(194851/500000)), ((62713/200000),(579241/1000000)), ((6309/12500),(156699/200000)), ((799559/1000000),1), ((36893/200000),(44169/100000)), ((12393/100000),(262437/1000000)), ((379853/500000),1)]
def cutGroup5 : List Cut := [⟨5,11,false,(44169/100000)⟩, ⟨6,5,false,(35007/40000)⟩, ⟨6,13,true,(379853/500000)⟩, ⟨7,7,true,(3141/25000)⟩, ⟨8,6,false,(818043/1000000)⟩, ⟨9,10,true,(799559/1000000)⟩, ⟨10,8,false,(579241/1000000)⟩, ⟨11,6,true,(28097/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((3141/25000),(260183/500000)), ((12393/100000),(229079/500000)), ((594911/1000000),(108017/125000)), ((613423/1000000),(217243/250000)), ((594911/1000000),(108017/125000)), ((613423/1000000),(21859/25000)), ((28097/50000),(818043/1000000)), ((3141/25000),(76631/200000)), ((164229/500000),(579241/1000000)), ((7964/15625),(390069/500000)), ((799559/1000000),1), ((36893/200000),(44169/100000)), ((12393/100000),(262437/1000000)), ((379853/500000),1)]
def cutGroup6 : List Cut := [⟨13,8,true,(164229/500000)⟩, ⟨30,9,false,(390069/500000)⟩, ⟨14,7,false,(76631/200000)⟩, ⟨15,9,true,(7964/15625)⟩, ⟨16,5,true,(613423/1000000)⟩, ⟨17,4,false,(108017/125000)⟩, ⟨18,0,true,(3141/25000)⟩, ⟨20,5,false,(21859/25000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((3141/25000),(51999/100000)), ((124211/1000000),(112851/250000)), ((613423/1000000),(108017/125000)), ((613423/1000000),(108017/125000)), ((613423/1000000),(108017/125000)), ((613423/1000000),(21859/25000)), ((28097/50000),(818043/1000000)), ((3141/25000),(76631/200000)), ((164229/500000),(579241/1000000)), ((51837/100000),(390069/500000)), ((799559/1000000),1), ((36893/200000),(44169/100000)), ((124211/1000000),(262437/1000000)), ((379853/500000),1)]
def cutGroup7 : List Cut := [⟨21,0,false,(51999/100000)⟩, ⟨21,12,true,(124211/1000000)⟩, ⟨22,1,true,(124211/1000000)⟩, ⟨23,3,false,(108017/125000)⟩, ⟨23,4,true,(613423/1000000)⟩, ⟨24,1,false,(112851/250000)⟩, ⟨25,9,true,(51837/100000)⟩, ⟨26,2,true,(613423/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((15711/125000),(12987/25000)), ((124211/1000000),(112851/250000)), ((613423/1000000),(860877/1000000)), ((157101/250000),(108017/125000)), ((613423/1000000),(108017/125000)), ((613423/1000000),(21859/25000)), ((28097/50000),(818043/1000000)), ((3141/25000),(76631/200000)), ((164229/500000),(579241/1000000)), ((51837/100000),(390069/500000)), ((12634/15625),1), ((12229/62500),(220031/500000)), ((124211/1000000),(128833/500000)), ((379853/500000),1)]
def cutGroup8 : List Cut := [⟨27,0,true,(15711/125000)⟩, ⟨0,11,true,(12229/62500)⟩, ⟨1,0,false,(12987/25000)⟩, ⟨2,2,false,(860877/1000000)⟩, ⟨2,10,true,(12634/15625)⟩, ⟨3,3,true,(157101/250000)⟩, ⟨3,12,false,(128833/500000)⟩, ⟨4,11,false,(220031/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((15711/125000),(12987/25000)), ((124211/1000000),(112851/250000)), ((613423/1000000),(860877/1000000)), ((157101/250000),(108017/125000)), ((613423/1000000),(108017/125000)), ((613423/1000000),(109289/125000)), ((291099/500000),(407471/500000)), ((31561/250000),(76631/200000)), ((164229/500000),(288401/500000)), ((51837/100000),(390069/500000)), ((20461/25000),1), ((12229/62500),(437481/1000000)), ((124211/1000000),(128833/500000)), ((776611/1000000),1)]
def cutGroup9 : List Cut := [⟨5,11,false,(437481/1000000)⟩, ⟨6,5,false,(109289/125000)⟩, ⟨6,13,true,(776611/1000000)⟩, ⟨7,7,true,(31561/250000)⟩, ⟨8,6,false,(407471/500000)⟩, ⟨9,10,true,(20461/25000)⟩, ⟨10,8,false,(288401/500000)⟩, ⟨11,6,true,(291099/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((31561/250000),(12987/25000)), ((124211/1000000),(112851/250000)), ((613423/1000000),(860877/1000000)), ((157101/250000),(108017/125000)), ((613423/1000000),(860877/1000000)), ((157101/250000),(218439/250000)), ((291099/500000),(407471/500000)), ((31561/250000),(378741/1000000)), ((68723/200000),(288401/500000)), ((531833/1000000),(97227/125000)), ((20461/25000),1), ((12229/62500),(437481/1000000)), ((124211/1000000),(128833/500000)), ((776611/1000000),1)]
def cutGroup10 : List Cut := [⟨13,8,true,(68723/200000)⟩, ⟨30,9,false,(97227/125000)⟩, ⟨14,7,false,(378741/1000000)⟩, ⟨15,9,true,(531833/1000000)⟩, ⟨16,5,true,(157101/250000)⟩, ⟨17,4,false,(860877/1000000)⟩, ⟨18,0,true,(31561/250000)⟩, ⟨20,5,false,(218439/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,0,false,(64103/125000)⟩, ⟨21,12,true,(31103/250000)⟩, ⟨22,1,true,(31103/250000)⟩, ⟨23,3,false,(860877/1000000)⟩, ⟨23,4,true,(157101/250000)⟩, ⟨24,1,false,(446819/1000000)⟩, ⟨26,2,true,(157101/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (8,9,7) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((8558180877/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-47039837599/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-85128899011/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-8289342181/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-22361741333/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-38107223387/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((10720870489/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-17685115369/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-147457975003/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-129016251901/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-14077521847/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((2606192551/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-25801/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3324378507/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6810244827/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb17 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩]) ht15 (by rfl)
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
  have hf18 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((5995990449/10000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (1,8,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (623443860087/1000000000000)⟩, ⟨489, false, (151927923031/250000000000)⟩, ⟨148, false, (16688782781/25000000000)⟩, ⟨389, false, (74010365519/125000000000)⟩, ⟨379, false, (70443698123/200000000000)⟩, ⟨378, false, (82724618169/200000000000)⟩, ⟨138, false, (5995990449/10000000000)⟩, ⟨359, false, (147293/200000)⟩, ⟨358, false, (92899/250000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨347, false, (276755527071/500000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨345, false, (92899/250000)⟩, ⟨129, false, (81988624547/250000000000)⟩, ⟨249, false, (218897/250000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨58, false, (10376652429/12500000000)⟩, ⟨15, false, (80439486003/125000000000)⟩, ⟨49, false, (2535253969/3125000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨35, false, (860877/1000000)⟩, ⟨34, false, (812454822481/1000000000000)⟩, ⟨24, false, (668340693407/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (157101/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (13785080899/31250000000)⟩, ⟨124, true, (157101/250000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (57391566359/250000000000)⟩, ⟨37, true, (47039837599/250000000000)⟩, ⟨35, true, (157101/250000)⟩, ⟨34, true, (1380635477/3125000000)⟩, ⟨29, true, (24154931933/250000000000)⟩, ⟨27, true, (11729933841/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (589746031/3125000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (623443860087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((623443860087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (151927923031/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((151927923031/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (16688782781/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((16688782781/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (74010365519/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((74010365519/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (70443698123/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((70443698123/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (82724618169/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((82724618169/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (5995990449/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((5995990449/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (147293/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((147293/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (92899/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92899/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (100683890123/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((100683890123/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (276755527071/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((276755527071/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (216415696221/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((216415696221/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92899/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92899/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (81988624547/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((81988624547/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (218897/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((218897/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218038424463/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218038424463/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (10376652429/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((10376652429/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (80439486003/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((80439486003/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2535253969/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2535253969/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (116369539357/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((116369539357/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (860877/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((860877/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (812454822481/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((812454822481/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (668340693407/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((668340693407/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (157101/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-157101/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (13785080899/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-13785080899/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (157101/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-157101/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (57391566359/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-57391566359/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (47039837599/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-47039837599/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (157101/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-157101/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1380635477/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1380635477/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (24154931933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-24154931933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (11729933841/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-11729933841/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (589746031/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-589746031/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 6 0 2 4 7
def clause : Clause := [[(-1,[24, 367]), (1,[247, 36]), (-1,[47, 236]), (-1,[27, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportQuad (3,4,5,7) [6] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 0 1 3 4 6 9
def clause : Clause := [[(-1,[346, 19]), (-1,[469, 13]), (-1,[369, 14]), (1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨4,3,6,8,9⟩
def clause : Clause := [[(-1,[346, 489]), (-1,[348, 469]), (1,[349, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(1,[38, 678]), (-1,[68, 378]), (-1,[78, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (-1,[369, 479]), (1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (3,4,5,7) [6] true 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 50, 35], ⟨36, false, (279479/1000000)⟩⟩, ⟨.polynomial 1, [65, 48, 63, 50, 23], ⟨123, true, (25253/200000)⟩⟩, ⟨.polynomial 2, [61, 38, 59, 45, 12], ⟨36, true, (21169/200000)⟩⟩, ⟨.polynomial 3, [47, 39, 46, 40, 13], ⟨136, true, (13223/100000)⟩⟩, ⟨.polynomial 4, [46, 34, 44, 35, 15], ⟨479, true, (104531/1000000)⟩⟩, ⟨.polynomial 5, [67, 49, 60, 3, 20], ⟨13, true, (57197/500000)⟩⟩, ⟨.polynomial 6, [68, 33, 57, 52, 19], ⟨15, true, (18933/125000)⟩⟩, ⟨.polynomial 7, [1, 34, 58, 46, 24], ⟨139, true, (26837/250000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (26837/250000)⟩, ⟨15, true, (18933/125000)⟩, ⟨13, true, (57197/500000)⟩, ⟨479, true, (104531/1000000)⟩, ⟨136, true, (13223/100000)⟩, ⟨36, true, (21169/200000)⟩, ⟨123, true, (25253/200000)⟩, ⟨36, false, (279479/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 31, 42, 3, 12], ⟨478, true, (39117/250000)⟩⟩, ⟨.polynomial 9, [47, 32, 43, 34, 13], ⟨578, true, (98223/1000000)⟩⟩, ⟨.polynomial 10, [50, 37, 2, 42, 17], ⟨149, true, (101193/1000000)⟩⟩, ⟨.polynomial 11, [51, 34, 44, 6, 12], ⟨379, true, (30839/200000)⟩⟩, ⟨.polynomial 12, [54, 63, 7, 6, 0, 67, 21], ⟨17, true, (100469/1000000)⟩⟩, ⟨.polynomial 13, [76, 49, 67, 61, 74, 56, 12], ⟨247, true, (124971/1000000)⟩⟩, ⟨.polynomial 14, [48, 3, 37, 58, 47, 45, 16], ⟨379, true, (88923/500000)⟩⟩, ⟨.polynomial 15, [59, 65, 70, 50, 9, 44, 36], ⟨168, true, (124471/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (124471/1000000)⟩, ⟨379, true, (88923/500000)⟩, ⟨247, true, (124971/1000000)⟩, ⟨17, true, (100469/1000000)⟩, ⟨379, true, (30839/200000)⟩, ⟨149, true, (101193/1000000)⟩, ⟨578, true, (98223/1000000)⟩, ⟨478, true, (39117/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 66, 69, 51, 72, 45, 37], ⟨689, true, (27531/200000)⟩⟩, ⟨.polynomial 17, [76, 40, 70, 51, 73, 8, 26], ⟨78, true, (38449/200000)⟩⟩, ⟨.polynomial 18, [62, 41, 7, 52, 10, 9, 27], ⟨178, true, (136033/1000000)⟩⟩, ⟨.polynomial 19, [78, 43, 74, 4, 13, 14, 30], ⟨79, true, (29649/250000)⟩⟩, ⟨.polynomial 20, [69, 44, 67, 5, 18, 15, 31], ⟨279, true, (87161/500000)⟩⟩, ⟨.polynomial 21, [64, 44, 57, 49, 63, 4, 24], ⟨467, true, (3853/31250)⟩⟩, ⟨.polynomial 22, [19, 72, 57], ⟨38, true, (58369/200000)⟩⟩, ⟨.polynomial 23, [77, 10, 54], ⟨14, true, (286469/1000000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (286469/1000000)⟩, ⟨38, true, (58369/200000)⟩, ⟨467, true, (3853/31250)⟩, ⟨279, true, (87161/500000)⟩, ⟨79, true, (29649/250000)⟩, ⟨178, true, (136033/1000000)⟩, ⟨78, true, (38449/200000)⟩, ⟨689, true, (27531/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [78, 4, 19], ⟨49, true, (316127/1000000)⟩⟩, ⟨.polynomial 25, [37, 65, 57], ⟨359, true, (103851/250000)⟩⟩, ⟨.polynomial 26, [69, 62, 4], ⟨347, true, (19331/62500)⟩⟩, ⟨.polynomial 27, [36, 12, 22], ⟨347, false, (104619/200000)⟩⟩, ⟨.polynomial 28, [24, 63, 12], ⟨138, true, (349701/1000000)⟩⟩, ⟨.polynomial 29, [60, 20, 10], ⟨148, true, (385501/1000000)⟩⟩, ⟨.polynomial 30, [21, 25, 53], ⟨489, true, (353999/1000000)⟩⟩, ⟨.polynomial 31, [4, 43], ⟨357, true, (4811/50000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (4811/50000)⟩, ⟨489, true, (353999/1000000)⟩, ⟨148, true, (385501/1000000)⟩, ⟨138, true, (349701/1000000)⟩, ⟨347, false, (104619/200000)⟩, ⟨347, true, (19331/62500)⟩, ⟨359, true, (103851/250000)⟩, ⟨49, true, (316127/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [3, 37], ⟨137, true, (52077/250000)⟩⟩, ⟨.polynomial 33, [82], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 34, [27], ⟨13, true, (18933/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [55, 3, 87, 92, 86, 27, 62], ⟨179, true, (1891/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,9, false⟩, [55, 71, 86, 33, 92, 39], ⟨369, false, (309627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 72, 87, 34, 91, 10, 28], ⟨467, true, (75323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [57, 73, 88, 35, 13, 78, 7], ⟨469, true, (80047/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [58, 74, 89, 36, 19, 24, 62], ⟨679, true, (23013/200000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (23013/200000)⟩, ⟨469, true, (80047/200000)⟩, ⟨467, true, (75323/500000)⟩, ⟨369, false, (309627/1000000)⟩, ⟨179, true, (1891/20000)⟩, ⟨13, true, (18933/125000)⟩, ⟨123, true, (279/1000)⟩, ⟨137, true, (52077/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [58, 35, 20, 94, 90, 69, 23], ⟨678, true, (49059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [57, 31, 23, 93, 60, 49], ⟨378, false, (391589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 37, 21, 28, 104, 18, 93], ⟨17, true, (65759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 74, 10, 16, 107, 106, 105], ⟨27, true, (116033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [55, 75, 11, 17, 84, 33], ⟨479, true, (110713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 76, 12, 18, 19, 77, 72], ⟨579, true, (31909/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [18, 8, 82, 89, 110, 109, 2], ⟨26, true, (1783/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 9, 83, 90, 12, 23, 4], ⟨16, true, (16481/100000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (16481/100000)⟩, ⟨26, true, (1783/15625)⟩, ⟨579, true, (31909/250000)⟩, ⟨479, true, (110713/1000000)⟩, ⟨27, true, (116033/1000000)⟩, ⟨17, true, (65759/500000)⟩, ⟨378, false, (391589/1000000)⟩, ⟨678, true, (49059/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨16, true, (16481/100000)⟩, ⟨26, true, (1783/15625)⟩, ⟨579, true, (31909/250000)⟩, ⟨479, true, (110713/1000000)⟩, ⟨378, false, (391589/1000000)⟩, ⟨678, true, (49059/500000)⟩, ⟨679, true, (23013/200000)⟩, ⟨469, true, (80047/200000)⟩, ⟨467, true, (75323/500000)⟩, ⟨369, false, (309627/1000000)⟩, ⟨179, true, (1891/20000)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (4811/50000)⟩, ⟨148, true, (385501/1000000)⟩, ⟨138, true, (349701/1000000)⟩, ⟨347, false, (104619/200000)⟩, ⟨347, true, (19331/62500)⟩, ⟨14, true, (286469/1000000)⟩, ⟨38, true, (58369/200000)⟩, ⟨79, true, (29649/250000)⟩, ⟨689, true, (27531/200000)⟩, ⟨379, true, (88923/500000)⟩, ⟨149, true, (101193/1000000)⟩, ⟨578, true, (98223/1000000)⟩, ⟨478, true, (39117/250000)⟩, ⟨139, true, (26837/250000)⟩, ⟨36, false, (279479/1000000)⟩, ⟨589, false, (623443860087/1000000000000)⟩, ⟨489, false, (151927923031/250000000000)⟩, ⟨148, false, (16688782781/25000000000)⟩, ⟨379, false, (70443698123/200000000000)⟩, ⟨138, false, (5995990449/10000000000)⟩, ⟨359, false, (147293/200000)⟩, ⟨358, false, (92899/250000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨345, false, (92899/250000)⟩, ⟨249, false, (218897/250000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨58, false, (10376652429/12500000000)⟩, ⟨15, false, (80439486003/125000000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨35, false, (860877/1000000)⟩, ⟨34, false, (812454822481/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (157101/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (157101/250000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (57391566359/250000000000)⟩, ⟨37, true, (47039837599/250000000000)⟩, ⟨35, true, (157101/250000)⟩, ⟨34, true, (1380635477/3125000000)⟩, ⟨29, true, (24154931933/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (589746031/3125000000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21, 24, 25, 28, 31, 33, 37, 38, 39, 40, 47, 48, 49, 50, 52, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 67, 68, 69, 71, 74, 75, 77, 79, 80, 83, 84, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 110, 111] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [15, 8, 51, 55, 53, 21], ⟨369, true, (155003/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [35, 8, 0, 56, 35], ⟨469, false, (557469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 3,4, true⟩, [36, 5, 23, 18, 36], ⟨347, false, (516913/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [7, 8, 53, 54, 69, 21], ⟨36, true, (56999/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [2, 10, 7, 12, 75, 5, 73], ⟨27, true, (119103/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 11, 8, 13, 22, 5, 67], ⟨17, true, (73597/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [34, 50, 9, 30, 62, 20, 31], ⟨137, true, (241277/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [34, 51, 9, 30, 74, 25, 72], ⟨37, true, (301811/1000000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (301811/1000000)⟩, ⟨137, true, (241277/1000000)⟩, ⟨17, true, (73597/500000)⟩, ⟨27, true, (119103/1000000)⟩, ⟨36, true, (56999/500000)⟩, ⟨347, false, (516913/1000000)⟩, ⟨469, false, (557469/1000000)⟩, ⟨369, true, (155003/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [4, 69, 58], ⟨38, true, (149999/500000)⟩⟩, ⟨.polynomial 35, [73, 3, 57], ⟨14, true, (166597/500000)⟩⟩, ⟨.polynomial 36, [74, 29, 13], ⟨49, true, (322309/1000000)⟩⟩, ⟨.polynomial 37, [66, 62, 19], ⟨347, true, (168323/500000)⟩⟩, ⟨.polynomial 38, [63, 62, 17], ⟨378, true, (142059/500000)⟩⟩, ⟨.polynomial 39, [63, 12, 33], ⟨389, true, (192829/500000)⟩⟩, ⟨.polynomial 40, [59, 16, 20], ⟨569, true, (335701/1000000)⟩⟩, ⟨.polynomial 41, [7, 65, 6, 66, 19], ⟨36, true, (5717/40000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (5717/40000)⟩, ⟨569, true, (335701/1000000)⟩, ⟨389, true, (192829/500000)⟩, ⟨378, true, (142059/500000)⟩, ⟨347, true, (168323/500000)⟩, ⟨49, true, (322309/1000000)⟩, ⟨14, true, (166597/500000)⟩, ⟨38, true, (149999/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 3, [72, 67, 71, 9, 13], ⟨136, true, (168269/1000000)⟩⟩, ⟨.polynomial 42, [72, 38, 70, 68, 14], ⟨369, true, (156857/1000000)⟩⟩, ⟨.polynomial 4, [6, 40, 71, 66, 53], ⟨479, true, (11391/100000)⟩⟩, ⟨.polynomial 5, [89, 75, 9, 30, 57], ⟨13, true, (180591/1000000)⟩⟩, ⟨.polynomial 7, [0, 66, 82, 72, 60], ⟨139, true, (58457/500000)⟩⟩, ⟨.polynomial 43, [76, 27, 72, 28, 30], ⟨467, true, (19347/125000)⟩⟩, ⟨.polynomial 8, [10, 66, 9, 3, 52], ⟨478, true, (90387/500000)⟩⟩, ⟨.polynomial 9, [35, 67, 10, 25, 53], ⟨578, true, (128363/1000000)⟩⟩]
def state8 : List Endpoint := [⟨578, true, (128363/1000000)⟩, ⟨478, true, (90387/500000)⟩, ⟨467, true, (19347/125000)⟩, ⟨139, true, (58457/500000)⟩, ⟨13, true, (180591/1000000)⟩, ⟨479, true, (11391/100000)⟩, ⟨369, true, (156857/1000000)⟩, ⟨136, true, (168269/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [77, 70, 3, 73, 56], ⟨149, true, (102401/1000000)⟩⟩, ⟨.polynomial 44, [4, 69, 11, 35, 55], ⟨189, true, (33599/250000)⟩⟩, ⟨.polynomial 45, [81, 88, 33, 6, 8, 16, 60], ⟨16, true, (82679/500000)⟩⟩, ⟨.polynomial 46, [83, 88, 40, 11, 81, 0, 58], ⟨46, true, (11259/50000)⟩⟩, ⟨.polynomial 47, [72, 84, 2, 16, 38, 82, 62], ⟨178, true, (9201/62500)⟩⟩, ⟨.polynomial 13, [100, 80, 93, 88, 24, 84, 55], ⟨247, true, (66689/500000)⟩⟩, ⟨.polynomial 14, [17, 5, 74, 86, 16, 78, 59], ⟨379, true, (38799/200000)⟩⟩, ⟨.polynomial 15, [87, 92, 21, 81, 11, 78, 74], ⟨168, true, (34563/250000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (34563/250000)⟩, ⟨379, true, (38799/200000)⟩, ⟨247, true, (66689/500000)⟩, ⟨178, true, (9201/62500)⟩, ⟨46, true, (11259/50000)⟩, ⟨16, true, (82679/500000)⟩, ⟨189, true, (33599/250000)⟩, ⟨149, true, (102401/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨168, true, (34563/250000)⟩, ⟨379, true, (38799/200000)⟩, ⟨247, true, (66689/500000)⟩, ⟨178, true, (9201/62500)⟩, ⟨46, true, (11259/50000)⟩, ⟨189, true, (33599/250000)⟩, ⟨149, true, (102401/1000000)⟩, ⟨578, true, (128363/1000000)⟩, ⟨478, true, (90387/500000)⟩, ⟨467, true, (19347/125000)⟩, ⟨139, true, (58457/500000)⟩, ⟨13, true, (180591/1000000)⟩, ⟨479, true, (11391/100000)⟩, ⟨136, true, (168269/1000000)⟩, ⟨36, true, (5717/40000)⟩, ⟨569, true, (335701/1000000)⟩, ⟨378, true, (142059/500000)⟩, ⟨49, true, (322309/1000000)⟩, ⟨14, true, (166597/500000)⟩, ⟨37, true, (301811/1000000)⟩, ⟨17, true, (73597/500000)⟩, ⟨378, false, (391589/1000000)⟩, ⟨179, true, (1891/20000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (623443860087/1000000000000)⟩, ⟨148, false, (16688782781/25000000000)⟩, ⟨138, false, (5995990449/10000000000)⟩, ⟨359, false, (147293/200000)⟩, ⟨358, false, (92899/250000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨345, false, (92899/250000)⟩, ⟨249, false, (218897/250000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨58, false, (10376652429/12500000000)⟩, ⟨15, false, (80439486003/125000000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨35, false, (860877/1000000)⟩, ⟨34, false, (812454822481/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (157101/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (157101/250000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (57391566359/250000000000)⟩, ⟨35, true, (157101/250000)⟩, ⟨34, true, (1380635477/3125000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 24, 26, 36, 42, 43, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 102] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 16, [48, 55, 17, 45, 59, 42, 38], ⟨689, true, (35653/250000)⟩⟩, ⟨.polynomial 48, [62, 4, 19, 17, 12, 9, 31], ⟨78, true, (222203/1000000)⟩⟩, ⟨.polynomial 19, [63, 24, 20, 3, 13, 14, 32], ⟨79, true, (146687/1000000)⟩⟩, ⟨.polynomial 20, [57, 25, 56, 4, 26, 15, 33], ⟨279, true, (208011/1000000)⟩⟩, ⟨.polynomial 22, [18, 59, 49], ⟨38, true, (13157/40000)⟩⟩, ⟨.polynomial 24, [63, 2, 17], ⟨49, true, (353597/1000000)⟩⟩, ⟨.polynomial 26, [56, 52, 15], ⟨347, true, (42597/125000)⟩⟩, ⟨.polynomial 27, [36, 8, 19], ⟨347, false, (497567/1000000)⟩⟩]
def state10 : List Endpoint := [⟨347, false, (497567/1000000)⟩, ⟨347, true, (42597/125000)⟩, ⟨49, true, (353597/1000000)⟩, ⟨38, true, (13157/40000)⟩, ⟨279, true, (208011/1000000)⟩, ⟨79, true, (146687/1000000)⟩, ⟨78, true, (222203/1000000)⟩, ⟨689, true, (35653/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [21, 53, 8], ⟨138, true, (399521/1000000)⟩⟩, ⟨.polynomial 29, [52, 17, 12], ⟨148, true, (42099/100000)⟩⟩, ⟨.polynomial 30, [18, 22, 49], ⟨489, true, (96921/250000)⟩⟩, ⟨.polynomial 31, [4, 42], ⟨357, true, (106013/1000000)⟩⟩, ⟨.polynomial 32, [3, 33], ⟨137, true, (24659/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [50, 1, 70, 32, 49, 41], ⟨378, false, (9557/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 59, 69, 28, 32, 65, 4], ⟨146, true, (216119/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 60, 70, 29, 73, 8, 23], ⟨467, true, (33891/200000)⟩⟩]
def state11 : List Endpoint := [⟨467, true, (33891/200000)⟩, ⟨146, true, (216119/500000)⟩, ⟨378, false, (9557/25000)⟩, ⟨137, true, (24659/100000)⟩, ⟨357, true, (106013/1000000)⟩, ⟨489, true, (96921/250000)⟩, ⟨148, true, (42099/100000)⟩, ⟨138, true, (399521/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [52, 61, 71, 30, 10, 64, 5], ⟨469, true, (216037/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [53, 62, 72, 31, 37, 4, 20], ⟨167, true, (167059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,8, true⟩, [54, 63, 73, 32, 16, 34], ⟨678, true, (2529/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [55, 64, 74, 33, 16, 20, 58], ⟨679, true, (1936/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [54, 27, 18, 77, 76, 61, 25], ⟨179, true, (97637/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 33, 17, 23, 83, 39, 77], ⟨17, true, (75031/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [52, 65, 9, 15, 52], ⟨137, false, (431887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [53, 66, 10, 16, 71, 29], ⟨479, true, (28717/250000)⟩⟩]
def state12 : List Endpoint := [⟨479, true, (28717/250000)⟩, ⟨137, false, (431887/1000000)⟩, ⟨17, true, (75031/500000)⟩, ⟨179, true, (97637/1000000)⟩, ⟨679, true, (1936/15625)⟩, ⟨678, true, (2529/25000)⟩, ⟨167, true, (167059/1000000)⟩, ⟨469, true, (216037/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 8, 70, 74, 35, 42, 2], ⟨16, true, (3042/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 9, 71, 75, 76, 12], ⟨136, true, (35161/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [18, 10, 72, 76, 74, 27], ⟨369, true, (82987/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [56, 10, 0, 77, 56], ⟨369, false, (140199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [57, 11, 1, 78, 58, 34], ⟨146, false, (575513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [58, 12, 2, 79, 58], ⟨469, false, (273249/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [16, 11, 75, 76, 49, 25], ⟨36, true, (153443/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,9, true⟩, [17, 12, 76, 77, 41, 10, 36], ⟨169, true, (349/3125)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (349/3125)⟩, ⟨36, true, (153443/1000000)⟩, ⟨469, false, (273249/500000)⟩, ⟨146, false, (575513/1000000)⟩, ⟨369, false, (140199/500000)⟩, ⟨369, true, (82987/500000)⟩, ⟨136, true, (35161/200000)⟩, ⟨16, true, (3042/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 14, 16, 75, 76, 73, 47], ⟨579, true, (132219/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 13, 9, 17, 51, 8, 89], ⟨17, true, (168831/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 4,6, false⟩, [4, 14, 10, 18, 4], ⟨467, false, (153863/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 74, 2, 42, 95, 30, 94], ⟨37, true, (310133/1000000)⟩⟩, ⟨.polynomial 49, [5, 40, 86], ⟨34, true, (471623/1000000)⟩⟩, ⟨.polynomial 0, [6, 92, 82], ⟨38, true, (339443/1000000)⟩⟩, ⟨.polynomial 35, [96, 4, 81], ⟨14, true, (354831/1000000)⟩⟩, ⟨.polynomial 36, [97, 36, 15], ⟨49, true, (70911/200000)⟩⟩]
def state14 : List Endpoint := [⟨49, true, (70911/200000)⟩, ⟨14, true, (354831/1000000)⟩, ⟨38, true, (339443/1000000)⟩, ⟨34, true, (471623/1000000)⟩, ⟨37, true, (310133/1000000)⟩, ⟨467, false, (153863/500000)⟩, ⟨17, true, (168831/1000000)⟩, ⟨579, true, (132219/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨49, true, (70911/200000)⟩, ⟨14, true, (354831/1000000)⟩, ⟨38, true, (339443/1000000)⟩, ⟨34, true, (471623/1000000)⟩, ⟨37, true, (310133/1000000)⟩, ⟨467, false, (153863/500000)⟩, ⟨17, true, (168831/1000000)⟩, ⟨579, true, (132219/1000000)⟩, ⟨169, true, (349/3125)⟩, ⟨469, false, (273249/500000)⟩, ⟨369, false, (140199/500000)⟩, ⟨369, true, (82987/500000)⟩, ⟨136, true, (35161/200000)⟩, ⟨16, true, (3042/15625)⟩, ⟨479, true, (28717/250000)⟩, ⟨137, false, (431887/1000000)⟩, ⟨179, true, (97637/1000000)⟩, ⟨679, true, (1936/15625)⟩, ⟨678, true, (2529/25000)⟩, ⟨167, true, (167059/1000000)⟩, ⟨469, true, (216037/500000)⟩, ⟨467, true, (33891/200000)⟩, ⟨146, true, (216119/500000)⟩, ⟨378, false, (9557/25000)⟩, ⟨357, true, (106013/1000000)⟩, ⟨148, true, (42099/100000)⟩, ⟨78, true, (222203/1000000)⟩, ⟨689, true, (35653/250000)⟩, ⟨379, true, (38799/200000)⟩, ⟨478, true, (90387/500000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (623443860087/1000000000000)⟩, ⟨148, false, (16688782781/25000000000)⟩, ⟨138, false, (5995990449/10000000000)⟩, ⟨359, false, (147293/200000)⟩, ⟨358, false, (92899/250000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨345, false, (92899/250000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨58, false, (10376652429/12500000000)⟩, ⟨15, false, (80439486003/125000000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨35, false, (860877/1000000)⟩, ⟨34, false, (812454822481/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (157101/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (157101/250000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 38, 39, 41, 48, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 95, 96, 97, 98, 100, 102] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [55, 12, 22], ⟨134, true, (701043/1000000)⟩⟩, ⟨.polynomial 37, [56, 52, 22], ⟨347, true, (71091/200000)⟩⟩, ⟨.polynomial 51, [38, 0, 16], ⟨379, false, (335149/1000000)⟩⟩, ⟨.polynomial 38, [54, 53, 21], ⟨378, true, (7179/25000)⟩⟩, ⟨.polynomial 39, [54, 15, 31], ⟨389, true, (200793/500000)⟩⟩, ⟨.polynomial 52, [34, 19, 50], ⟨489, true, (194321/500000)⟩⟩, ⟨.polynomial 40, [52, 13, 23], ⟨569, true, (349123/1000000)⟩⟩, ⟨.polynomial 41, [11, 57, 9, 58, 30], ⟨36, true, (158027/1000000)⟩⟩]
def state15 : List Endpoint := [⟨36, true, (158027/1000000)⟩, ⟨569, true, (349123/1000000)⟩, ⟨489, true, (194321/500000)⟩, ⟨389, true, (200793/500000)⟩, ⟨378, true, (7179/25000)⟩, ⟨379, false, (335149/1000000)⟩, ⟨347, true, (71091/200000)⟩, ⟨134, true, (701043/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 53, [63, 2, 62, 28, 44], ⟨468, true, (2369/25000)⟩⟩, ⟨.polynomial 5, [71, 8, 10, 39, 48], ⟨13, true, (188263/1000000)⟩⟩, ⟨.polynomial 7, [0, 57, 68, 62, 51], ⟨139, true, (118023/1000000)⟩⟩, ⟨.polynomial 54, [66, 30, 62, 33, 16], ⟨136, true, (181117/1000000)⟩⟩, ⟨.polynomial 43, [67, 29, 63, 32, 17], ⟨369, true, (6721/40000)⟩⟩, ⟨.polynomial 43, [68, 30, 64, 33, 23], ⟨467, true, (92201/500000)⟩⟩, ⟨.polynomial 55, [12, 30, 42, 62, 29], ⟨479, true, (122131/1000000)⟩⟩, ⟨.polynomial 8, [13, 60, 11, 0, 12], ⟨478, true, (101639/500000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (101639/500000)⟩, ⟨479, true, (122131/1000000)⟩, ⟨467, true, (92201/500000)⟩, ⟨369, true, (6721/40000)⟩, ⟨136, true, (181117/1000000)⟩, ⟨139, true, (118023/1000000)⟩, ⟨13, true, (188263/1000000)⟩, ⟨468, true, (2369/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [40, 61, 12, 23, 13], ⟨578, true, (8919/62500)⟩⟩, ⟨.polynomial 56, [74, 13, 43, 67, 59], ⟨678, true, (101767/1000000)⟩⟩, ⟨.polynomial 10, [71, 65, 7, 67, 52], ⟨149, true, (102541/1000000)⟩⟩, ⟨.polynomial 44, [8, 64, 14, 35, 16], ⟨189, true, (149741/1000000)⟩⟩, ⟨.polynomial 46, [19, 77, 45, 12, 74, 33, 53], ⟨46, true, (62471/250000)⟩⟩, ⟨.polynomial 57, [24, 77, 74, 83, 21, 51, 60], ⟨39, true, (118857/500000)⟩⟩, ⟨.polynomial 47, [67, 21, 2, 20, 38, 76, 58], ⟨178, true, (19787/125000)⟩⟩, ⟨.polynomial 14, [19, 4, 68, 22, 18, 71, 55], ⟨379, true, (98861/500000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (98861/500000)⟩, ⟨178, true, (19787/125000)⟩, ⟨39, true, (118857/500000)⟩, ⟨46, true, (62471/250000)⟩, ⟨189, true, (149741/1000000)⟩, ⟨149, true, (102541/1000000)⟩, ⟨678, true, (101767/1000000)⟩, ⟨578, true, (8919/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨379, true, (98861/500000)⟩, ⟨178, true, (19787/125000)⟩, ⟨39, true, (118857/500000)⟩, ⟨46, true, (62471/250000)⟩, ⟨189, true, (149741/1000000)⟩, ⟨149, true, (102541/1000000)⟩, ⟨678, true, (101767/1000000)⟩, ⟨578, true, (8919/62500)⟩, ⟨478, true, (101639/500000)⟩, ⟨479, true, (122131/1000000)⟩, ⟨467, true, (92201/500000)⟩, ⟨369, true, (6721/40000)⟩, ⟨136, true, (181117/1000000)⟩, ⟨13, true, (188263/1000000)⟩, ⟨468, true, (2369/25000)⟩, ⟨36, true, (158027/1000000)⟩, ⟨569, true, (349123/1000000)⟩, ⟨378, true, (7179/25000)⟩, ⟨347, true, (71091/200000)⟩, ⟨134, true, (701043/1000000)⟩, ⟨14, true, (354831/1000000)⟩, ⟨34, true, (471623/1000000)⟩, ⟨37, true, (310133/1000000)⟩, ⟨17, true, (168831/1000000)⟩, ⟨169, true, (349/3125)⟩, ⟨469, false, (273249/500000)⟩, ⟨179, true, (97637/1000000)⟩, ⟨679, true, (1936/15625)⟩, ⟨378, false, (9557/25000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (623443860087/1000000000000)⟩, ⟨358, false, (92899/250000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨345, false, (92899/250000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨58, false, (10376652429/12500000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨35, false, (860877/1000000)⟩, ⟨34, false, (812454822481/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (157101/250000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 22, 23, 25, 27, 28, 30, 32, 33, 40, 41, 47, 54, 55, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81, 82, 83, 84, 85, 86] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 15, [19, 48, 20, 44, 13, 14, 39], ⟨168, true, (142821/1000000)⟩⟩, ⟨.polynomial 58, [20, 28, 43, 12, 19, 25, 26], ⟨137, true, (10407/40000)⟩⟩, ⟨.polynomial 48, [23, 3, 22, 19, 15, 10, 35], ⟨78, true, (49631/200000)⟩⟩, ⟨.polynomial 19, [24, 29, 23, 3, 16, 12, 36], ⟨79, true, (160799/1000000)⟩⟩, ⟨.polynomial 22, [19, 52, 48], ⟨38, true, (344027/1000000)⟩⟩, ⟨.polynomial 24, [56, 1, 14], ⟨49, true, (37593/100000)⟩⟩, ⟨.polynomial 59, [24, 4, 48], ⟨134, true, (70863/100000)⟩⟩, ⟨.polynomial 26, [54, 52, 17], ⟨347, true, (185201/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (185201/500000)⟩, ⟨134, true, (70863/100000)⟩, ⟨49, true, (37593/100000)⟩, ⟨38, true, (344027/1000000)⟩, ⟨79, true, (160799/1000000)⟩, ⟨78, true, (49631/200000)⟩, ⟨137, true, (10407/40000)⟩, ⟨168, true, (142821/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 27, [40, 8, 17], ⟨347, false, (485619/1000000)⟩⟩, ⟨.polynomial 28, [21, 53, 8], ⟨138, true, (208469/500000)⟩⟩, ⟨.polynomial 60, [55, 54, 16], ⟨378, true, (287767/1000000)⟩⟩, ⟨.polynomial 29, [53, 19, 12], ⟨148, true, (227287/500000)⟩⟩, ⟨.polynomial 30, [20, 21, 52], ⟨489, true, (418409/1000000)⟩⟩, ⟨.polynomial 31, [5, 47], ⟨357, true, (115229/1000000)⟩⟩, ⟨.polynomial 32, [4, 42], ⟨137, true, (130567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [53, 1, 65, 37, 52, 46], ⟨378, false, (95343/250000)⟩⟩]
def state19 : List Endpoint := [⟨378, false, (95343/250000)⟩, ⟨137, true, (130567/500000)⟩, ⟨357, true, (115229/1000000)⟩, ⟨489, true, (418409/1000000)⟩, ⟨148, true, (227287/500000)⟩, ⟨378, true, (287767/1000000)⟩, ⟨138, true, (208469/500000)⟩, ⟨347, false, (485619/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [53, 60, 64, 31, 36, 9, 4], ⟨146, true, (22969/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [54, 61, 65, 32, 68, 9, 25], ⟨467, true, (92931/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [55, 62, 66, 33, 12, 64, 5], ⟨469, true, (4539/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 63, 67, 34, 42, 4, 20], ⟨167, true, (180947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,8, true⟩, [57, 64, 68, 35, 17, 9], ⟨678, true, (53537/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [58, 65, 69, 36, 17, 21, 61], ⟨679, true, (31867/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [58, 29, 19, 72, 71, 63, 26], ⟨179, true, (24839/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [56, 65, 8, 15, 56], ⟨137, false, (402261/1000000)⟩⟩]
def state20 : List Endpoint := [⟨137, false, (402261/1000000)⟩, ⟨179, true, (24839/250000)⟩, ⟨679, true, (31867/250000)⟩, ⟨678, true, (53537/500000)⟩, ⟨167, true, (180947/1000000)⟩, ⟨469, true, (4539/10000)⟩, ⟨467, true, (92931/500000)⟩, ⟨146, true, (22969/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨137, false, (402261/1000000)⟩, ⟨179, true, (24839/250000)⟩, ⟨679, true, (31867/250000)⟩, ⟨678, true, (53537/500000)⟩, ⟨167, true, (180947/1000000)⟩, ⟨469, true, (4539/10000)⟩, ⟨467, true, (92931/500000)⟩, ⟨146, true, (22969/50000)⟩, ⟨378, false, (95343/250000)⟩, ⟨137, true, (130567/500000)⟩, ⟨347, false, (485619/1000000)⟩, ⟨134, true, (70863/100000)⟩, ⟨38, true, (344027/1000000)⟩, ⟨379, true, (98861/500000)⟩, ⟨39, true, (118857/500000)⟩, ⟨46, true, (62471/250000)⟩, ⟨149, true, (102541/1000000)⟩, ⟨578, true, (8919/62500)⟩, ⟨479, true, (122131/1000000)⟩, ⟨13, true, (188263/1000000)⟩, ⟨569, true, (349123/1000000)⟩, ⟨14, true, (354831/1000000)⟩, ⟨37, true, (310133/1000000)⟩, ⟨17, true, (168831/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨589, false, (623443860087/1000000000000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (157101/250000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 17, 19, 24, 26, 27, 29, 31, 33, 37, 40, 44, 46, 47, 53, 54, 56, 57, 59, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [10, 6, 35, 37, 19, 21, 23], ⟨16, true, (13243/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [11, 7, 36, 38, 12, 10], ⟨136, true, (185717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [12, 8, 37, 39, 38, 15], ⟨369, true, (42693/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,7, false⟩, [13, 9, 38, 40, 3, 35], ⟨167, false, (230379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,4, true⟩, [30, 9, 1, 41, 30], ⟨346, false, (113/625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,9, false⟩, [31, 10, 2, 42, 31], ⟨369, false, (64643/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [32, 11, 3, 43, 33, 22], ⟨146, false, (570341/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [33, 12, 4, 44, 33], ⟨469, false, (5417/10000)⟩⟩]
def state21 : List Endpoint := [⟨469, false, (5417/10000)⟩, ⟨146, false, (570341/1000000)⟩, ⟨369, false, (64643/250000)⟩, ⟨346, false, (113/625)⟩, ⟨167, false, (230379/1000000)⟩, ⟨369, true, (42693/250000)⟩, ⟨136, true, (185717/1000000)⟩, ⟨16, true, (13243/62500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, false⟩, [16, 11, 42, 43, 30, 20], ⟨36, true, (159521/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 13, 15, 41, 42, 40, 29], ⟨579, true, (134763/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 12, 28, 16, 31, 9, 49], ⟨17, true, (22677/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,4, true⟩, [3, 13, 29, 17, 6, 37], ⟨347, false, (237549/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [37, 42, 2, 29, 53, 24, 26], ⟨37, true, (159487/500000)⟩⟩, ⟨.polynomial 49, [4, 28, 50], ⟨34, true, (100481/200000)⟩⟩, ⟨.polynomial 0, [5, 52, 48], ⟨38, true, (345521/1000000)⟩⟩, ⟨.polynomial 35, [55, 4, 47], ⟨14, true, (45927/125000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (45927/125000)⟩, ⟨38, true, (345521/1000000)⟩, ⟨34, true, (100481/200000)⟩, ⟨37, true, (159487/500000)⟩, ⟨347, false, (237549/500000)⟩, ⟨17, true, (22677/125000)⟩, ⟨579, true, (134763/1000000)⟩, ⟨36, true, (159521/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨14, true, (45927/125000)⟩, ⟨38, true, (345521/1000000)⟩, ⟨34, true, (100481/200000)⟩, ⟨37, true, (159487/500000)⟩, ⟨347, false, (237549/500000)⟩, ⟨469, false, (5417/10000)⟩, ⟨369, false, (64643/250000)⟩, ⟨167, false, (230379/1000000)⟩, ⟨369, true, (42693/250000)⟩, ⟨136, true, (185717/1000000)⟩, ⟨179, true, (24839/250000)⟩, ⟨679, true, (31867/250000)⟩, ⟨469, true, (4539/10000)⟩, ⟨146, true, (22969/50000)⟩, ⟨378, false, (95343/250000)⟩, ⟨123, true, (279/1000)⟩, ⟨349, false, (100683890123/125000000000)⟩, ⟨134, false, (216415696221/250000000000)⟩, ⟨124, false, (218038424463/250000000000)⟩, ⟨38, false, (116369539357/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 8, 10, 12, 13, 14, 17, 18, 21, 23, 24, 40, 42, 43, 44, 45, 46, 48, 50, 51, 53, 54, 58] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [24, 9, 13], ⟨134, true, (738097/1000000)⟩⟩, ⟨.polynomial 37, [5, 25, 24], ⟨467, false, (144549/500000)⟩⟩, ⟨.polynomial 61, [26, 10, 14], ⟨349, true, (89709/125000)⟩⟩, ⟨.polynomial 41, [6, 25, 4, 26, 17], ⟨36, true, (162041/1000000)⟩⟩, ⟨.polynomial 5, [30, 3, 4, 19, 22], ⟨13, true, (2453/12500)⟩⟩, ⟨.polynomial 43, [29, 16, 28, 17, 3], ⟨369, true, (9351/50000)⟩⟩, ⟨.polynomial 43, [30, 17, 29, 18, 12], ⟨467, true, (209099/1000000)⟩⟩, ⟨.polynomial 62, [28, 18, 0, 17, 14], ⟨479, true, (28327/200000)⟩⟩]
def state23 : List Endpoint := [⟨479, true, (28327/200000)⟩, ⟨467, true, (209099/1000000)⟩, ⟨369, true, (9351/50000)⟩, ⟨13, true, (2453/12500)⟩, ⟨36, true, (162041/1000000)⟩, ⟨349, true, (89709/125000)⟩, ⟨467, false, (144549/500000)⟩, ⟨134, true, (738097/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [5, 19, 2, 0, 13], ⟨379, true, (8711/40000)⟩⟩, ⟨.polynomial 19, [11, 19, 9, 0, 4, 1, 26], ⟨79, true, (182201/1000000)⟩⟩, ⟨.polynomial 26, [34, 33, 3], ⟨347, true, (395099/1000000)⟩⟩, ⟨.polynomial 27, [27, 2, 3], ⟨347, false, (223031/500000)⟩⟩, ⟨.polynomial 27, [1, 28, 4], ⟨379, false, (134369/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [32, 35, 38, 9, 3, 4, 33], ⟨679, true, (135751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 7,9, true⟩, [2, 7, 37, 38, 1, 6], ⟨679, false, (2543/20000)⟩⟩]
def state24 : List Endpoint := [⟨679, false, (2543/20000)⟩, ⟨679, true, (135751/1000000)⟩, ⟨379, false, (134369/500000)⟩, ⟨347, false, (223031/500000)⟩, ⟨347, true, (395099/1000000)⟩, ⟨79, true, (182201/1000000)⟩, ⟨379, true, (8711/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact false_of_endpoints (index := areaIndex (6,7,9))
    (l := 1) (u := 0) (low := (135751/1000000)) (high := (2543/20000))
    hstate24 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmppm
