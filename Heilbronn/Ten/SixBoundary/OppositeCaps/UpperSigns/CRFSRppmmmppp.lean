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

/-! The scalar contradiction of the CR/FS route Rppmmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmppp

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (4,6,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,1) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨378, false, (151667990289/275000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (1783643514007/2761000000000)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,7,8) false (151667990289/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((151667990289/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,7) true (1783643514007/2761000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((1783643514007/2761000000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,2,8) true (85096428203/151250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((85096428203/151250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 8 9
def clause : Clause := [[(-1,[348, 69]), (-1,[489, 36]), (1,[389, 46]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (-1,[469, 237]), (1,[269, 347]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(1,[36, 378]), (-1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨9,3,4,6,7⟩
def clause : Clause := [[(-1,[349, 679]), (-1,[369, 479]), (1,[379, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(1,[36, 247]), (-1,[367, 24]), (-1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(-1,[267, 149]), (-1,[679, 124]), (1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 3 6 7 9
def clause : Clause := [[(-1,[367, 149]), (-1,[679, 134]), (1,[379, 146]), (-1,[369, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 7 3 4 6 8
def clause : Clause := [[(-1,[346, 178]), (1,[468, 137]), (-1,[368, 147]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [9, 43, 33], ⟨347, false, (32123/50000)⟩⟩, ⟨.polynomial 0, [10, 52, 34], ⟨379, false, (22823/50000)⟩⟩, ⟨.polynomial 1, [84, 74, 82, 76, 23], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [87, 63, 85, 67, 24], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [88, 60, 83, 68, 25], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [88, 60, 87, 61, 19], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [86, 62, 0, 63, 27], ⟨289, true, (73633/250000)⟩⟩, ⟨.polynomial 6, [3, 57, 68, 59, 13], ⟨234, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨289, true, (73633/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨379, false, (22823/50000)⟩, ⟨347, false, (32123/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [0, 47, 67, 60, 22], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 8, [1, 41, 65, 59, 18], ⟨248, true, (114221/1000000)⟩⟩, ⟨.polynomial 9, [68, 46, 66, 48, 24], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [93, 63, 85, 7, 25], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 11, [94, 48, 78, 72, 28], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [1, 49, 79, 65, 29], ⟨139, true, (98979/1000000)⟩⟩, ⟨.polynomial 13, [66, 40, 61, 52, 17], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 14, [66, 37, 59, 4, 13], ⟨478, true, (59973/500000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (59973/500000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨248, true, (114221/1000000)⟩, ⟨346, true, (107961/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 46, 2, 56, 23], ⟨149, true, (97939/1000000)⟩⟩, ⟨.polynomial 16, [66, 39, 59, 6, 19], ⟨379, true, (33347/250000)⟩⟩, ⟨.polynomial 17, [70, 83, 55, 94, 68, 86, 24], ⟨46, true, (71839/500000)⟩⟩, ⟨.polynomial 18, [2, 95, 5, 0, 68, 87, 29], ⟨69, true, (100253/1000000)⟩⟩, ⟨.polynomial 19, [70, 0, 52, 96, 69, 85, 24], ⟨46, true, (28931/200000)⟩⟩, ⟨.polynomial 20, [89, 11, 86, 81, 18, 80, 42], ⟨168, true, (31457/250000)⟩⟩, ⟨.polynomial 21, [49, 14, 68, 82, 7, 81, 35], ⟨136, true, (33183/250000)⟩⟩, ⟨.polynomial 22, [69, 79, 46, 15, 5, 82, 36], ⟨369, true, (67317/500000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (67317/500000)⟩, ⟨136, true, (33183/250000)⟩, ⟨168, true, (31457/250000)⟩, ⟨46, true, (28931/200000)⟩, ⟨69, true, (100253/1000000)⟩, ⟨46, true, (71839/500000)⟩, ⟨379, true, (33347/250000)⟩, ⟨149, true, (97939/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [102, 11, 73, 106, 95, 20, 38], ⟨39, true, (143649/1000000)⟩⟩, ⟨.polynomial 24, [47, 77, 49, 76, 50, 75, 34], ⟨178, true, (23933/200000)⟩⟩, ⟨.polynomial 25, [85, 8, 60, 88, 82, 72, 25], ⟨269, true, (40039/250000)⟩⟩, ⟨.polynomial 26, [80, 10, 49, 87, 20, 65, 30], ⟨279, true, (7919/50000)⟩⟩, ⟨.polynomial 27, [72, 11, 50, 80, 70, 66, 31], ⟨379, true, (156461/1000000)⟩⟩, ⟨.polynomial 28, [20, 3, 75, 66, 80, 7, 35], ⟨467, true, (53603/500000)⟩⟩, ⟨.polynomial 29, [22, 53, 86, 76, 25, 0, 39], ⟨267, true, (103737/1000000)⟩⟩, ⟨.polynomial 30, [91, 96, 105, 85, 113, 66, 52], ⟨168, true, (71839/500000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (71839/500000)⟩, ⟨267, true, (103737/1000000)⟩, ⟨467, true, (53603/500000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨279, true, (7919/50000)⟩, ⟨269, true, (40039/250000)⟩, ⟨178, true, (23933/200000)⟩, ⟨39, true, (143649/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨168, true, (71839/500000)⟩, ⟨267, true, (103737/1000000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨279, true, (7919/50000)⟩, ⟨269, true, (40039/250000)⟩, ⟨39, true, (143649/1000000)⟩, ⟨369, true, (67317/500000)⟩, ⟨136, true, (33183/250000)⟩, ⟨46, true, (28931/200000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨478, true, (59973/500000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨289, true, (73633/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨378, false, (151667990289/275000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 3, 4, 5, 7, 8, 9, 11, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 60, 61, 62, 63, 64, 67, 70, 72, 73, 76, 77, 78, 80, 81, 82, 83, 84, 86, 88, 90, 91, 92, 93, 95, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 113, 114, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [62, 68, 73, 61, 18, 49, 40], ⟨689, true, (72529/500000)⟩⟩, ⟨.polynomial 32, [80, 42, 74, 54, 6, 11, 30], ⟨78, true, (151449/1000000)⟩⟩, ⟨.polynomial 33, [62, 43, 11, 55, 13, 12, 31], ⟨178, true, (125219/1000000)⟩⟩, ⟨.polynomial 34, [82, 46, 78, 5, 16, 17, 33], ⟨79, true, (6071/62500)⟩⟩, ⟨.polynomial 35, [69, 45, 54, 21, 67, 46, 26], ⟨127, true, (2632/15625)⟩⟩, ⟨.polynomial 36, [20, 46, 60, 53, 64, 4, 29], ⟨467, true, (110809/1000000)⟩⟩, ⟨.polynomial 37, [86, 14, 70], ⟨24, true, (66131/200000)⟩⟩, ⟨.polynomial 38, [81, 3, 21], ⟨49, true, (2347/8000)⟩⟩]
def state4 : List Endpoint := [⟨49, true, (2347/8000)⟩, ⟨24, true, (66131/200000)⟩, ⟨467, true, (110809/1000000)⟩, ⟨127, true, (2632/15625)⟩, ⟨79, true, (6071/62500)⟩, ⟨178, true, (125219/1000000)⟩, ⟨78, true, (151449/1000000)⟩, ⟨689, true, (72529/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [72, 9, 2], ⟨247, true, (153773/500000)⟩⟩, ⟨.polynomial 40, [24, 64, 3], ⟨347, true, (31177/100000)⟩⟩, ⟨.polynomial 41, [39, 12, 24], ⟨347, false, (14219/25000)⟩⟩, ⟨.polynomial 42, [18, 65, 11], ⟨138, true, (36941/100000)⟩⟩, ⟨.polynomial 43, [66, 18, 11], ⟨389, true, (93173/250000)⟩⟩, ⟨.polynomial 44, [63, 23, 10], ⟨148, true, (67633/200000)⟩⟩, ⟨.polynomial 45, [24, 28, 55], ⟨489, true, (63237/200000)⟩⟩, ⟨.polynomial 46, [3, 40], ⟨137, true, (170253/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, true, (170253/1000000)⟩, ⟨489, true, (63237/200000)⟩, ⟨148, true, (67633/200000)⟩, ⟨389, true, (93173/250000)⟩, ⟨138, true, (36941/100000)⟩, ⟨347, false, (14219/25000)⟩, ⟨347, true, (31177/100000)⟩, ⟨247, true, (153773/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [32], ⟨123, true, (21567/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [57, 81, 25, 97, 93, 83, 75], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 79, 86, 98, 93, 83, 4], ⟨146, true, (178689/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [58, 80, 87, 99, 11, 81, 4], ⟨469, true, (363367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [57, 2, 88, 97, 94, 10, 30], ⟨467, true, (132963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [58, 3, 89, 98, 91, 5, 18], ⟨167, true, (27701/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [58, 74, 93, 96, 91, 31, 68], ⟨179, true, (18737/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [58, 73, 93, 97, 91, 72, 23], ⟨678, true, (99259/1000000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (99259/1000000)⟩, ⟨179, true, (18737/200000)⟩, ⟨167, true, (27701/250000)⟩, ⟨467, true, (132963/1000000)⟩, ⟨469, true, (363367/1000000)⟩, ⟨146, true, (178689/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨123, true, (21567/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 68, 22, 95, 61, 52], ⟨378, false, (248207/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [58, 75, 20, 16, 87, 34], ⟨479, true, (108001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [58, 6, 30, 90, 42, 83], ⟨346, true, (118341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 7, 31, 91, 93, 85, 14], ⟨368, true, (30669/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [60, 2, 31, 19, 109, 103, 97], ⟨17, true, (126609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [59, 79, 13, 19, 111, 22, 110], ⟨27, true, (69581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [60, 80, 14, 20, 87, 39], ⟨479, true, (108473/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [20, 10, 86, 4, 113, 24, 1], ⟨26, true, (17683/125000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (17683/125000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨27, true, (69581/500000)⟩, ⟨17, true, (126609/1000000)⟩, ⟨368, true, (30669/250000)⟩, ⟨346, true, (118341/1000000)⟩, ⟨479, true, (108001/1000000)⟩, ⟨378, false, (248207/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨26, true, (17683/125000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨17, true, (126609/1000000)⟩, ⟨368, true, (30669/250000)⟩, ⟨346, true, (118341/1000000)⟩, ⟨378, false, (248207/500000)⟩, ⟨678, true, (99259/1000000)⟩, ⟨179, true, (18737/200000)⟩, ⟨167, true, (27701/250000)⟩, ⟨467, true, (132963/1000000)⟩, ⟨469, true, (363367/1000000)⟩, ⟨146, true, (178689/500000)⟩, ⟨123, true, (21567/200000)⟩, ⟨137, true, (170253/1000000)⟩, ⟨489, true, (63237/200000)⟩, ⟨347, false, (14219/25000)⟩, ⟨347, true, (31177/100000)⟩, ⟨127, true, (2632/15625)⟩, ⟨79, true, (6071/62500)⟩, ⟨178, true, (125219/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (103737/1000000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨279, true, (7919/50000)⟩, ⟨39, true, (143649/1000000)⟩, ⟨46, true, (28931/200000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 27, 28, 29, 31, 32, 33, 34, 35, 37, 40, 41, 43, 44, 45, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 76, 77, 78, 79, 81, 82, 83, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 110, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [15, 9, 61, 4, 30, 77, 2], ⟨16, true, (2179/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [16, 10, 62, 5, 13, 70, 18], ⟨126, true, (54073/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [17, 11, 63, 6, 35, 69, 26], ⟨269, true, (21309/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [18, 12, 64, 7, 68, 16], ⟨136, true, (74451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [19, 13, 65, 8, 67, 27], ⟨369, true, (146033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [20, 14, 66, 9, 33, 32, 12], ⟨169, true, (47809/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [48, 16, 1, 10, 49, 33], ⟨146, false, (291401/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [49, 17, 2, 11, 49], ⟨469, false, (282043/500000)⟩⟩]
def state8 : List Endpoint := [⟨469, false, (282043/500000)⟩, ⟨146, false, (291401/500000)⟩, ⟨169, true, (47809/500000)⟩, ⟨369, true, (146033/1000000)⟩, ⟨136, true, (74451/500000)⟩, ⟨269, true, (21309/100000)⟩, ⟨126, true, (54073/250000)⟩, ⟨16, true, (2179/15625)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 4,8, true⟩, [50, 9, 31, 24, 72, 22], ⟨478, true, (26233/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [48, 30, 12, 5, 32, 16, 62], ⟨679, true, (3323/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 18, 19, 69, 70, 66, 65], ⟨579, true, (3067/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 1, 12, 20, 88, 10, 84], ⟨17, true, (34249/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 2, 13, 21, 81, 10, 41], ⟨127, true, (58151/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [5, 3, 14, 22, 78, 9, 41], ⟨137, true, (110373/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [6, 4, 15, 23, 77, 9], ⟨379, true, (39727/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [51, 68, 16, 6, 26, 36, 9], ⟨167, true, (68927/500000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (68927/500000)⟩, ⟨379, true, (39727/250000)⟩, ⟨137, true, (110373/500000)⟩, ⟨127, true, (58151/250000)⟩, ⟨17, true, (34249/250000)⟩, ⟨579, true, (3067/25000)⟩, ⟨679, true, (3323/31250)⟩, ⟨478, true, (26233/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [51, 35, 70, 73, 91, 15, 88], ⟨67, true, (126367/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [51, 70, 6, 71, 97, 95, 42], ⟨37, true, (216639/1000000)⟩⟩, ⟨.polynomial 48, [18, 44, 86], ⟨24, true, (379119/1000000)⟩⟩, ⟨.polynomial 49, [98, 45, 23], ⟨34, true, (88999/250000)⟩⟩, ⟨.polynomial 50, [99, 92, 23], ⟨38, true, (77169/250000)⟩⟩, ⟨.polynomial 51, [97, 9, 80], ⟨14, true, (80749/250000)⟩⟩, ⟨.polynomial 52, [98, 40, 23], ⟨49, true, (298609/1000000)⟩⟩, ⟨.polynomial 53, [69, 91, 21], ⟨146, false, (567203/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, false, (567203/1000000)⟩, ⟨49, true, (298609/1000000)⟩, ⟨14, true, (80749/250000)⟩, ⟨38, true, (77169/250000)⟩, ⟨34, true, (88999/250000)⟩, ⟨24, true, (379119/1000000)⟩, ⟨37, true, (216639/1000000)⟩, ⟨67, true, (126367/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨146, false, (567203/1000000)⟩, ⟨49, true, (298609/1000000)⟩, ⟨14, true, (80749/250000)⟩, ⟨38, true, (77169/250000)⟩, ⟨34, true, (88999/250000)⟩, ⟨24, true, (379119/1000000)⟩, ⟨37, true, (216639/1000000)⟩, ⟨67, true, (126367/1000000)⟩, ⟨167, true, (68927/500000)⟩, ⟨379, true, (39727/250000)⟩, ⟨137, true, (110373/500000)⟩, ⟨127, true, (58151/250000)⟩, ⟨17, true, (34249/250000)⟩, ⟨579, true, (3067/25000)⟩, ⟨679, true, (3323/31250)⟩, ⟨478, true, (26233/200000)⟩, ⟨469, false, (282043/500000)⟩, ⟨369, true, (146033/1000000)⟩, ⟨269, true, (21309/100000)⟩, ⟨126, true, (54073/250000)⟩, ⟨16, true, (2179/15625)⟩, ⟨26, true, (17683/125000)⟩, ⟨479, true, (108473/1000000)⟩, ⟨368, true, (30669/250000)⟩, ⟨346, true, (118341/1000000)⟩, ⟨378, false, (248207/500000)⟩, ⟨678, true, (99259/1000000)⟩, ⟨179, true, (18737/200000)⟩, ⟨467, true, (132963/1000000)⟩, ⟨178, true, (125219/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨168, true, (71839/500000)⟩, ⟨267, true, (103737/1000000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 43, 44, 45, 46, 51, 53, 55, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 105, 106] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [46, 11, 56], ⟨247, false, (550891/1000000)⟩⟩, ⟨.polynomial 55, [20, 64, 32], ⟨128, true, (45297/100000)⟩⟩, ⟨.polynomial 56, [26, 60, 30], ⟨347, true, (21519/62500)⟩⟩, ⟨.polynomial 0, [45, 12, 25], ⟨347, false, (561079/1000000)⟩⟩, ⟨.polynomial 0, [46, 1, 26], ⟨379, false, (375683/1000000)⟩⟩, ⟨.polynomial 57, [63, 28, 31], ⟨378, true, (62987/200000)⟩⟩, ⟨.polynomial 58, [29, 23, 36], ⟨389, true, (413767/1000000)⟩⟩, ⟨.polynomial 59, [63, 35, 15], ⟨146, true, (363817/1000000)⟩⟩]
def state11 : List Endpoint := [⟨146, true, (363817/1000000)⟩, ⟨389, true, (413767/1000000)⟩, ⟨378, true, (62987/200000)⟩, ⟨379, false, (375683/1000000)⟩, ⟨347, false, (561079/1000000)⟩, ⟨347, true, (21519/62500)⟩, ⟨128, true, (45297/100000)⟩, ⟨247, false, (550891/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [64, 23, 37], ⟨148, true, (43673/125000)⟩⟩, ⟨.polynomial 61, [24, 31, 62], ⟨489, true, (166319/500000)⟩⟩, ⟨.polynomial 2, [84, 76, 83, 45, 62], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [85, 75, 47, 46, 63], ⟨239, true, (109673/1000000)⟩⟩, ⟨.polynomial 4, [17, 46, 85, 76, 58], ⟨29, true, (115679/1000000)⟩⟩, ⟨.polynomial 62, [19, 36, 16, 71, 38], ⟨36, true, (22273/200000)⟩⟩, ⟨.polynomial 63, [81, 74, 2, 75, 52], ⟨234, true, (108321/1000000)⟩⟩, ⟨.polynomial 64, [39, 24, 75, 73, 11], ⟨369, true, (37137/250000)⟩⟩]
def state12 : List Endpoint := [⟨369, true, (37137/250000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨36, true, (22273/200000)⟩, ⟨29, true, (115679/1000000)⟩, ⟨239, true, (109673/1000000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨489, true, (166319/500000)⟩, ⟨148, true, (43673/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [1, 8, 81, 78, 62], ⟨346, true, (59299/500000)⟩⟩, ⟨.polynomial 8, [2, 7, 81, 78, 59], ⟨248, true, (60699/500000)⟩⟩, ⟨.polynomial 65, [15, 51, 78, 74, 61], ⟨479, true, (28027/250000)⟩⟩, ⟨.polynomial 10, [92, 81, 21, 8, 65], ⟨13, true, (56731/500000)⟩⟩, ⟨.polynomial 66, [93, 11, 22, 18, 66], ⟨18, true, (101997/500000)⟩⟩, ⟨.polynomial 12, [1, 54, 91, 83, 69], ⟨139, true, (12559/125000)⟩⟩, ⟨.polynomial 14, [19, 75, 16, 3, 17], ⟨478, true, (44803/250000)⟩⟩, ⟨.polynomial 67, [82, 76, 17, 36, 18], ⟨578, true, (15733/125000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (15733/125000)⟩, ⟨478, true, (44803/250000)⟩, ⟨139, true, (12559/125000)⟩, ⟨18, true, (101997/500000)⟩, ⟨13, true, (56731/500000)⟩, ⟨479, true, (28027/250000)⟩, ⟨248, true, (60699/500000)⟩, ⟨346, true, (59299/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [84, 78, 2, 81, 64], ⟨149, true, (98123/1000000)⟩⟩, ⟨.polynomial 68, [85, 39, 9, 6, 41], ⟨379, true, (40087/250000)⟩⟩, ⟨.polynomial 69, [4, 79, 19, 53, 21], ⟨189, true, (128053/1000000)⟩⟩, ⟨.polynomial 17, [89, 96, 18, 13, 88, 47, 66], ⟨46, true, (6749/40000)⟩⟩, ⟨.polynomial 70, [86, 33, 35, 13, 34, 93, 27], ⟨36, true, (125421/1000000)⟩⟩, ⟨.polynomial 20, [49, 11, 98, 95, 8, 94, 81], ⟨168, true, (145569/1000000)⟩⟩, ⟨.polynomial 21, [38, 15, 88, 96, 40, 95, 29], ⟨136, true, (181531/1000000)⟩⟩, ⟨.polynomial 22, [89, 95, 45, 16, 5, 96, 30], ⟨369, true, (165137/1000000)⟩⟩]
def state14 : List Endpoint := [⟨369, true, (165137/1000000)⟩, ⟨136, true, (181531/1000000)⟩, ⟨168, true, (145569/1000000)⟩, ⟨36, true, (125421/1000000)⟩, ⟨46, true, (6749/40000)⟩, ⟨189, true, (128053/1000000)⟩, ⟨379, true, (40087/250000)⟩, ⟨149, true, (98123/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨369, true, (165137/1000000)⟩, ⟨136, true, (181531/1000000)⟩, ⟨168, true, (145569/1000000)⟩, ⟨36, true, (125421/1000000)⟩, ⟨46, true, (6749/40000)⟩, ⟨189, true, (128053/1000000)⟩, ⟨149, true, (98123/1000000)⟩, ⟨578, true, (15733/125000)⟩, ⟨478, true, (44803/250000)⟩, ⟨139, true, (12559/125000)⟩, ⟨13, true, (56731/500000)⟩, ⟨479, true, (28027/250000)⟩, ⟨346, true, (59299/500000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨29, true, (115679/1000000)⟩, ⟨239, true, (109673/1000000)⟩, ⟨489, true, (166319/500000)⟩, ⟨389, true, (413767/1000000)⟩, ⟨378, true, (62987/200000)⟩, ⟨379, false, (375683/1000000)⟩, ⟨347, true, (21519/62500)⟩, ⟨146, false, (567203/1000000)⟩, ⟨49, true, (298609/1000000)⟩, ⟨14, true, (80749/250000)⟩, ⟨34, true, (88999/250000)⟩, ⟨24, true, (379119/1000000)⟩, ⟨37, true, (216639/1000000)⟩, ⟨127, true, (58151/250000)⟩, ⟨17, true, (34249/250000)⟩, ⟨679, true, (3323/31250)⟩, ⟨269, true, (21309/100000)⟩, ⟨126, true, (54073/250000)⟩, ⟨26, true, (17683/125000)⟩, ⟨368, true, (30669/250000)⟩, ⟨378, false, (248207/500000)⟩, ⟨179, true, (18737/200000)⟩, ⟨267, true, (103737/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 17, 19, 20, 22, 25, 26, 27, 29, 32, 33, 34, 36, 37, 38, 43, 44, 46, 50, 51, 53, 55, 57, 59, 64, 69, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [59, 30, 16, 65, 17, 62, 40], ⟨268, true, (107709/1000000)⟩⟩, ⟨.polynomial 24, [52, 61, 6, 21, 36, 60, 41], ⟨178, true, (141641/1000000)⟩⟩, ⟨.polynomial 72, [38, 8, 31, 65, 32, 56, 23], ⟨279, true, (182991/1000000)⟩⟩, ⟨.polynomial 27, [21, 9, 54, 63, 20, 57, 40], ⟨379, true, (177857/1000000)⟩⟩, ⟨.polynomial 27, [22, 10, 55, 64, 21, 58, 23], ⟨148, true, (356483/1000000)⟩⟩, ⟨.polynomial 28, [17, 3, 61, 0, 25, 7, 43], ⟨467, true, (14503/100000)⟩⟩, ⟨.polynomial 29, [19, 35, 67, 62, 21, 0, 46], ⟨267, true, (3469/31250)⟩⟩, ⟨.polynomial 30, [70, 73, 30, 6, 77, 60, 57], ⟨168, true, (156493/1000000)⟩⟩]
def state15 : List Endpoint := [⟨168, true, (156493/1000000)⟩, ⟨267, true, (3469/31250)⟩, ⟨467, true, (14503/100000)⟩, ⟨148, true, (356483/1000000)⟩, ⟨379, true, (177857/1000000)⟩, ⟨279, true, (182991/1000000)⟩, ⟨178, true, (141641/1000000)⟩, ⟨268, true, (107709/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [69, 74, 30, 7, 22, 61, 58], ⟨689, true, (155743/1000000)⟩⟩, ⟨.polynomial 73, [33, 7, 32, 27, 19, 17, 50], ⟨78, true, (12299/62500)⟩⟩, ⟨.polynomial 74, [35, 45, 33, 7, 80, 21, 54], ⟨79, true, (119851/1000000)⟩⟩, ⟨.polynomial 37, [43, 15, 73], ⟨24, true, (403189/1000000)⟩⟩, ⟨.polynomial 75, [15, 78, 45], ⟨38, true, (341097/1000000)⟩⟩, ⟨.polynomial 38, [82, 2, 24], ⟨49, true, (324959/1000000)⟩⟩, ⟨.polynomial 39, [76, 7, 8], ⟨247, true, (174519/500000)⟩⟩, ⟨.polynomial 40, [27, 71, 9], ⟨347, true, (89157/250000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (89157/250000)⟩, ⟨247, true, (174519/500000)⟩, ⟨49, true, (324959/1000000)⟩, ⟨38, true, (341097/1000000)⟩, ⟨24, true, (403189/1000000)⟩, ⟨79, true, (119851/1000000)⟩, ⟨78, true, (12299/62500)⟩, ⟨689, true, (155743/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [56, 12, 27], ⟨347, false, (107699/200000)⟩⟩, ⟨.polynomial 42, [18, 50, 9], ⟨138, true, (4607/10000)⟩⟩, ⟨.polynomial 44, [72, 26, 16], ⟨148, true, (413853/1000000)⟩⟩, ⟨.polynomial 45, [27, 30, 70], ⟨489, true, (1201/3125)⟩⟩, ⟨.polynomial 46, [2, 54], ⟨137, true, (237143/1000000)⟩⟩, ⟨.polynomial 47, [34], ⟨123, true, (108321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [72, 84, 26, 54, 9, 86, 81], ⟨368, true, (126439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 22, 89, 55, 46, 86, 4], ⟨146, true, (203583/500000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (203583/500000)⟩, ⟨368, true, (126439/1000000)⟩, ⟨123, true, (108321/1000000)⟩, ⟨137, true, (237143/1000000)⟩, ⟨489, true, (1201/3125)⟩, ⟨148, true, (413853/1000000)⟩, ⟨138, true, (4607/10000)⟩, ⟨347, false, (107699/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 23, 90, 56, 93, 9, 32], ⟨467, true, (156999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [74, 24, 91, 57, 11, 86, 5], ⟨469, true, (200443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [75, 25, 92, 58, 15, 23, 77], ⟨679, true, (22603/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [75, 84, 95, 53, 74, 66], ⟨378, false, (19603/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 5, 94, 31, 56, 7, 26], ⟨167, true, (77151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [75, 83, 57, 98, 95, 82, 21], ⟨678, true, (100841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 37, 20, 98, 97, 82, 35], ⟨179, true, (96719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [75, 7, 62, 93, 75], ⟨126, false, (376329/1000000)⟩⟩]
def state18 : List Endpoint := [⟨126, false, (376329/1000000)⟩, ⟨179, true, (96719/1000000)⟩, ⟨678, true, (100841/1000000)⟩, ⟨167, true, (77151/500000)⟩, ⟨378, false, (19603/40000)⟩, ⟨679, true, (22603/200000)⟩, ⟨469, true, (200443/500000)⟩, ⟨467, true, (156999/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨126, false, (376329/1000000)⟩, ⟨179, true, (96719/1000000)⟩, ⟨678, true, (100841/1000000)⟩, ⟨167, true, (77151/500000)⟩, ⟨378, false, (19603/40000)⟩, ⟨679, true, (22603/200000)⟩, ⟨469, true, (200443/500000)⟩, ⟨467, true, (156999/1000000)⟩, ⟨146, true, (203583/500000)⟩, ⟨123, true, (108321/1000000)⟩, ⟨137, true, (237143/1000000)⟩, ⟨138, true, (4607/10000)⟩, ⟨347, false, (107699/200000)⟩, ⟨347, true, (89157/250000)⟩, ⟨247, true, (174519/500000)⟩, ⟨24, true, (403189/1000000)⟩, ⟨689, true, (155743/1000000)⟩, ⟨267, true, (3469/31250)⟩, ⟨279, true, (182991/1000000)⟩, ⟨369, true, (165137/1000000)⟩, ⟨136, true, (181531/1000000)⟩, ⟨189, true, (128053/1000000)⟩, ⟨149, true, (98123/1000000)⟩, ⟨478, true, (44803/250000)⟩, ⟨139, true, (12559/125000)⟩, ⟨13, true, (56731/500000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨239, true, (109673/1000000)⟩, ⟨14, true, (80749/250000)⟩, ⟨127, true, (58151/250000)⟩, ⟨126, true, (54073/250000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 20, 23, 25, 29, 32, 33, 37, 38, 40, 41, 42, 45, 47, 55, 59, 63, 70, 72, 73, 74, 75, 76, 78, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [36, 8, 30, 49, 26, 47], ⟨346, true, (24791/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,1, false⟩, [37, 9, 31, 50, 10, 34], ⟨136, false, (326009/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 10, 32, 51, 53, 48, 13], ⟨368, true, (66007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [39, 45, 32, 17, 12, 36], ⟨137, false, (422963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [40, 46, 33, 18, 52, 26], ⟨479, true, (112711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 0, 23, 19, 61, 33, 59], ⟨17, true, (141017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [39, 48, 16, 19, 63, 21, 62], ⟨27, true, (44231/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [40, 49, 17, 20, 52, 29], ⟨479, true, (2839/25000)⟩⟩]
def state19 : List Endpoint := [⟨479, true, (2839/25000)⟩, ⟨27, true, (44231/250000)⟩, ⟨17, true, (141017/1000000)⟩, ⟨479, true, (112711/1000000)⟩, ⟨137, false, (422963/1000000)⟩, ⟨368, true, (66007/500000)⟩, ⟨136, false, (326009/1000000)⟩, ⟨346, true, (24791/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [20, 15, 52, 7, 65, 23, 1], ⟨26, true, (165889/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [21, 16, 53, 8, 34, 37, 3], ⟨16, true, (19499/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [22, 17, 54, 9, 19, 60, 39], ⟨126, true, (119039/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [23, 18, 55, 10, 38, 59, 29], ⟨269, true, (45493/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,4, true⟩, [44, 18, 31, 11, 38, 47], ⟨246, false, (225237/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,4, true⟩, [45, 19, 32, 12, 45], ⟨346, false, (262437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [46, 20, 33, 13, 47, 36], ⟨146, false, (555959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [47, 21, 34, 14, 47], ⟨469, false, (67421/125000)⟩⟩]
def state20 : List Endpoint := [⟨469, false, (67421/125000)⟩, ⟨146, false, (555959/1000000)⟩, ⟨346, false, (262437/1000000)⟩, ⟨246, false, (225237/1000000)⟩, ⟨269, true, (45493/200000)⟩, ⟨126, true, (119039/500000)⟩, ⟨16, true, (19499/125000)⟩, ⟨26, true, (165889/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 1,9, true⟩, [20, 18, 13, 60, 40, 17, 37], ⟨169, true, (103437/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 20, 24, 59, 43, 26, 69], ⟨237, true, (50789/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [3, 21, 25, 60, 54, 5], ⟨247, false, (524289/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [4, 22, 26, 61, 52, 5], ⟨347, false, (33157/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [4, 25, 12, 27, 48, 10, 74], ⟨17, true, (77227/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [5, 26, 13, 28, 68, 41, 45], ⟨137, true, (241901/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,9, true⟩, [6, 27, 14, 29, 67, 41], ⟨379, true, (180183/1000000)⟩⟩, ⟨.polynomial 51, [78, 2, 65], ⟨14, true, (170227/500000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (170227/500000)⟩, ⟨379, true, (180183/1000000)⟩, ⟨137, true, (241901/1000000)⟩, ⟨17, true, (77227/500000)⟩, ⟨347, false, (33157/62500)⟩, ⟨247, false, (524289/1000000)⟩, ⟨237, true, (50789/500000)⟩, ⟨169, true, (103437/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 53, [73, 13, 32], ⟨124, true, (184561/250000)⟩⟩, ⟨.polynomial 53, [61, 74, 14], ⟨146, false, (545417/1000000)⟩⟩, ⟨.polynomial 76, [75, 43, 33], ⟨247, true, (361007/1000000)⟩⟩, ⟨.polynomial 77, [76, 15, 33], ⟨249, true, (721351/1000000)⟩⟩, ⟨.polynomial 78, [27, 48, 36], ⟨134, true, (178163/250000)⟩⟩, ⟨.polynomial 56, [28, 73, 36], ⟨347, true, (186977/500000)⟩⟩, ⟨.polynomial 0, [62, 0, 22], ⟨379, false, (170473/500000)⟩⟩, ⟨.polynomial 58, [28, 50, 47], ⟨389, true, (226447/500000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (226447/500000)⟩, ⟨379, false, (170473/500000)⟩, ⟨347, true, (186977/500000)⟩, ⟨134, true, (178163/250000)⟩, ⟨249, true, (721351/1000000)⟩, ⟨247, true, (361007/1000000)⟩, ⟨146, false, (545417/1000000)⟩, ⟨124, true, (184561/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨389, true, (226447/500000)⟩, ⟨379, false, (170473/500000)⟩, ⟨347, true, (186977/500000)⟩, ⟨134, true, (178163/250000)⟩, ⟨249, true, (721351/1000000)⟩, ⟨247, true, (361007/1000000)⟩, ⟨146, false, (545417/1000000)⟩, ⟨124, true, (184561/250000)⟩, ⟨14, true, (170227/500000)⟩, ⟨379, true, (180183/1000000)⟩, ⟨137, true, (241901/1000000)⟩, ⟨17, true, (77227/500000)⟩, ⟨347, false, (33157/62500)⟩, ⟨247, false, (524289/1000000)⟩, ⟨237, true, (50789/500000)⟩, ⟨169, true, (103437/1000000)⟩, ⟨469, false, (67421/125000)⟩, ⟨269, true, (45493/200000)⟩, ⟨26, true, (165889/1000000)⟩, ⟨479, true, (2839/25000)⟩, ⟨137, false, (422963/1000000)⟩, ⟨368, true, (66007/500000)⟩, ⟨136, false, (326009/1000000)⟩, ⟨126, false, (376329/1000000)⟩, ⟨179, true, (96719/1000000)⟩, ⟨167, true, (77151/500000)⟩, ⟨378, false, (19603/40000)⟩, ⟨679, true, (22603/200000)⟩, ⟨469, true, (200443/500000)⟩, ⟨146, true, (203583/500000)⟩, ⟨136, true, (181531/1000000)⟩, ⟨149, true, (98123/1000000)⟩, ⟨478, true, (44803/250000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 23, 24, 28, 29, 30, 32, 33, 35, 36, 37, 38, 40, 52, 54, 55, 58, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 83, 84, 85, 86, 88, 89] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [6, 44, 25], ⟨467, false, (59623/200000)⟩⟩, ⟨.polynomial 61, [33, 20, 43], ⟨489, true, (96443/250000)⟩⟩, ⟨.polynomial 2, [57, 9, 56, 35, 43], ⟨123, true, (57051/500000)⟩⟩, ⟨.polynomial 6, [0, 51, 53, 6, 37], ⟨234, true, (13929/125000)⟩⟩, ⟨.polynomial 10, [58, 7, 12, 1, 42], ⟨13, true, (23987/200000)⟩⟩, ⟨.polynomial 11, [59, 36, 58, 12, 44], ⟨129, true, (103297/1000000)⟩⟩, ⟨.polynomial 12, [1, 37, 59, 9, 45], ⟨139, true, (103647/1000000)⟩⟩, ⟨.polynomial 79, [58, 36, 56, 37, 30], ⟨346, true, (145481/1000000)⟩⟩]
def state23 : List Endpoint := [⟨346, true, (145481/1000000)⟩, ⟨139, true, (103647/1000000)⟩, ⟨129, true, (103297/1000000)⟩, ⟨13, true, (23987/200000)⟩, ⟨234, true, (13929/125000)⟩, ⟨123, true, (57051/500000)⟩, ⟨489, true, (96443/250000)⟩, ⟨467, false, (59623/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 80, [0, 33, 54, 37, 30], ⟨467, true, (11563/62500)⟩⟩, ⟨.polynomial 81, [1, 36, 55, 37, 8], ⟨369, true, (45053/250000)⟩⟩, ⟨.polynomial 82, [12, 34, 19, 54, 30], ⟨479, true, (12513/100000)⟩⟩, ⟨.polynomial 83, [15, 54, 5, 56, 48], ⟨149, true, (2037/20000)⟩⟩, ⟨.polynomial 68, [59, 39, 2, 1, 28], ⟨379, true, (187223/1000000)⟩⟩, ⟨.polynomial 69, [6, 55, 13, 37, 14], ⟨189, true, (39187/250000)⟩⟩, ⟨.polynomial 21, [39, 10, 60, 21, 24, 63, 27], ⟨136, true, (3229/15625)⟩⟩, ⟨.polynomial 22, [61, 19, 42, 11, 2, 64, 28], ⟨369, true, (37037/200000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (37037/200000)⟩, ⟨136, true, (3229/15625)⟩, ⟨189, true, (39187/250000)⟩, ⟨379, true, (187223/1000000)⟩, ⟨149, true, (2037/20000)⟩, ⟨479, true, (12513/100000)⟩, ⟨369, true, (45053/250000)⟩, ⟨467, true, (11563/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 71, [64, 33, 14, 67, 16, 65, 51], ⟨268, true, (374/3125)⟩⟩, ⟨.polynomial 24, [59, 20, 3, 19, 41, 65, 52], ⟨178, true, (16161/100000)⟩⟩, ⟨.polynomial 25, [67, 5, 46, 32, 22, 64, 30], ⟨269, true, (236033/1000000)⟩⟩, ⟨.polynomial 84, [65, 7, 46, 22, 3, 63, 25], ⟨379, true, (19661/100000)⟩⟩, ⟨.polynomial 85, [12, 2, 41, 64, 68, 45, 40], ⟨468, true, (118541/1000000)⟩⟩, ⟨.polynomial 30, [28, 73, 29, 4, 75, 0, 62], ⟨168, true, (174531/1000000)⟩⟩, ⟨.polynomial 86, [29, 49, 66, 3, 27, 37, 38], ⟨127, true, (52923/200000)⟩⟩, ⟨.polynomial 40, [15, 69, 14], ⟨347, true, (423489/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (423489/1000000)⟩, ⟨127, true, (52923/200000)⟩, ⟨168, true, (174531/1000000)⟩, ⟨468, true, (118541/1000000)⟩, ⟨379, true, (19661/100000)⟩, ⟨269, true, (236033/1000000)⟩, ⟨178, true, (16161/100000)⟩, ⟨268, true, (374/3125)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, true, (423489/1000000)⟩, ⟨127, true, (52923/200000)⟩, ⟨168, true, (174531/1000000)⟩, ⟨379, true, (19661/100000)⟩, ⟨178, true, (16161/100000)⟩, ⟨268, true, (374/3125)⟩, ⟨136, true, (3229/15625)⟩, ⟨479, true, (12513/100000)⟩, ⟨467, true, (11563/62500)⟩, ⟨346, true, (145481/1000000)⟩, ⟨17, true, (77227/500000)⟩, ⟨26, true, (165889/1000000)⟩, ⟨368, true, (66007/500000)⟩, ⟨378, false, (19603/40000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨28, false, (85096428203/151250000000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 6, 7, 9, 13, 15, 16, 35, 42, 45, 50, 59, 60, 64, 68, 70, 76] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 41, [14, 3, 7], ⟨347, false, (3167/6250)⟩⟩, ⟨.polynomial 42, [7, 13, 3], ⟨138, true, (513201/1000000)⟩⟩, ⟨.polynomial 46, [0, 15], ⟨137, true, (66837/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [19, 8, 22, 14, 13, 4, 7], ⟨167, true, (174773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [19, 21, 1, 4, 19], ⟨137, false, (180003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,7, false⟩, [4, 13, 23, 14, 0, 22], ⟨167, false, (86753/500000)⟩⟩]
def state26 : List Endpoint := [⟨167, false, (86753/500000)⟩, ⟨137, false, (180003/500000)⟩, ⟨167, true, (174773/1000000)⟩, ⟨137, true, (66837/250000)⟩, ⟨138, true, (513201/1000000)⟩, ⟨347, false, (3167/6250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  exact false_of_endpoints (index := areaIndex (1,6,7))
    (l := 2) (u := 0) (low := (174773/1000000)) (high := (86753/500000))
    hstate26 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmppp
