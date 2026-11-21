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

/-! The scalar contradiction of the CR/FS route BoundsRppmmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmmpmp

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

def facts : List SFact := [Bracket.fact (7,1,8) true, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb11
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb16 := (Bracket.fact (8,9,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (8,9,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,1,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,1,8,9⟩) ht17
      (by decide : Plucker.infer ⟨7,0,1,8,9⟩ tb17 = some (Bracket.fact (7,1,8) true))
  let tb18 := (Bracket.fact (7,1,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (709469130523/1255000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (1783643514007/2761000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨34, true, (128193024993/392187500000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,1,9) false (709469130523/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((709469130523/1255000000000))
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
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,5) true (105104220669/156875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((105104220669/156875000000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1614241919/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1614241919/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,3,4,7,8⟩
def clause : Clause := [[(-1,[349, 789]), (1,[379, 489]), (-1,[389, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (-1,[469, 237]), (1,[269, 347]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(-1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (1,[79, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 9 0 2 4 1
def clause : Clause := [[(-1,[24, 139]), (1,[124, 39]), (-1,[14, 239]), (-1,[12, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 70, 33], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [10, 49, 38], ⟨347, false, (32123/50000)⟩⟩, ⟨.polynomial 1, [11, 56, 39], ⟨379, false, (22823/50000)⟩⟩, ⟨.polynomial 2, [88, 67, 86, 70, 27], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [89, 65, 85, 71, 28], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [89, 65, 88, 66, 20], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [2, 59, 71, 61, 12], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [0, 50, 70, 62, 22], ⟨346, true, (107961/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨379, false, (22823/50000)⟩, ⟨347, false, (32123/50000)⟩, ⟨56, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [70, 49, 69, 50, 23], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 8, [83, 40, 81, 44, 10], ⟨59, true, (54677/500000)⟩⟩, ⟨.polynomial 9, [83, 43, 82, 44, 9], ⟨578, true, (105997/1000000)⟩⟩, ⟨.polynomial 10, [94, 66, 89, 7, 26], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 11, [95, 53, 83, 76, 32], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 12, [1, 54, 84, 68, 33], ⟨139, true, (98979/1000000)⟩⟩, ⟨.polynomial 13, [2, 49, 85, 65, 19], ⟨15, true, (102647/1000000)⟩⟩, ⟨.polynomial 14, [69, 40, 64, 6, 12], ⟨478, true, (59973/500000)⟩⟩]
def state1 : List Endpoint := [⟨478, true, (59973/500000)⟩, ⟨15, true, (102647/1000000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨578, true, (105997/1000000)⟩, ⟨59, true, (54677/500000)⟩, ⟨479, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [88, 44, 86, 5, 33], ⟨568, true, (14091/125000)⟩⟩, ⟨.polynomial 16, [69, 52, 3, 61, 24], ⟨149, true, (97939/1000000)⟩⟩, ⟨.polynomial 17, [70, 43, 65, 9, 20], ⟨379, true, (33347/250000)⟩⟩, ⟨.polynomial 18, [69, 80, 46, 12, 0, 82, 33], ⟨369, true, (67317/500000)⟩⟩, ⟨.polynomial 19, [100, 7, 72, 103, 95, 16, 35], ⟨39, true, (143649/1000000)⟩⟩, ⟨.polynomial 20, [84, 2, 59, 87, 82, 71, 19], ⟨269, true, (40039/250000)⟩⟩, ⟨.polynomial 21, [91, 4, 47, 100, 90, 64, 25], ⟨79, true, (52603/500000)⟩⟩, ⟨.polynomial 22, [81, 5, 48, 87, 80, 65, 26], ⟨279, true, (156461/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (156461/1000000)⟩, ⟨79, true, (52603/500000)⟩, ⟨269, true, (40039/250000)⟩, ⟨39, true, (143649/1000000)⟩, ⟨369, true, (67317/500000)⟩, ⟨379, true, (33347/250000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨568, true, (14091/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [73, 6, 49, 79, 71, 66, 27], ⟨379, true, (156461/1000000)⟩⟩, ⟨.polynomial 24, [104, 52, 15, 75, 4, 59, 32], ⟨67, true, (47329/500000)⟩⟩, ⟨.polynomial 25, [19, 53, 87, 76, 21, 66, 35], ⟨267, true, (50959/500000)⟩⟩, ⟨.polynomial 26, [82, 54, 9, 77, 13, 67, 36], ⟨167, true, (100011/1000000)⟩⟩, ⟨.polynomial 27, [108, 58, 106, 8, 16, 66, 38], ⟨69, true, (4469/40000)⟩⟩, ⟨.polynomial 28, [84, 54, 11, 78, 15, 13, 38], ⟨178, true, (125219/1000000)⟩⟩, ⟨.polynomial 29, [94, 55, 72, 87, 92, 59, 32], ⟨127, true, (10399/62500)⟩⟩, ⟨.polynomial 30, [86, 56, 73, 78, 85, 60, 33], ⟨137, true, (10399/62500)⟩⟩]
def state3 : List Endpoint := [⟨137, true, (10399/62500)⟩, ⟨127, true, (10399/62500)⟩, ⟨178, true, (125219/1000000)⟩, ⟨69, true, (4469/40000)⟩, ⟨167, true, (100011/1000000)⟩, ⟨267, true, (50959/500000)⟩, ⟨67, true, (47329/500000)⟩, ⟨379, true, (156461/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨137, true, (10399/62500)⟩, ⟨127, true, (10399/62500)⟩, ⟨178, true, (125219/1000000)⟩, ⟨69, true, (4469/40000)⟩, ⟨167, true, (100011/1000000)⟩, ⟨267, true, (50959/500000)⟩, ⟨67, true, (47329/500000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨279, true, (156461/1000000)⟩, ⟨79, true, (52603/500000)⟩, ⟨269, true, (40039/250000)⟩, ⟨39, true, (143649/1000000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨568, true, (14091/125000)⟩, ⟨478, true, (59973/500000)⟩, ⟨15, true, (102647/1000000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (105104220669/156875000000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 32, 33, 35, 36, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 66, 67, 68, 71, 72, 74, 76, 77, 78, 81, 82, 84, 85, 87, 88, 91, 93, 95, 96, 97, 102, 103, 104, 105, 108, 109, 110, 111, 114, 115, 116, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [6, 69, 47], ⟨78, true, (140329/500000)⟩⟩, ⟨.polynomial 32, [70, 4, 46], ⟨89, true, (11909/40000)⟩⟩, ⟨.polynomial 33, [68, 7, 55], ⟨247, true, (143959/500000)⟩⟩, ⟨.polynomial 34, [8, 67, 50], ⟨278, true, (143959/500000)⟩⟩, ⟨.polynomial 35, [24, 63, 57], ⟨347, true, (293961/1000000)⟩⟩, ⟨.polynomial 36, [35, 12, 24], ⟨347, false, (14219/25000)⟩⟩, ⟨.polynomial 37, [60, 20, 8], ⟨148, true, (67633/200000)⟩⟩, ⟨.polynomial 38, [60, 26, 53], ⟨469, true, (289239/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (289239/1000000)⟩, ⟨148, true, (67633/200000)⟩, ⟨347, false, (14219/25000)⟩, ⟨347, true, (293961/1000000)⟩, ⟨278, true, (143959/500000)⟩, ⟨247, true, (143959/500000)⟩, ⟨89, true, (11909/40000)⟩, ⟨78, true, (140329/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [29], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 40, [71], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [53, 76, 84, 87, 52, 50], ⟨56, false, (594303/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [51, 68, 83, 84, 54, 47], ⟨247, false, (118289/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [50, 64, 81, 86, 92, 33, 80], ⟨236, true, (5927/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [2, 62, 19, 85, 84, 26], ⟨578, true, (126241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [51, 0, 13, 86, 51], ⟨78, false, (328627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [52, 1, 14, 87, 56, 44], ⟨378, false, (483851/1000000)⟩⟩]
def state5 : List Endpoint := [⟨378, false, (483851/1000000)⟩, ⟨78, false, (328627/500000)⟩, ⟨578, true, (126241/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨247, false, (118289/200000)⟩, ⟨56, false, (594303/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (21567/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 63, 85, 22, 87, 2], ⟨568, true, (58031/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [52, 71, 18, 14, 40, 47, 33], ⟨379, false, (424649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [53, 72, 19, 15, 83, 30], ⟨479, true, (6613/62500)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [7, 72, 24, 85, 87, 80, 77], ⟨368, true, (122247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [54, 12, 30, 86, 41, 80], ⟨346, true, (109221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [55, 13, 31, 87, 54, 11, 71], ⟨156, false, (321477/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 3, 30, 19, 100, 97, 92], ⟨17, true, (63101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 77, 23, 18, 103, 102, 101], ⟨27, true, (32077/250000)⟩⟩]
def state6 : List Endpoint := [⟨27, true, (32077/250000)⟩, ⟨17, true, (63101/500000)⟩, ⟨156, false, (321477/500000)⟩, ⟨346, true, (109221/1000000)⟩, ⟨368, true, (122247/1000000)⟩, ⟨479, true, (6613/62500)⟩, ⟨379, false, (424649/1000000)⟩, ⟨568, true, (58031/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [55, 78, 24, 19, 84, 36], ⟨479, true, (106483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [19, 78, 84, 4, 105, 104, 1], ⟨26, true, (130193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [20, 79, 85, 5, 44, 101, 3], ⟨16, true, (13907/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [21, 80, 86, 6, 18, 94, 28], ⟨126, true, (53731/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [22, 81, 87, 7, 51, 93, 36], ⟨269, true, (211883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 82, 88, 8, 91, 29], ⟨136, true, (145429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [24, 83, 89, 9, 90, 37], ⟨369, true, (35881/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [61, 23, 0, 10, 62, 43], ⟨146, false, (596183/1000000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (596183/1000000)⟩, ⟨369, true, (35881/250000)⟩, ⟨136, true, (145429/1000000)⟩, ⟨269, true, (211883/1000000)⟩, ⟨126, true, (53731/250000)⟩, ⟨16, true, (13907/100000)⟩, ⟨26, true, (130193/1000000)⟩, ⟨479, true, (106483/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [62, 24, 1, 11, 62], ⟨469, false, (115143/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [17, 80, 13, 92, 44, 42, 31], ⟨69, true, (74799/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 38, 87, 88, 89, 84, 82], ⟨579, true, (61007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 81, 10, 88, 110, 8, 105], ⟨17, true, (131567/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [3, 82, 11, 89, 103, 8, 53], ⟨127, true, (10769/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 83, 12, 90, 99, 7, 53], ⟨137, true, (25461/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [16, 42, 87, 89, 94, 31, 90], ⟨478, true, (128461/1000000)⟩⟩, ⟨.polynomial 41, [13, 113, 105], ⟨24, true, (316193/1000000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (316193/1000000)⟩, ⟨478, true, (128461/1000000)⟩, ⟨137, true, (25461/125000)⟩, ⟨127, true, (10769/50000)⟩, ⟨17, true, (131567/1000000)⟩, ⟨579, true, (61007/500000)⟩, ⟨69, true, (74799/500000)⟩, ⟨469, false, (115143/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨24, true, (316193/1000000)⟩, ⟨478, true, (128461/1000000)⟩, ⟨137, true, (25461/125000)⟩, ⟨127, true, (10769/50000)⟩, ⟨17, true, (131567/1000000)⟩, ⟨579, true, (61007/500000)⟩, ⟨69, true, (74799/500000)⟩, ⟨369, true, (35881/250000)⟩, ⟨269, true, (211883/1000000)⟩, ⟨26, true, (130193/1000000)⟩, ⟨479, true, (106483/1000000)⟩, ⟨346, true, (109221/1000000)⟩, ⟨368, true, (122247/1000000)⟩, ⟨379, false, (424649/1000000)⟩, ⟨568, true, (58031/500000)⟩, ⟨78, false, (328627/500000)⟩, ⟨578, true, (126241/1000000)⟩, ⟨236, true, (5927/62500)⟩, ⟨56, false, (594303/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨278, true, (143959/500000)⟩, ⟨78, true, (140329/500000)⟩, ⟨167, true, (100011/1000000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨15, true, (102647/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (21567/200000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨158, false, (1303301971/1575025000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 11, 14, 15, 19, 20, 22, 23, 25, 26, 27, 29, 30, 36, 39, 44, 47, 52, 55, 57, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [71, 4, 55], ⟨14, true, (317567/1000000)⟩⟩, ⟨.polynomial 43, [68, 7, 49], ⟨89, true, (167799/500000)⟩⟩, ⟨.polynomial 44, [41, 5, 57], ⟨247, false, (113623/200000)⟩⟩, ⟨.polynomial 45, [65, 11, 51], ⟨289, true, (397883/1000000)⟩⟩, ⟨.polynomial 46, [15, 61, 58], ⟨347, true, (295221/1000000)⟩⟩, ⟨.polynomial 47, [62, 17, 55], ⟨378, true, (308247/1000000)⟩⟩, ⟨.polynomial 48, [18, 13, 54], ⟨389, true, (358771/1000000)⟩⟩, ⟨.polynomial 49, [61, 17, 56], ⟨469, true, (292483/1000000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (292483/1000000)⟩, ⟨389, true, (358771/1000000)⟩, ⟨378, true, (308247/1000000)⟩, ⟨347, true, (295221/1000000)⟩, ⟨289, true, (397883/1000000)⟩, ⟨247, false, (113623/200000)⟩, ⟨89, true, (167799/500000)⟩, ⟨14, true, (317567/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [9, 18, 55], ⟨489, true, (40993/125000)⟩⟩, ⟨.polynomial 51, [60, 14, 58], ⟨569, true, (154007/500000)⟩⟩, ⟨.polynomial 52, [26, 15, 57], ⟨589, true, (68251/200000)⟩⟩, ⟨.polynomial 2, [86, 76, 85, 38, 57], ⟨123, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [87, 75, 40, 39, 58], ⟨239, true, (109673/1000000)⟩⟩, ⟨.polynomial 4, [13, 39, 87, 76, 52], ⟨29, true, (108701/1000000)⟩⟩, ⟨.polynomial 53, [80, 72, 1, 73, 46], ⟨234, true, (108321/1000000)⟩⟩, ⟨.polynomial 54, [0, 7, 79, 73, 53], ⟨346, true, (54891/500000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (54891/500000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨29, true, (108701/1000000)⟩, ⟨239, true, (109673/1000000)⟩, ⟨123, true, (108073/1000000)⟩, ⟨589, true, (68251/200000)⟩, ⟨569, true, (154007/500000)⟩, ⟨489, true, (40993/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [11, 40, 74, 71, 52], ⟨479, true, (1666/15625)⟩⟩, ⟨.polynomial 8, [42, 6, 86, 69, 47], ⟨59, true, (12033/100000)⟩⟩, ⟨.polynomial 9, [88, 32, 87, 69, 36], ⟨578, true, (126763/1000000)⟩⟩, ⟨.polynomial 10, [93, 79, 18, 7, 58], ⟨13, true, (112793/1000000)⟩⟩, ⟨.polynomial 11, [94, 44, 88, 85, 62], ⟨129, true, (9781/100000)⟩⟩, ⟨.polynomial 12, [1, 45, 89, 81, 63], ⟨139, true, (20077/200000)⟩⟩, ⟨.polynomial 14, [17, 69, 16, 5, 35], ⟨478, true, (142051/1000000)⟩⟩, ⟨.polynomial 15, [92, 73, 90, 4, 38], ⟨568, true, (14517/125000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (14517/125000)⟩, ⟨478, true, (142051/1000000)⟩, ⟨139, true, (20077/200000)⟩, ⟨129, true, (9781/100000)⟩, ⟨13, true, (112793/1000000)⟩, ⟨578, true, (126763/1000000)⟩, ⟨59, true, (12033/100000)⟩, ⟨479, true, (1666/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [82, 76, 2, 80, 57], ⟨149, true, (1533/15625)⟩⟩, ⟨.polynomial 56, [47, 10, 82, 90, 27, 89, 22], ⟨136, true, (166019/1000000)⟩⟩, ⟨.polynomial 18, [83, 89, 75, 11, 49, 90, 23], ⟨369, true, (156951/1000000)⟩⟩, ⟨.polynomial 57, [86, 35, 18, 44, 20, 91, 62], ⟨268, true, (50799/500000)⟩⟩, ⟨.polynomial 58, [28, 6, 27, 15, 102, 86, 67], ⟨39, true, (74793/500000)⟩⟩, ⟨.polynomial 21, [50, 4, 76, 28, 27, 84, 60], ⟨79, true, (117239/1000000)⟩⟩, ⟨.polynomial 22, [50, 5, 77, 95, 26, 85, 61], ⟨279, true, (172371/1000000)⟩⟩, ⟨.polynomial 23, [25, 6, 78, 91, 24, 86, 62], ⟨379, true, (170189/1000000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (170189/1000000)⟩, ⟨279, true, (172371/1000000)⟩, ⟨79, true, (117239/1000000)⟩, ⟨39, true, (74793/500000)⟩, ⟨268, true, (50799/500000)⟩, ⟨369, true, (156951/1000000)⟩, ⟨136, true, (166019/1000000)⟩, ⟨149, true, (1533/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [105, 81, 14, 89, 3, 83, 65], ⟨67, true, (96747/1000000)⟩⟩, ⟨.polynomial 25, [18, 82, 96, 90, 20, 87, 68], ⟨267, true, (102377/1000000)⟩⟩, ⟨.polynomial 26, [94, 83, 9, 91, 12, 88, 69], ⟨167, true, (25047/250000)⟩⟩, ⟨.polynomial 59, [19, 82, 92, 26, 30, 83, 67], ⟨467, true, (24697/250000)⟩⟩, ⟨.polynomial 31, [3, 103, 86], ⟨78, true, (282747/1000000)⟩⟩, ⟨.polynomial 33, [101, 3, 1], ⟨247, true, (58833/200000)⟩⟩, ⟨.polynomial 34, [4, 10, 88], ⟨278, true, (11879/40000)⟩⟩, ⟨.polynomial 35, [23, 96, 3], ⟨347, true, (30157/100000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (30157/100000)⟩, ⟨278, true, (11879/40000)⟩, ⟨247, true, (58833/200000)⟩, ⟨78, true, (282747/1000000)⟩, ⟨467, true, (24697/250000)⟩, ⟨167, true, (25047/250000)⟩, ⟨267, true, (102377/1000000)⟩, ⟨67, true, (96747/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨347, true, (30157/100000)⟩, ⟨278, true, (11879/40000)⟩, ⟨247, true, (58833/200000)⟩, ⟨78, true, (282747/1000000)⟩, ⟨467, true, (24697/250000)⟩, ⟨167, true, (25047/250000)⟩, ⟨267, true, (102377/1000000)⟩, ⟨67, true, (96747/1000000)⟩, ⟨379, true, (170189/1000000)⟩, ⟨279, true, (172371/1000000)⟩, ⟨79, true, (117239/1000000)⟩, ⟨39, true, (74793/500000)⟩, ⟨268, true, (50799/500000)⟩, ⟨369, true, (156951/1000000)⟩, ⟨136, true, (166019/1000000)⟩, ⟨149, true, (1533/15625)⟩, ⟨568, true, (14517/125000)⟩, ⟨478, true, (142051/1000000)⟩, ⟨139, true, (20077/200000)⟩, ⟨129, true, (9781/100000)⟩, ⟨13, true, (112793/1000000)⟩, ⟨479, true, (1666/15625)⟩, ⟨234, true, (108321/1000000)⟩, ⟨29, true, (108701/1000000)⟩, ⟨239, true, (109673/1000000)⟩, ⟨569, true, (154007/500000)⟩, ⟨378, true, (308247/1000000)⟩, ⟨247, false, (113623/200000)⟩, ⟨89, true, (167799/500000)⟩, ⟨14, true, (317567/1000000)⟩, ⟨24, true, (316193/1000000)⟩, ⟨137, true, (25461/125000)⟩, ⟨127, true, (10769/50000)⟩, ⟨579, true, (61007/500000)⟩, ⟨269, true, (211883/1000000)⟩, ⟨26, true, (130193/1000000)⟩, ⟨56, false, (594303/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 30, 34, 37, 38, 39, 40, 42, 43, 45, 48, 49, 58, 59, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [43, 8, 21], ⟨347, false, (551647/1000000)⟩⟩, ⟨.polynomial 60, [42, 9, 34], ⟨357, false, (230393/500000)⟩⟩, ⟨.polynomial 38, [6, 23, 59], ⟨469, true, (74603/250000)⟩⟩, ⟨.polynomial 61, [28, 39], ⟨59, true, (5163/40000)⟩⟩, ⟨.polynomial 62, [30, 2], ⟨358, true, (42351/250000)⟩⟩, ⟨.polynomial 39, [27], ⟨123, true, (108321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [60, 76, 84, 41, 59, 57], ⟨56, false, (74153/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [56, 68, 80, 85, 88, 29, 79], ⟨236, true, (23723/250000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (23723/250000)⟩, ⟨56, false, (74153/125000)⟩, ⟨123, true, (108321/1000000)⟩, ⟨358, true, (42351/250000)⟩, ⟨59, true, (5163/40000)⟩, ⟨469, true, (74603/250000)⟩, ⟨357, false, (230393/500000)⟩, ⟨347, false, (551647/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [1, 67, 15, 84, 83, 24], ⟨578, true, (25401/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [57, 0, 12, 85, 57], ⟨78, false, (65649/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [58, 1, 13, 86, 62, 52], ⟨378, false, (7557/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 69, 84, 18, 86, 2], ⟨568, true, (23261/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [59, 74, 44, 14, 36, 55, 30], ⟨379, false, (83437/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [40, 17, 19, 83, 85, 79, 39], ⟨368, true, (25647/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [60, 11, 48, 84, 36, 79], ⟨346, true, (22103/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [61, 12, 49, 85, 62, 30], ⟨146, false, (561201/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (561201/1000000)⟩, ⟨346, true, (22103/200000)⟩, ⟨368, true, (25647/200000)⟩, ⟨379, false, (83437/200000)⟩, ⟨568, true, (23261/200000)⟩, ⟨378, false, (7557/15625)⟩, ⟨78, false, (65649/100000)⟩, ⟨578, true, (25401/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [60, 78, 47, 16, 97, 46, 96], ⟨27, true, (144867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [61, 79, 48, 17, 82, 32], ⟨479, true, (107393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [17, 22, 82, 3, 99, 48, 1], ⟨26, true, (70509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 23, 83, 4, 13, 90, 51], ⟨126, true, (114253/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [19, 24, 84, 5, 44, 89, 29], ⟨269, true, (220743/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [64, 18, 34, 6, 64], ⟨469, false, (280497/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 4, 30, 22, 42, 51, 96], ⟨17, true, (70849/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [12, 81, 9, 87, 102, 99, 98], ⟨56, true, (57881/200000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (57881/200000)⟩, ⟨17, true, (70849/500000)⟩, ⟨469, false, (280497/500000)⟩, ⟨269, true, (220743/1000000)⟩, ⟨126, true, (114253/500000)⟩, ⟨26, true, (70509/500000)⟩, ⟨479, true, (107393/1000000)⟩, ⟨27, true, (144867/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [13, 82, 10, 88, 35, 34, 52], ⟨69, true, (82723/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 30, 29, 87, 88, 85, 50], ⟨579, true, (128631/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [4, 83, 8, 30, 97, 6, 45], ⟨127, true, (6927/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [5, 84, 9, 31, 94, 41, 45], ⟨137, true, (211357/1000000)⟩⟩, ⟨.polynomial 41, [9, 106, 98], ⟨24, true, (163509/500000)⟩⟩, ⟨.polynomial 42, [106, 6, 91], ⟨14, true, (163849/500000)⟩⟩, ⟨.polynomial 43, [103, 5, 86], ⟨89, true, (175723/500000)⟩⟩, ⟨.polynomial 44, [78, 4, 93], ⟨247, false, (561831/1000000)⟩⟩]
def state17 : List Endpoint := [⟨247, false, (561831/1000000)⟩, ⟨89, true, (175723/500000)⟩, ⟨14, true, (163849/500000)⟩, ⟨24, true, (163509/500000)⟩, ⟨137, true, (211357/1000000)⟩, ⟨127, true, (6927/31250)⟩, ⟨579, true, (128631/1000000)⟩, ⟨69, true, (82723/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, false, (561831/1000000)⟩, ⟨89, true, (175723/500000)⟩, ⟨14, true, (163849/500000)⟩, ⟨24, true, (163509/500000)⟩, ⟨137, true, (211357/1000000)⟩, ⟨127, true, (6927/31250)⟩, ⟨579, true, (128631/1000000)⟩, ⟨56, true, (57881/200000)⟩, ⟨269, true, (220743/1000000)⟩, ⟨26, true, (70509/500000)⟩, ⟨479, true, (107393/1000000)⟩, ⟨346, true, (22103/200000)⟩, ⟨368, true, (25647/200000)⟩, ⟨379, false, (83437/200000)⟩, ⟨568, true, (23261/200000)⟩, ⟨78, false, (65649/100000)⟩, ⟨236, true, (23723/250000)⟩, ⟨56, false, (74153/125000)⟩, ⟨123, true, (108321/1000000)⟩, ⟨358, true, (42351/250000)⟩, ⟨59, true, (5163/40000)⟩, ⟨278, true, (11879/40000)⟩, ⟨78, true, (282747/1000000)⟩, ⟨467, true, (24697/250000)⟩, ⟨167, true, (25047/250000)⟩, ⟨379, true, (170189/1000000)⟩, ⟨268, true, (50799/500000)⟩, ⟨369, true, (156951/1000000)⟩, ⟨149, true, (1533/15625)⟩, ⟨478, true, (142051/1000000)⟩, ⟨129, true, (9781/100000)⟩, ⟨234, true, (108321/1000000)⟩, ⟨29, true, (108701/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 11, 13, 14, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 33, 35, 36, 37, 40, 44, 45, 47, 49, 51, 54, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [26, 8, 51], ⟨289, true, (415341/1000000)⟩⟩, ⟨.polynomial 46, [12, 59, 24], ⟨347, true, (302303/1000000)⟩⟩, ⟨.polynomial 47, [60, 14, 55], ⟨378, true, (62847/200000)⟩⟩, ⟨.polynomial 48, [15, 30, 54], ⟨389, true, (189093/500000)⟩⟩, ⟨.polynomial 49, [27, 14, 56], ⟨469, true, (299181/1000000)⟩⟩, ⟨.polynomial 50, [34, 15, 55], ⟨489, true, (85611/250000)⟩⟩, ⟨.polynomial 51, [60, 12, 58], ⟨569, true, (314631/1000000)⟩⟩, ⟨.polynomial 3, [82, 70, 39, 38, 56], ⟨239, true, (110603/1000000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (110603/1000000)⟩, ⟨569, true, (314631/1000000)⟩, ⟨489, true, (85611/250000)⟩, ⟨469, true, (299181/1000000)⟩, ⟨389, true, (189093/500000)⟩, ⟨378, true, (62847/200000)⟩, ⟨347, true, (302303/1000000)⟩, ⟨289, true, (415341/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [11, 38, 82, 71, 51], ⟨29, true, (110129/1000000)⟩⟩, ⟨.polynomial 63, [84, 28, 82, 75, 56], ⟨235, true, (111053/1000000)⟩⟩, ⟨.polynomial 53, [76, 69, 2, 70, 46], ⟨234, true, (54223/500000)⟩⟩, ⟨.polynomial 54, [0, 6, 75, 70, 53], ⟨346, true, (110653/1000000)⟩⟩, ⟨.polynomial 55, [10, 40, 71, 68, 52], ⟨479, true, (4299/40000)⟩⟩, ⟨.polynomial 9, [83, 27, 82, 67, 30], ⟨578, true, (127031/1000000)⟩⟩, ⟨.polynomial 10, [88, 75, 16, 32, 57], ⟨13, true, (57067/500000)⟩⟩, ⟨.polynomial 11, [89, 43, 83, 80, 60], ⟨129, true, (12229/125000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (12229/125000)⟩, ⟨13, true, (57067/500000)⟩, ⟨578, true, (127031/1000000)⟩, ⟨479, true, (4299/40000)⟩, ⟨346, true, (110653/1000000)⟩, ⟨234, true, (54223/500000)⟩, ⟨235, true, (111053/1000000)⟩, ⟨29, true, (110129/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 12, [1, 44, 84, 77, 61], ⟨139, true, (20117/200000)⟩⟩, ⟨.polynomial 14, [15, 67, 14, 4, 30], ⟨478, true, (148343/1000000)⟩⟩, ⟨.polynomial 15, [87, 71, 85, 4, 33], ⟨568, true, (116309/1000000)⟩⟩, ⟨.polynomial 16, [78, 74, 2, 76, 56], ⟨149, true, (98137/1000000)⟩⟩, ⟨.polynomial 56, [44, 9, 78, 85, 24, 84, 20], ⟨136, true, (84601/500000)⟩⟩, ⟨.polynomial 18, [79, 84, 73, 10, 46, 85, 21], ⟨369, true, (161/1000)⟩⟩, ⟨.polynomial 57, [82, 30, 16, 38, 18, 86, 61], ⟨268, true, (106457/1000000)⟩⟩, ⟨.polynomial 58, [26, 6, 25, 15, 97, 82, 66], ⟨39, true, (38129/250000)⟩⟩]
def state20 : List Endpoint := [⟨39, true, (38129/250000)⟩, ⟨268, true, (106457/1000000)⟩, ⟨369, true, (161/1000)⟩, ⟨136, true, (84601/500000)⟩, ⟨149, true, (98137/1000000)⟩, ⟨568, true, (116309/1000000)⟩, ⟨478, true, (148343/1000000)⟩, ⟨139, true, (20117/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [46, 4, 74, 26, 25, 80, 59], ⟨79, true, (12073/100000)⟩⟩, ⟨.polynomial 22, [46, 5, 75, 90, 24, 81, 60], ⟨279, true, (175717/1000000)⟩⟩, ⟨.polynomial 23, [23, 6, 76, 87, 22, 82, 61], ⟨379, true, (173377/1000000)⟩⟩, ⟨.polynomial 24, [100, 79, 47, 85, 3, 81, 64], ⟨67, true, (98189/1000000)⟩⟩, ⟨.polynomial 25, [17, 80, 91, 86, 20, 51, 67], ⟨267, true, (25817/250000)⟩⟩, ⟨.polynomial 26, [90, 81, 9, 87, 12, 52, 68], ⟨167, true, (25229/250000)⟩⟩, ⟨.polynomial 59, [18, 80, 88, 24, 28, 81, 66], ⟨467, true, (50907/500000)⟩⟩, ⟨.polynomial 31, [3, 98, 84], ⟨78, true, (284189/1000000)⟩⟩]
def state21 : List Endpoint := [⟨78, true, (284189/1000000)⟩, ⟨467, true, (50907/500000)⟩, ⟨167, true, (25229/250000)⟩, ⟨267, true, (25817/250000)⟩, ⟨67, true, (98189/1000000)⟩, ⟨379, true, (173377/1000000)⟩, ⟨279, true, (175717/1000000)⟩, ⟨79, true, (12073/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 33, [96, 3, 1], ⟨247, true, (149041/500000)⟩⟩, ⟨.polynomial 34, [4, 10, 86], ⟨278, true, (12109/40000)⟩⟩, ⟨.polynomial 35, [22, 92, 3], ⟨347, true, (305467/1000000)⟩⟩, ⟨.polynomial 36, [74, 8, 22], ⟨347, false, (68451/125000)⟩⟩, ⟨.polynomial 60, [73, 9, 42], ⟨357, false, (450981/1000000)⟩⟩, ⟨.polynomial 38, [6, 24, 89], ⟨469, true, (302289/1000000)⟩⟩, ⟨.polynomial 61, [31, 55], ⟨59, true, (6609/50000)⟩⟩, ⟨.polynomial 62, [36, 2], ⟨358, true, (175707/1000000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (175707/1000000)⟩, ⟨59, true, (6609/50000)⟩, ⟨469, true, (302289/1000000)⟩, ⟨357, false, (450981/1000000)⟩, ⟨347, false, (68451/125000)⟩, ⟨347, true, (305467/1000000)⟩, ⟨278, true, (12109/40000)⟩, ⟨247, true, (149041/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨358, true, (175707/1000000)⟩, ⟨59, true, (6609/50000)⟩, ⟨469, true, (302289/1000000)⟩, ⟨347, false, (68451/125000)⟩, ⟨347, true, (305467/1000000)⟩, ⟨278, true, (12109/40000)⟩, ⟨247, true, (149041/500000)⟩, ⟨78, true, (284189/1000000)⟩, ⟨467, true, (50907/500000)⟩, ⟨167, true, (25229/250000)⟩, ⟨267, true, (25817/250000)⟩, ⟨67, true, (98189/1000000)⟩, ⟨379, true, (173377/1000000)⟩, ⟨279, true, (175717/1000000)⟩, ⟨79, true, (12073/100000)⟩, ⟨39, true, (38129/250000)⟩, ⟨268, true, (106457/1000000)⟩, ⟨369, true, (161/1000)⟩, ⟨136, true, (84601/500000)⟩, ⟨149, true, (98137/1000000)⟩, ⟨568, true, (116309/1000000)⟩, ⟨478, true, (148343/1000000)⟩, ⟨139, true, (20117/200000)⟩, ⟨129, true, (12229/125000)⟩, ⟨13, true, (57067/500000)⟩, ⟨234, true, (54223/500000)⟩, ⟨235, true, (111053/1000000)⟩, ⟨29, true, (110129/1000000)⟩, ⟨239, true, (110603/1000000)⟩, ⟨569, true, (314631/1000000)⟩, ⟨378, true, (62847/200000)⟩, ⟨247, false, (561831/1000000)⟩, ⟨89, true, (175723/500000)⟩, ⟨14, true, (163849/500000)⟩, ⟨24, true, (163509/500000)⟩, ⟨137, true, (211357/1000000)⟩, ⟨127, true, (6927/31250)⟩, ⟨56, true, (57881/200000)⟩, ⟨269, true, (220743/1000000)⟩, ⟨26, true, (70509/500000)⟩, ⟨145, false, (153/500)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 37, 40, 41, 42, 43, 44, 45, 47, 48, 49, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [25], ⟨123, true, (54223/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [57, 72, 80, 40, 56, 54], ⟨56, false, (59291/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [0, 63, 13, 79, 78, 22], ⟨578, true, (127099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 23, 77, 40, 85, 29, 76], ⟨236, true, (18983/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [55, 1, 11, 81, 55], ⟨78, false, (164099/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [56, 2, 12, 82, 59, 50], ⟨378, false, (483507/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 66, 80, 17, 82, 3], ⟨568, true, (23267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [57, 70, 43, 13, 35, 53, 29], ⟨379, false, (103217/250000)⟩⟩]
def state23 : List Endpoint := [⟨379, false, (103217/250000)⟩, ⟨568, true, (23267/200000)⟩, ⟨378, false, (483507/1000000)⟩, ⟨78, false, (164099/250000)⟩, ⟨236, true, (18983/200000)⟩, ⟨578, true, (127099/1000000)⟩, ⟨56, false, (59291/100000)⟩, ⟨123, true, (54223/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 16, 18, 79, 81, 75, 38], ⟨368, true, (129621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [58, 11, 47, 80, 34, 75], ⟨346, true, (111037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 12, 48, 81, 60, 29], ⟨146, false, (552339/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 74, 46, 15, 93, 45, 92], ⟨27, true, (14943/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [59, 75, 47, 16, 78, 31], ⟨479, true, (53919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 21, 78, 3, 95, 47, 1], ⟨26, true, (28837/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [17, 22, 79, 4, 42, 84, 27], ⟨269, true, (55721/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [61, 17, 32, 5, 61], ⟨469, false, (556423/1000000)⟩⟩]
def state24 : List Endpoint := [⟨469, false, (556423/1000000)⟩, ⟨269, true, (55721/250000)⟩, ⟨26, true, (28837/200000)⟩, ⟨479, true, (53919/500000)⟩, ⟨27, true, (14943/100000)⟩, ⟨146, false, (552339/1000000)⟩, ⟨346, true, (111037/1000000)⟩, ⟨368, true, (129621/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [62, 3, 28, 20, 40, 49, 91], ⟨17, true, (144867/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 4, 29, 21, 16, 89, 40], ⟨127, true, (223977/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [12, 78, 9, 83, 98, 95, 94], ⟨56, true, (289463/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [13, 79, 10, 84, 34, 33, 51], ⟨69, true, (8561/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 29, 28, 83, 84, 82, 49], ⟨579, true, (130317/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 80, 8, 29, 55, 7, 48], ⟨27, true, (152979/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 81, 9, 30, 90, 40, 44], ⟨137, true, (106533/500000)⟩⟩, ⟨.polynomial 41, [9, 102, 94], ⟨24, true, (66037/200000)⟩⟩]
def state25 : List Endpoint := [⟨24, true, (66037/200000)⟩, ⟨137, true, (106533/500000)⟩, ⟨27, true, (152979/1000000)⟩, ⟨579, true, (130317/1000000)⟩, ⟨69, true, (8561/50000)⟩, ⟨56, true, (289463/1000000)⟩, ⟨127, true, (223977/1000000)⟩, ⟨17, true, (144867/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 42, [102, 7, 87], ⟨14, true, (330867/1000000)⟩⟩, ⟨.polynomial 43, [99, 5, 83], ⟨89, true, (17861/50000)⟩⟩, ⟨.polynomial 44, [76, 8, 89], ⟨247, false, (279759/500000)⟩⟩, ⟨.polynomial 45, [43, 12, 85], ⟨289, true, (422341/1000000)⟩⟩, ⟨.polynomial 46, [18, 93, 36], ⟨347, true, (305851/1000000)⟩⟩, ⟨.polynomial 47, [94, 20, 89], ⟨378, true, (315621/1000000)⟩⟩, ⟨.polynomial 48, [21, 47, 88], ⟨389, true, (383621/1000000)⟩⟩, ⟨.polynomial 49, [39, 18, 90], ⟨469, true, (75663/250000)⟩⟩]
def state26 : List Endpoint := [⟨469, true, (75663/250000)⟩, ⟨389, true, (383621/1000000)⟩, ⟨378, true, (315621/1000000)⟩, ⟨347, true, (305851/1000000)⟩, ⟨289, true, (422341/1000000)⟩, ⟨247, false, (279759/500000)⟩, ⟨89, true, (17861/50000)⟩, ⟨14, true, (330867/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨469, true, (75663/250000)⟩, ⟨389, true, (383621/1000000)⟩, ⟨378, true, (315621/1000000)⟩, ⟨347, true, (305851/1000000)⟩, ⟨289, true, (422341/1000000)⟩, ⟨247, false, (279759/500000)⟩, ⟨89, true, (17861/50000)⟩, ⟨14, true, (330867/1000000)⟩, ⟨24, true, (66037/200000)⟩, ⟨137, true, (106533/500000)⟩, ⟨27, true, (152979/1000000)⟩, ⟨579, true, (130317/1000000)⟩, ⟨56, true, (289463/1000000)⟩, ⟨127, true, (223977/1000000)⟩, ⟨269, true, (55721/250000)⟩, ⟨26, true, (28837/200000)⟩, ⟨479, true, (53919/500000)⟩, ⟨379, false, (103217/250000)⟩, ⟨568, true, (23267/200000)⟩, ⟨78, false, (164099/250000)⟩, ⟨236, true, (18983/200000)⟩, ⟨56, false, (59291/100000)⟩, ⟨123, true, (54223/500000)⟩, ⟨358, true, (175707/1000000)⟩, ⟨59, true, (6609/50000)⟩, ⟨278, true, (12109/40000)⟩, ⟨78, true, (284189/1000000)⟩, ⟨467, true, (50907/500000)⟩, ⟨167, true, (25229/250000)⟩, ⟨379, true, (173377/1000000)⟩, ⟨149, true, (98137/1000000)⟩, ⟨478, true, (148343/1000000)⟩, ⟨129, true, (12229/125000)⟩, ⟨234, true, (54223/500000)⟩, ⟨29, true, (110129/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 24, 25, 27, 28, 30, 31, 32, 33, 37, 39, 40, 41, 44, 51, 53, 55, 57, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [31, 16, 52], ⟨489, true, (349181/1000000)⟩⟩, ⟨.polynomial 51, [57, 12, 55], ⟨569, true, (316317/1000000)⟩⟩, ⟨.polynomial 3, [79, 67, 36, 35, 53], ⟨239, true, (110847/1000000)⟩⟩, ⟨.polynomial 4, [11, 35, 79, 68, 48], ⟨29, true, (11049/100000)⟩⟩, ⟨.polynomial 63, [81, 27, 79, 72, 53], ⟨235, true, (112079/1000000)⟩⟩, ⟨.polynomial 53, [73, 66, 2, 67, 43], ⟨234, true, (108479/1000000)⟩⟩, ⟨.polynomial 54, [0, 6, 72, 67, 50], ⟨346, true, (55547/500000)⟩⟩, ⟨.polynomial 55, [10, 37, 68, 65, 49], ⟨479, true, (107881/1000000)⟩⟩]
def state27 : List Endpoint := [⟨479, true, (107881/1000000)⟩, ⟨346, true, (55547/500000)⟩, ⟨234, true, (108479/1000000)⟩, ⟨235, true, (112079/1000000)⟩, ⟨29, true, (11049/100000)⟩, ⟨239, true, (110847/1000000)⟩, ⟨569, true, (316317/1000000)⟩, ⟨489, true, (349181/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [80, 26, 79, 64, 29], ⟨578, true, (127103/1000000)⟩⟩, ⟨.polynomial 10, [85, 72, 16, 31, 54], ⟨13, true, (114573/1000000)⟩⟩, ⟨.polynomial 11, [86, 40, 80, 77, 57], ⟨129, true, (19567/200000)⟩⟩, ⟨.polynomial 12, [1, 41, 81, 74, 58], ⟨139, true, (50323/500000)⟩⟩, ⟨.polynomial 14, [15, 64, 14, 4, 29], ⟨478, true, (37841/250000)⟩⟩, ⟨.polynomial 15, [84, 68, 82, 4, 32], ⟨568, true, (7271/62500)⟩⟩, ⟨.polynomial 16, [75, 71, 2, 73, 53], ⟨149, true, (19629/200000)⟩⟩, ⟨.polynomial 56, [43, 9, 75, 82, 24, 81, 20], ⟨136, true, (170333/1000000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (170333/1000000)⟩, ⟨149, true, (19629/200000)⟩, ⟨568, true, (7271/62500)⟩, ⟨478, true, (37841/250000)⟩, ⟨139, true, (50323/500000)⟩, ⟨129, true, (19567/200000)⟩, ⟨13, true, (114573/1000000)⟩, ⟨578, true, (127103/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 18, [76, 81, 70, 10, 45, 82, 21], ⟨369, true, (162201/1000000)⟩⟩, ⟨.polynomial 57, [79, 31, 16, 37, 18, 83, 58], ⟨268, true, (108089/1000000)⟩⟩, ⟨.polynomial 58, [26, 6, 25, 15, 94, 79, 63], ⟨39, true, (76697/500000)⟩⟩, ⟨.polynomial 21, [45, 4, 71, 26, 25, 77, 56], ⟨79, true, (4881/40000)⟩⟩, ⟨.polynomial 22, [45, 5, 72, 87, 24, 78, 57], ⟨279, true, (88667/500000)⟩⟩, ⟨.polynomial 23, [23, 6, 73, 84, 22, 79, 58], ⟨379, true, (174233/1000000)⟩⟩, ⟨.polynomial 24, [97, 76, 46, 82, 3, 78, 61], ⟨67, true, (98681/1000000)⟩⟩, ⟨.polynomial 25, [17, 77, 88, 83, 20, 50, 64], ⟨267, true, (51853/500000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (51853/500000)⟩, ⟨67, true, (98681/1000000)⟩, ⟨379, true, (174233/1000000)⟩, ⟨279, true, (88667/500000)⟩, ⟨79, true, (4881/40000)⟩, ⟨39, true, (76697/500000)⟩, ⟨268, true, (108089/1000000)⟩, ⟨369, true, (162201/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 26, [87, 78, 9, 84, 12, 51, 65], ⟨167, true, (25323/250000)⟩⟩, ⟨.polynomial 59, [18, 77, 85, 24, 28, 78, 63], ⟨467, true, (5163/50000)⟩⟩, ⟨.polynomial 31, [3, 95, 81], ⟨78, true, (284681/1000000)⟩⟩, ⟨.polynomial 33, [93, 3, 1], ⟨247, true, (149983/500000)⟩⟩, ⟨.polynomial 34, [4, 10, 83], ⟨278, true, (60959/200000)⟩⟩, ⟨.polynomial 35, [22, 89, 3], ⟨347, true, (153677/500000)⟩⟩, ⟨.polynomial 36, [71, 8, 22], ⟨347, false, (273173/500000)⟩⟩, ⟨.polynomial 60, [70, 9, 42], ⟨357, false, (448439/1000000)⟩⟩]
def state30 : List Endpoint := [⟨357, false, (448439/1000000)⟩, ⟨347, false, (273173/500000)⟩, ⟨347, true, (153677/500000)⟩, ⟨278, true, (60959/200000)⟩, ⟨247, true, (149983/500000)⟩, ⟨78, true, (284681/1000000)⟩, ⟨467, true, (5163/50000)⟩, ⟨167, true, (25323/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [6, 24, 86], ⟨469, true, (304141/1000000)⟩⟩, ⟨.polynomial 61, [31, 54], ⟨59, true, (66493/500000)⟩⟩, ⟨.polynomial 62, [36, 2], ⟨358, true, (88633/500000)⟩⟩, ⟨.polynomial 39, [29], ⟨123, true, (108479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [87, 102, 110, 51, 86, 84], ⟨56, false, (592819/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [0, 93, 14, 109, 108, 23], ⟨578, true, (127123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 24, 107, 50, 115, 33, 106], ⟨236, true, (5939/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [85, 1, 12, 111, 85], ⟨78, false, (164093/250000)⟩⟩]
def state31 : List Endpoint := [⟨78, false, (164093/250000)⟩, ⟨236, true, (5939/62500)⟩, ⟨578, true, (127123/1000000)⟩, ⟨56, false, (592819/1000000)⟩, ⟨123, true, (108479/1000000)⟩, ⟨358, true, (88633/500000)⟩, ⟨59, true, (66493/500000)⟩, ⟨469, true, (304141/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨78, false, (164093/250000)⟩, ⟨236, true, (5939/62500)⟩, ⟨578, true, (127123/1000000)⟩, ⟨56, false, (592819/1000000)⟩, ⟨123, true, (108479/1000000)⟩, ⟨358, true, (88633/500000)⟩, ⟨59, true, (66493/500000)⟩, ⟨469, true, (304141/1000000)⟩, ⟨347, false, (273173/500000)⟩, ⟨347, true, (153677/500000)⟩, ⟨278, true, (60959/200000)⟩, ⟨247, true, (149983/500000)⟩, ⟨78, true, (284681/1000000)⟩, ⟨467, true, (5163/50000)⟩, ⟨167, true, (25323/250000)⟩, ⟨267, true, (51853/500000)⟩, ⟨67, true, (98681/1000000)⟩, ⟨379, true, (174233/1000000)⟩, ⟨279, true, (88667/500000)⟩, ⟨79, true, (4881/40000)⟩, ⟨39, true, (76697/500000)⟩, ⟨268, true, (108089/1000000)⟩, ⟨369, true, (162201/1000000)⟩, ⟨136, true, (170333/1000000)⟩, ⟨149, true, (19629/200000)⟩, ⟨478, true, (37841/250000)⟩, ⟨139, true, (50323/500000)⟩, ⟨129, true, (19567/200000)⟩, ⟨13, true, (114573/1000000)⟩, ⟨234, true, (108479/1000000)⟩, ⟨29, true, (11049/100000)⟩, ⟨239, true, (110847/1000000)⟩, ⟨569, true, (316317/1000000)⟩, ⟨378, true, (315621/1000000)⟩, ⟨247, false, (279759/500000)⟩, ⟨89, true, (17861/50000)⟩, ⟨14, true, (330867/1000000)⟩, ⟨24, true, (66037/200000)⟩, ⟨137, true, (106533/500000)⟩, ⟨27, true, (152979/1000000)⟩, ⟨127, true, (223977/1000000)⟩, ⟨269, true, (55721/250000)⟩, ⟨145, false, (153/500)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 34, 36, 37, 38, 42, 45, 46, 47, 48, 49, 50, 53, 54, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 2, 12, 79, 56, 47], ⟨378, false, (24173/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 63, 77, 17, 79, 3], ⟨568, true, (116343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [54, 67, 42, 13, 33, 50, 28], ⟨379, false, (51353/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 16, 18, 76, 78, 72, 36], ⟨368, true, (65001/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [55, 11, 45, 77, 33, 72], ⟨346, true, (55639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [56, 12, 46, 78, 57, 29], ⟨146, false, (550197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [55, 71, 44, 15, 74, 30], ⟨479, true, (27013/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [15, 20, 74, 2, 91, 44, 46], ⟨26, true, (14559/100000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (14559/100000)⟩, ⟨479, true, (27013/250000)⟩, ⟨146, false, (550197/1000000)⟩, ⟨346, true, (55639/500000)⟩, ⟨368, true, (65001/500000)⟩, ⟨379, false, (51353/125000)⟩, ⟨568, true, (116343/1000000)⟩, ⟨378, false, (24173/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [16, 21, 75, 3, 39, 80, 26], ⟨269, true, (111827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [57, 16, 31, 4, 57], ⟨469, false, (554981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 3, 27, 19, 38, 46, 87], ⟨17, true, (145839/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [59, 4, 28, 20, 15, 85, 38], ⟨127, true, (112301/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [11, 74, 8, 79, 94, 91, 90], ⟨56, true, (144741/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [12, 75, 9, 80, 33, 32, 48], ⟨69, true, (86651/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 28, 27, 79, 80, 78, 46], ⟨579, true, (130747/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 76, 8, 28, 52, 7, 45], ⟨27, true, (77069/500000)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (77069/500000)⟩, ⟨579, true, (130747/1000000)⟩, ⟨69, true, (86651/500000)⟩, ⟨56, true, (144741/500000)⟩, ⟨127, true, (112301/500000)⟩, ⟨17, true, (145839/1000000)⟩, ⟨469, false, (554981/1000000)⟩, ⟨269, true, (111827/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 77, 9, 29, 86, 39, 42], ⟨137, true, (213643/1000000)⟩⟩, ⟨.polynomial 41, [9, 98, 90], ⟨24, true, (33159/100000)⟩⟩, ⟨.polynomial 42, [98, 7, 83], ⟨14, true, (331839/1000000)⟩⟩, ⟨.polynomial 43, [95, 5, 79], ⟨89, true, (179651/500000)⟩⟩, ⟨.polynomial 44, [72, 8, 85], ⟨247, false, (558893/1000000)⟩⟩, ⟨.polynomial 45, [42, 12, 81], ⟨289, true, (424743/1000000)⟩⟩, ⟨.polynomial 46, [17, 89, 35], ⟨347, true, (153769/500000)⟩⟩, ⟨.polynomial 47, [90, 19, 85], ⟨378, true, (158001/500000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (158001/500000)⟩, ⟨347, true, (153769/500000)⟩, ⟨289, true, (424743/1000000)⟩, ⟨247, false, (558893/1000000)⟩, ⟨89, true, (179651/500000)⟩, ⟨14, true, (331839/1000000)⟩, ⟨24, true, (33159/100000)⟩, ⟨137, true, (213643/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨378, true, (158001/500000)⟩, ⟨347, true, (153769/500000)⟩, ⟨289, true, (424743/1000000)⟩, ⟨247, false, (558893/1000000)⟩, ⟨89, true, (179651/500000)⟩, ⟨14, true, (331839/1000000)⟩, ⟨24, true, (33159/100000)⟩, ⟨137, true, (213643/1000000)⟩, ⟨27, true, (77069/500000)⟩, ⟨579, true, (130747/1000000)⟩, ⟨56, true, (144741/500000)⟩, ⟨127, true, (112301/500000)⟩, ⟨269, true, (111827/500000)⟩, ⟨26, true, (14559/100000)⟩, ⟨479, true, (27013/250000)⟩, ⟨368, true, (65001/500000)⟩, ⟨379, false, (51353/125000)⟩, ⟨568, true, (116343/1000000)⟩, ⟨236, true, (5939/62500)⟩, ⟨56, false, (592819/1000000)⟩, ⟨123, true, (108479/1000000)⟩, ⟨358, true, (88633/500000)⟩, ⟨59, true, (66493/500000)⟩, ⟨278, true, (60959/200000)⟩, ⟨78, true, (284681/1000000)⟩, ⟨467, true, (5163/50000)⟩, ⟨167, true, (25323/250000)⟩, ⟨379, true, (174233/1000000)⟩, ⟨369, true, (162201/1000000)⟩, ⟨149, true, (19629/200000)⟩, ⟨478, true, (37841/250000)⟩, ⟨129, true, (19567/200000)⟩, ⟨234, true, (108479/1000000)⟩, ⟨29, true, (11049/100000)⟩, ⟨145, false, (153/500)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 20, 21, 22, 25, 27, 28, 29, 30, 34, 36, 37, 38, 41, 46, 48, 49, 51, 53, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [15, 28, 52], ⟨389, true, (385203/1000000)⟩⟩, ⟨.polynomial 49, [26, 15, 54], ⟨469, true, (38039/125000)⟩⟩, ⟨.polynomial 50, [32, 16, 53], ⟨489, true, (11013/31250)⟩⟩, ⟨.polynomial 51, [58, 12, 56], ⟨569, true, (316747/1000000)⟩⟩, ⟨.polynomial 3, [80, 68, 37, 36, 54], ⟨239, true, (110909/1000000)⟩⟩, ⟨.polynomial 4, [11, 36, 80, 69, 49], ⟨29, true, (13831/125000)⟩⟩, ⟨.polynomial 63, [82, 27, 80, 73, 54], ⟨235, true, (28083/250000)⟩⟩, ⟨.polynomial 53, [74, 67, 2, 68, 44], ⟨234, true, (108487/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (108487/1000000)⟩, ⟨235, true, (28083/250000)⟩, ⟨29, true, (13831/125000)⟩, ⟨239, true, (110909/1000000)⟩, ⟨569, true, (316747/1000000)⟩, ⟨489, true, (11013/31250)⟩, ⟨469, true, (38039/125000)⟩, ⟨389, true, (385203/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [0, 6, 73, 68, 51], ⟨346, true, (55651/500000)⟩⟩, ⟨.polynomial 64, [49, 43, 72, 38, 71], ⟨459, false, (17391/50000)⟩⟩, ⟨.polynomial 55, [11, 39, 70, 67, 51], ⟨479, true, (13509/125000)⟩⟩, ⟨.polynomial 10, [86, 73, 16, 31, 55], ⟨13, true, (57353/500000)⟩⟩, ⟨.polynomial 11, [87, 41, 81, 78, 58], ⟨129, true, (24459/250000)⟩⟩, ⟨.polynomial 12, [1, 42, 82, 75, 59], ⟨139, true, (20133/200000)⟩⟩, ⟨.polynomial 14, [15, 65, 14, 3, 30], ⟨478, true, (76373/500000)⟩⟩, ⟨.polynomial 16, [75, 71, 1, 73, 53], ⟨149, true, (98147/1000000)⟩⟩]
def state36 : List Endpoint := [⟨149, true, (98147/1000000)⟩, ⟨478, true, (76373/500000)⟩, ⟨139, true, (20133/200000)⟩, ⟨129, true, (24459/250000)⟩, ⟨13, true, (57353/500000)⟩, ⟨479, true, (13509/125000)⟩, ⟨459, false, (17391/50000)⟩, ⟨346, true, (55651/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [42, 8, 75, 82, 23, 81, 19], ⟨136, true, (170693/1000000)⟩⟩, ⟨.polynomial 18, [76, 81, 70, 9, 44, 82, 20], ⟨369, true, (81263/500000)⟩⟩, ⟨.polynomial 57, [79, 30, 15, 36, 17, 83, 58], ⟨268, true, (10877/100000)⟩⟩, ⟨.polynomial 58, [25, 5, 24, 14, 94, 79, 63], ⟨39, true, (153709/1000000)⟩⟩, ⟨.polynomial 21, [44, 4, 71, 25, 24, 77, 56], ⟨79, true, (122467/1000000)⟩⟩, ⟨.polynomial 22, [44, 5, 72, 87, 23, 78, 57], ⟨279, true, (177901/1000000)⟩⟩, ⟨.polynomial 23, [22, 6, 73, 84, 21, 79, 58], ⟨379, true, (87239/500000)⟩⟩, ⟨.polynomial 24, [97, 76, 45, 82, 3, 78, 61], ⟨67, true, (98819/1000000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (98819/1000000)⟩, ⟨379, true, (87239/500000)⟩, ⟨279, true, (177901/1000000)⟩, ⟨79, true, (122467/1000000)⟩, ⟨39, true, (153709/1000000)⟩, ⟨268, true, (10877/100000)⟩, ⟨369, true, (81263/500000)⟩, ⟨136, true, (170693/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [16, 77, 88, 83, 19, 49, 64], ⟨267, true, (25977/250000)⟩⟩, ⟨.polynomial 26, [87, 78, 9, 84, 11, 50, 65], ⟨167, true, (10147/100000)⟩⟩, ⟨.polynomial 59, [17, 77, 85, 23, 27, 78, 63], ⟨467, true, (103951/1000000)⟩⟩, ⟨.polynomial 31, [3, 95, 81], ⟨78, true, (284819/1000000)⟩⟩, ⟨.polynomial 33, [93, 3, 1], ⟨247, true, (300859/1000000)⟩⟩, ⟨.polynomial 34, [4, 10, 83], ⟨278, true, (152839/500000)⟩⟩, ⟨.polynomial 35, [21, 89, 3], ⟨347, true, (308253/1000000)⟩⟩, ⟨.polynomial 36, [71, 8, 20], ⟨347, false, (54591/100000)⟩⟩]
def state38 : List Endpoint := [⟨347, false, (54591/100000)⟩, ⟨347, true, (308253/1000000)⟩, ⟨278, true, (152839/500000)⟩, ⟨247, true, (300859/1000000)⟩, ⟨78, true, (284819/1000000)⟩, ⟨467, true, (103951/1000000)⟩, ⟨167, true, (10147/100000)⟩, ⟨267, true, (25977/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 60, [70, 9, 41], ⟨357, false, (111941/250000)⟩⟩, ⟨.polynomial 38, [6, 22, 86], ⟨469, true, (305023/1000000)⟩⟩, ⟨.polynomial 61, [30, 53], ⟨59, true, (26639/200000)⟩⟩, ⟨.polynomial 62, [35, 2], ⟨358, true, (22211/125000)⟩⟩, ⟨.polynomial 39, [28], ⟨123, true, (108487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [87, 102, 110, 50, 86, 84], ⟨56, false, (296389/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [0, 93, 14, 109, 108, 55], ⟨578, true, (127133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 56, 107, 49, 115, 32, 106], ⟨236, true, (95051/1000000)⟩⟩]
def state39 : List Endpoint := [⟨236, true, (95051/1000000)⟩, ⟨578, true, (127133/1000000)⟩, ⟨56, false, (296389/500000)⟩, ⟨123, true, (108487/1000000)⟩, ⟨358, true, (22211/125000)⟩, ⟨59, true, (26639/200000)⟩, ⟨469, true, (305023/1000000)⟩, ⟨357, false, (111941/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨236, true, (95051/1000000)⟩, ⟨578, true, (127133/1000000)⟩, ⟨123, true, (108487/1000000)⟩, ⟨358, true, (22211/125000)⟩, ⟨59, true, (26639/200000)⟩, ⟨469, true, (305023/1000000)⟩, ⟨347, false, (54591/100000)⟩, ⟨347, true, (308253/1000000)⟩, ⟨278, true, (152839/500000)⟩, ⟨247, true, (300859/1000000)⟩, ⟨78, true, (284819/1000000)⟩, ⟨467, true, (103951/1000000)⟩, ⟨167, true, (10147/100000)⟩, ⟨267, true, (25977/250000)⟩, ⟨67, true, (98819/1000000)⟩, ⟨379, true, (87239/500000)⟩, ⟨279, true, (177901/1000000)⟩, ⟨79, true, (122467/1000000)⟩, ⟨39, true, (153709/1000000)⟩, ⟨268, true, (10877/100000)⟩, ⟨369, true, (81263/500000)⟩, ⟨136, true, (170693/1000000)⟩, ⟨149, true, (98147/1000000)⟩, ⟨478, true, (76373/500000)⟩, ⟨139, true, (20133/200000)⟩, ⟨129, true, (24459/250000)⟩, ⟨13, true, (57353/500000)⟩, ⟨459, false, (17391/50000)⟩, ⟨234, true, (108487/1000000)⟩, ⟨29, true, (13831/125000)⟩, ⟨239, true, (110909/1000000)⟩, ⟨569, true, (316747/1000000)⟩, ⟨378, true, (158001/500000)⟩, ⟨247, false, (558893/1000000)⟩, ⟨89, true, (179651/500000)⟩, ⟨14, true, (331839/1000000)⟩, ⟨24, true, (33159/100000)⟩, ⟨137, true, (213643/1000000)⟩, ⟨27, true, (77069/500000)⟩, ⟨127, true, (112301/500000)⟩, ⟨269, true, (111827/500000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 36, 40, 43, 44, 45, 46, 47, 48, 51, 52, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [51, 1, 10, 76, 51], ⟨78, false, (328181/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [52, 2, 11, 77, 55, 46], ⟨378, false, (241723/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 62, 75, 16, 77, 3], ⟨568, true, (58173/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [53, 66, 42, 12, 33, 49, 27], ⟨379, false, (51233/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [37, 15, 17, 74, 76, 71, 36], ⟨368, true, (130107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [54, 10, 45, 75, 33, 71], ⟨346, true, (11139/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [55, 11, 46, 76, 56, 28], ⟨146, false, (549427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [54, 70, 44, 14, 35, 57], ⟨247, false, (558341/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, false, (558341/1000000)⟩, ⟨146, false, (549427/1000000)⟩, ⟨346, true, (11139/100000)⟩, ⟨368, true, (130107/1000000)⟩, ⟨379, false, (51233/125000)⟩, ⟨568, true, (58173/500000)⟩, ⟨378, false, (241723/500000)⟩, ⟨78, false, (328181/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [55, 71, 45, 15, 74, 30], ⟨479, true, (108153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [15, 20, 74, 3, 90, 45, 47], ⟨26, true, (3653/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [16, 21, 75, 4, 40, 79, 26], ⟨269, true, (27989/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [57, 16, 31, 5, 57], ⟨469, false, (34659/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [58, 3, 27, 19, 38, 47, 86], ⟨17, true, (73067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [59, 4, 28, 20, 15, 84, 38], ⟨127, true, (224781/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [12, 74, 9, 79, 93, 90, 89], ⟨56, true, (289487/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [13, 75, 10, 80, 33, 32, 49], ⟨69, true, (43509/250000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (43509/250000)⟩, ⟨56, true, (289487/1000000)⟩, ⟨127, true, (224781/1000000)⟩, ⟨17, true, (73067/500000)⟩, ⟨469, false, (34659/62500)⟩, ⟨269, true, (27989/125000)⟩, ⟨26, true, (3653/25000)⟩, ⟨479, true, (108153/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 28, 27, 79, 80, 78, 47], ⟨579, true, (130873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 76, 8, 28, 53, 7, 46], ⟨27, true, (154619/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 77, 9, 29, 86, 39, 42], ⟨137, true, (53457/250000)⟩⟩, ⟨.polynomial 41, [9, 97, 89], ⟨24, true, (8303/25000)⟩⟩, ⟨.polynomial 42, [97, 7, 83], ⟨14, true, (166067/500000)⟩⟩, ⟨.polynomial 43, [94, 5, 79], ⟨89, true, (90009/250000)⟩⟩, ⟨.polynomial 45, [41, 11, 80], ⟨289, true, (212841/500000)⟩⟩, ⟨.polynomial 46, [17, 88, 34], ⟨347, true, (308341/1000000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (308341/1000000)⟩, ⟨289, true, (212841/500000)⟩, ⟨89, true, (90009/250000)⟩, ⟨14, true, (166067/500000)⟩, ⟨24, true, (8303/25000)⟩, ⟨137, true, (53457/250000)⟩, ⟨27, true, (154619/1000000)⟩, ⟨579, true, (130873/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨347, true, (308341/1000000)⟩, ⟨289, true, (212841/500000)⟩, ⟨89, true, (90009/250000)⟩, ⟨14, true, (166067/500000)⟩, ⟨24, true, (8303/25000)⟩, ⟨137, true, (53457/250000)⟩, ⟨27, true, (154619/1000000)⟩, ⟨579, true, (130873/1000000)⟩, ⟨56, true, (289487/1000000)⟩, ⟨127, true, (224781/1000000)⟩, ⟨269, true, (27989/125000)⟩, ⟨26, true, (3653/25000)⟩, ⟨479, true, (108153/1000000)⟩, ⟨247, false, (558341/1000000)⟩, ⟨368, true, (130107/1000000)⟩, ⟨379, false, (51233/125000)⟩, ⟨568, true, (58173/500000)⟩, ⟨236, true, (95051/1000000)⟩, ⟨123, true, (108487/1000000)⟩, ⟨358, true, (22211/125000)⟩, ⟨59, true, (26639/200000)⟩, ⟨278, true, (152839/500000)⟩, ⟨78, true, (284819/1000000)⟩, ⟨467, true, (103951/1000000)⟩, ⟨167, true, (10147/100000)⟩, ⟨379, true, (87239/500000)⟩, ⟨369, true, (81263/500000)⟩, ⟨149, true, (98147/1000000)⟩, ⟨478, true, (76373/500000)⟩, ⟨129, true, (24459/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨234, true, (108487/1000000)⟩, ⟨29, true, (13831/125000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 16, 19, 20, 21, 24, 26, 27, 28, 32, 34, 35, 36, 39, 44, 46, 47, 49, 51, 52, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 47, [57, 14, 52], ⟨378, true, (316107/1000000)⟩⟩, ⟨.polynomial 48, [15, 27, 51], ⟨389, true, (385633/1000000)⟩⟩, ⟨.polynomial 49, [25, 14, 53], ⟨469, true, (19069/62500)⟩⟩, ⟨.polynomial 50, [31, 15, 52], ⟨489, true, (353899/1000000)⟩⟩, ⟨.polynomial 51, [57, 11, 55], ⟨569, true, (316873/1000000)⟩⟩, ⟨.polynomial 3, [78, 66, 37, 36, 53], ⟨239, true, (13867/125000)⟩⟩, ⟨.polynomial 4, [10, 35, 78, 67, 48], ⟨29, true, (27677/250000)⟩⟩, ⟨.polynomial 63, [80, 26, 78, 71, 53], ⟨235, true, (112401/1000000)⟩⟩]
def state43 : List Endpoint := [⟨235, true, (112401/1000000)⟩, ⟨29, true, (27677/250000)⟩, ⟨239, true, (13867/125000)⟩, ⟨569, true, (316873/1000000)⟩, ⟨489, true, (353899/1000000)⟩, ⟨469, true, (19069/62500)⟩, ⟨389, true, (385633/1000000)⟩, ⟨378, true, (316107/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [72, 66, 2, 67, 43], ⟨234, true, (108491/1000000)⟩⟩, ⟨.polynomial 54, [0, 6, 71, 67, 50], ⟨346, true, (111401/1000000)⟩⟩, ⟨.polynomial 55, [10, 37, 68, 65, 49], ⟨479, true, (108163/1000000)⟩⟩, ⟨.polynomial 10, [83, 71, 14, 29, 53], ⟨13, true, (57373/500000)⟩⟩, ⟨.polynomial 12, [0, 39, 78, 72, 56], ⟨139, true, (10067/100000)⟩⟩, ⟨.polynomial 14, [13, 62, 12, 2, 28], ⟨478, true, (19173/125000)⟩⟩, ⟨.polynomial 16, [72, 68, 1, 70, 50], ⟨149, true, (24537/250000)⟩⟩, ⟨.polynomial 56, [39, 6, 72, 78, 20, 77, 28], ⟨136, true, (10683/62500)⟩⟩]
def state44 : List Endpoint := [⟨136, true, (10683/62500)⟩, ⟨149, true, (24537/250000)⟩, ⟨478, true, (19173/125000)⟩, ⟨139, true, (10067/100000)⟩, ⟨13, true, (57373/500000)⟩, ⟨479, true, (108163/1000000)⟩, ⟨346, true, (111401/1000000)⟩, ⟨234, true, (108491/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 18, [73, 77, 67, 7, 41, 78, 29], ⟨369, true, (20341/125000)⟩⟩, ⟨.polynomial 57, [76, 27, 13, 34, 15, 79, 55], ⟨268, true, (109029/1000000)⟩⟩, ⟨.polynomial 58, [22, 5, 21, 12, 90, 76, 60], ⟨39, true, (153819/1000000)⟩⟩, ⟨.polynomial 21, [41, 4, 68, 22, 21, 74, 53], ⟨79, true, (122613/1000000)⟩⟩, ⟨.polynomial 22, [41, 5, 69, 83, 21, 75, 54], ⟨279, true, (178133/1000000)⟩⟩, ⟨.polynomial 23, [20, 6, 70, 81, 19, 76, 55], ⟨379, true, (87273/500000)⟩⟩, ⟨.polynomial 24, [93, 73, 42, 79, 3, 75, 58], ⟨67, true, (49429/500000)⟩⟩, ⟨.polynomial 25, [14, 74, 84, 80, 17, 46, 61], ⟨267, true, (26001/250000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (26001/250000)⟩, ⟨67, true, (49429/500000)⟩, ⟨379, true, (87273/500000)⟩, ⟨279, true, (178133/1000000)⟩, ⟨79, true, (122613/1000000)⟩, ⟨39, true, (153819/1000000)⟩, ⟨268, true, (109029/1000000)⟩, ⟨369, true, (20341/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [84, 75, 9, 81, 11, 47, 62], ⟨167, true, (20311/200000)⟩⟩, ⟨.polynomial 59, [15, 74, 82, 21, 25, 75, 60], ⟨467, true, (104273/1000000)⟩⟩, ⟨.polynomial 31, [3, 91, 78], ⟨78, true, (142429/500000)⟩⟩, ⟨.polynomial 33, [89, 3, 1], ⟨247, true, (301277/1000000)⟩⟩, ⟨.polynomial 34, [4, 10, 80], ⟨278, true, (306033/1000000)⟩⟩, ⟨.polynomial 35, [19, 86, 3], ⟨347, true, (154337/500000)⟩⟩, ⟨.polynomial 36, [68, 8, 19], ⟨347, false, (545751/1000000)⟩⟩, ⟨.polynomial 60, [67, 9, 38], ⟨357, false, (44757/100000)⟩⟩]
def state46 : List Endpoint := [⟨357, false, (44757/100000)⟩, ⟨347, false, (545751/1000000)⟩, ⟨347, true, (154337/500000)⟩, ⟨278, true, (306033/1000000)⟩, ⟨247, true, (301277/1000000)⟩, ⟨78, true, (142429/500000)⟩, ⟨467, true, (104273/1000000)⟩, ⟨167, true, (20311/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 38, [6, 21, 83], ⟨469, true, (76359/250000)⟩⟩, ⟨.polynomial 62, [32, 1], ⟨358, true, (177807/1000000)⟩⟩, ⟨.polynomial 39, [25], ⟨123, true, (108491/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [83, 97, 105, 46, 82, 80], ⟨56, false, (296381/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [0, 89, 13, 104, 103, 52], ⟨578, true, (127137/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [80, 53, 102, 45, 110, 29, 101], ⟨236, true, (47529/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [81, 1, 11, 106, 81], ⟨78, false, (328179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [82, 2, 12, 107, 85, 76], ⟨378, false, (241721/500000)⟩⟩]
def state47 : List Endpoint := [⟨378, false, (241721/500000)⟩, ⟨78, false, (328179/500000)⟩, ⟨236, true, (47529/500000)⟩, ⟨578, true, (127137/1000000)⟩, ⟨56, false, (296381/500000)⟩, ⟨123, true, (108491/1000000)⟩, ⟨358, true, (177807/1000000)⟩, ⟨469, true, (76359/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 92, 105, 17, 107, 3], ⟨568, true, (116347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [83, 96, 50, 13, 35, 79, 28], ⟨379, false, (51177/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [55, 16, 18, 104, 106, 101, 41], ⟨368, true, (130161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [84, 10, 53, 105, 34, 101], ⟨346, true, (55721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [85, 11, 54, 106, 86, 29], ⟨146, false, (549169/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [84, 100, 50, 15, 36, 87], ⟨247, false, (111631/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [85, 101, 51, 16, 104, 31], ⟨479, true, (108201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 21, 104, 3, 120, 51, 53], ⟨26, true, (14633/100000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (14633/100000)⟩, ⟨479, true, (108201/1000000)⟩, ⟨247, false, (111631/200000)⟩, ⟨146, false, (549169/1000000)⟩, ⟨346, true, (55721/500000)⟩, ⟨368, true, (130161/1000000)⟩, ⟨379, false, (51177/125000)⟩, ⟨568, true, (116347/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨26, true, (14633/100000)⟩, ⟨479, true, (108201/1000000)⟩, ⟨247, false, (111631/200000)⟩, ⟨146, false, (549169/1000000)⟩, ⟨346, true, (55721/500000)⟩, ⟨368, true, (130161/1000000)⟩, ⟨379, false, (51177/125000)⟩, ⟨568, true, (116347/1000000)⟩, ⟨378, false, (241721/500000)⟩, ⟨236, true, (47529/500000)⟩, ⟨123, true, (108491/1000000)⟩, ⟨358, true, (177807/1000000)⟩, ⟨469, true, (76359/250000)⟩, ⟨347, false, (545751/1000000)⟩, ⟨347, true, (154337/500000)⟩, ⟨278, true, (306033/1000000)⟩, ⟨78, true, (142429/500000)⟩, ⟨467, true, (104273/1000000)⟩, ⟨167, true, (20311/200000)⟩, ⟨379, true, (87273/500000)⟩, ⟨279, true, (178133/1000000)⟩, ⟨79, true, (122613/1000000)⟩, ⟨39, true, (153819/1000000)⟩, ⟨268, true, (109029/1000000)⟩, ⟨369, true, (20341/125000)⟩, ⟨136, true, (10683/62500)⟩, ⟨149, true, (24537/250000)⟩, ⟨478, true, (19173/125000)⟩, ⟨139, true, (10067/100000)⟩, ⟨13, true, (57373/500000)⟩, ⟨234, true, (108491/1000000)⟩, ⟨29, true, (27677/250000)⟩, ⟨239, true, (13867/125000)⟩, ⟨569, true, (316873/1000000)⟩, ⟨89, true, (90009/250000)⟩, ⟨14, true, (166067/500000)⟩, ⟨24, true, (8303/25000)⟩, ⟨129, true, (24459/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 17, 18, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 50, 51, 52, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [13, 17, 63, 4, 32, 67, 20], ⟨269, true, (44803/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [45, 13, 25, 5, 45], ⟨469, false, (55429/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [46, 3, 21, 16, 31, 37, 74], ⟨17, true, (73111/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 4, 22, 17, 13, 72, 40], ⟨127, true, (224831/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [12, 62, 9, 67, 81, 78, 77], ⟨56, true, (289489/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [13, 63, 10, 68, 27, 26, 39], ⟨69, true, (174289/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 24, 23, 67, 68, 66, 39], ⟨579, true, (4091/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 64, 8, 24, 43, 7, 38], ⟨27, true, (15481/100000)⟩⟩]
def state49 : List Endpoint := [⟨27, true, (15481/100000)⟩, ⟨579, true, (4091/31250)⟩, ⟨69, true, (174289/1000000)⟩, ⟨56, true, (289489/1000000)⟩, ⟨127, true, (224831/1000000)⟩, ⟨17, true, (73111/500000)⟩, ⟨469, false, (55429/100000)⟩, ⟨269, true, (44803/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 65, 9, 25, 74, 33, 36], ⟨137, true, (42787/200000)⟩⟩, ⟨.polynomial 41, [9, 85, 77], ⟨24, true, (33233/100000)⟩⟩, ⟨.polynomial 42, [85, 7, 71], ⟨14, true, (166111/500000)⟩⟩, ⟨.polynomial 43, [82, 5, 67], ⟨89, true, (360289/1000000)⟩⟩, ⟨.polynomial 45, [35, 11, 68], ⟨289, true, (106511/250000)⟩⟩, ⟨.polynomial 46, [17, 76, 30], ⟨347, true, (61743/200000)⟩⟩, ⟨.polynomial 47, [77, 19, 72], ⟨378, true, (316161/1000000)⟩⟩, ⟨.polynomial 48, [20, 39, 71], ⟨389, true, (385889/1000000)⟩⟩]
def state50 : List Endpoint := [⟨389, true, (385889/1000000)⟩, ⟨378, true, (316161/1000000)⟩, ⟨347, true, (61743/200000)⟩, ⟨289, true, (106511/250000)⟩, ⟨89, true, (360289/1000000)⟩, ⟨14, true, (166111/500000)⟩, ⟨24, true, (33233/100000)⟩, ⟨137, true, (42787/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 49, [33, 17, 73], ⟨469, true, (152737/500000)⟩⟩, ⟨.polynomial 50, [44, 18, 72], ⟨489, true, (70917/200000)⟩⟩, ⟨.polynomial 51, [77, 11, 75], ⟨569, true, (19807/62500)⟩⟩, ⟨.polynomial 3, [98, 86, 50, 49, 73], ⟨239, true, (55473/500000)⟩⟩, ⟨.polynomial 4, [10, 57, 98, 87, 68], ⟨29, true, (110731/1000000)⟩⟩, ⟨.polynomial 63, [100, 32, 98, 91, 73], ⟨235, true, (5621/50000)⟩⟩, ⟨.polynomial 53, [92, 86, 2, 87, 63], ⟨234, true, (27123/250000)⟩⟩, ⟨.polynomial 54, [0, 6, 91, 87, 70], ⟨346, true, (111447/1000000)⟩⟩]
def state51 : List Endpoint := [⟨346, true, (111447/1000000)⟩, ⟨234, true, (27123/250000)⟩, ⟨235, true, (5621/50000)⟩, ⟨29, true, (110731/1000000)⟩, ⟨239, true, (55473/500000)⟩, ⟨569, true, (19807/62500)⟩, ⟨489, true, (70917/200000)⟩, ⟨469, true, (152737/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [10, 50, 88, 85, 69], ⟨479, true, (21641/200000)⟩⟩, ⟨.polynomial 10, [103, 91, 14, 35, 73], ⟨13, true, (57379/500000)⟩⟩, ⟨.polynomial 12, [0, 52, 98, 92, 76], ⟨139, true, (1573/15625)⟩⟩, ⟨.polynomial 14, [13, 82, 12, 2, 33], ⟨478, true, (38421/250000)⟩⟩, ⟨.polynomial 56, [46, 5, 91, 97, 19, 96, 30], ⟨136, true, (8551/50000)⟩⟩, ⟨.polynomial 18, [92, 96, 86, 6, 48, 97, 31], ⟨369, true, (81397/500000)⟩⟩, ⟨.polynomial 57, [95, 29, 12, 39, 14, 98, 74], ⟨268, true, (109151/1000000)⟩⟩, ⟨.polynomial 58, [21, 4, 20, 11, 109, 95, 79], ⟨39, true, (153859/1000000)⟩⟩]
def state52 : List Endpoint := [⟨39, true, (153859/1000000)⟩, ⟨268, true, (109151/1000000)⟩, ⟨369, true, (81397/500000)⟩, ⟨136, true, (8551/50000)⟩, ⟨478, true, (38421/250000)⟩, ⟨139, true, (1573/15625)⟩, ⟨13, true, (57379/500000)⟩, ⟨479, true, (21641/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨39, true, (153859/1000000)⟩, ⟨268, true, (109151/1000000)⟩, ⟨369, true, (81397/500000)⟩, ⟨136, true, (8551/50000)⟩, ⟨478, true, (38421/250000)⟩, ⟨139, true, (1573/15625)⟩, ⟨13, true, (57379/500000)⟩, ⟨479, true, (21641/200000)⟩, ⟨346, true, (111447/1000000)⟩, ⟨234, true, (27123/250000)⟩, ⟨235, true, (5621/50000)⟩, ⟨29, true, (110731/1000000)⟩, ⟨239, true, (55473/500000)⟩, ⟨569, true, (19807/62500)⟩, ⟨489, true, (70917/200000)⟩, ⟨389, true, (385889/1000000)⟩, ⟨378, true, (316161/1000000)⟩, ⟨347, true, (61743/200000)⟩, ⟨289, true, (106511/250000)⟩, ⟨89, true, (360289/1000000)⟩, ⟨14, true, (166111/500000)⟩, ⟨24, true, (33233/100000)⟩, ⟨137, true, (42787/200000)⟩, ⟨27, true, (15481/100000)⟩, ⟨579, true, (4091/31250)⟩, ⟨56, true, (289489/1000000)⟩, ⟨127, true, (224831/1000000)⟩, ⟨269, true, (44803/200000)⟩, ⟨26, true, (14633/100000)⟩, ⟨247, false, (111631/200000)⟩, ⟨568, true, (116347/1000000)⟩, ⟨278, true, (306033/1000000)⟩, ⟨78, true, (142429/500000)⟩, ⟨467, true, (104273/1000000)⟩, ⟨149, true, (24537/250000)⟩, ⟨129, true, (24459/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 31, 32, 34, 39, 47, 48, 49, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 21, [32, 34, 53, 20, 19, 59, 38], ⟨79, true, (6133/50000)⟩⟩, ⟨.polynomial 22, [32, 35, 54, 68, 19, 60, 39], ⟨279, true, (11139/62500)⟩⟩, ⟨.polynomial 23, [18, 36, 55, 66, 17, 61, 40], ⟨379, true, (21823/125000)⟩⟩, ⟨.polynomial 25, [12, 58, 68, 64, 15, 36, 45], ⟨267, true, (104049/1000000)⟩⟩, ⟨.polynomial 26, [68, 59, 38, 65, 9, 37, 46], ⟨167, true, (50797/500000)⟩⟩, ⟨.polynomial 65, [30, 58, 62, 24, 77, 59, 42], ⟨67, true, (49439/500000)⟩⟩, ⟨.polynomial 59, [14, 59, 67, 20, 23, 60, 45], ⟨467, true, (52211/500000)⟩⟩, ⟨.polynomial 31, [1, 76, 63], ⟨78, true, (142439/500000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (142439/500000)⟩, ⟨467, true, (52211/500000)⟩, ⟨67, true, (49439/500000)⟩, ⟨167, true, (50797/500000)⟩, ⟨267, true, (104049/1000000)⟩, ⟨379, true, (21823/125000)⟩, ⟨279, true, (11139/62500)⟩, ⟨79, true, (6133/50000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 33, [74, 4, 1], ⟨247, true, (301471/1000000)⟩⟩, ⟨.polynomial 34, [5, 10, 65], ⟨278, true, (1531/5000)⟩⟩, ⟨.polynomial 35, [18, 71, 3], ⟨347, true, (308869/1000000)⟩⟩, ⟨.polynomial 36, [53, 8, 18], ⟨347, false, (545671/1000000)⟩⟩, ⟨.polynomial 60, [52, 9, 36], ⟨357, false, (447493/1000000)⟩⟩, ⟨.polynomial 38, [6, 20, 68], ⟨469, true, (305627/1000000)⟩⟩, ⟨.polynomial 62, [30, 1], ⟨358, true, (88931/500000)⟩⟩, ⟨.polynomial 39, [24], ⟨123, true, (27123/250000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (27123/250000)⟩, ⟨358, true, (88931/500000)⟩, ⟨469, true, (305627/1000000)⟩, ⟨357, false, (447493/1000000)⟩, ⟨347, false, (545671/1000000)⟩, ⟨347, true, (308869/1000000)⟩, ⟨278, true, (1531/5000)⟩, ⟨247, true, (301471/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [68, 82, 90, 44, 67, 65], ⟨56, false, (148189/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [0, 74, 11, 89, 88, 47], ⟨578, true, (63569/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 48, 87, 43, 95, 28, 86], ⟨236, true, (4753/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [66, 1, 11, 91, 66], ⟨78, false, (656357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 2, 12, 92, 70, 61], ⟨378, false, (6043/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 77, 90, 15, 92, 3], ⟨568, true, (29087/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [68, 81, 48, 13, 34, 64, 27], ⟨379, false, (409209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [52, 16, 19, 89, 91, 86, 39], ⟨368, true, (130183/1000000)⟩⟩]
def state55 : List Endpoint := [⟨368, true, (130183/1000000)⟩, ⟨379, false, (409209/1000000)⟩, ⟨568, true, (29087/250000)⟩, ⟨378, false, (6043/12500)⟩, ⟨78, false, (656357/1000000)⟩, ⟨236, true, (4753/50000)⟩, ⟨578, true, (63569/500000)⟩, ⟨56, false, (148189/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [69, 10, 51, 90, 33, 86], ⟨346, true, (55733/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 11, 52, 91, 71, 59], ⟨146, false, (274533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [69, 85, 48, 15, 35, 72], ⟨247, false, (17439/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [70, 86, 49, 16, 89, 61], ⟨479, true, (108223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 21, 89, 3, 105, 49, 51], ⟨26, true, (29283/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [17, 22, 90, 4, 41, 94, 27], ⟨269, true, (11203/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [72, 16, 32, 5, 72], ⟨469, false, (2771/5000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [73, 3, 28, 20, 37, 51, 101], ⟨17, true, (73127/500000)⟩⟩]
def state56 : List Endpoint := [⟨17, true, (73127/500000)⟩, ⟨469, false, (2771/5000)⟩, ⟨269, true, (11203/50000)⟩, ⟨26, true, (29283/200000)⟩, ⟨479, true, (108223/1000000)⟩, ⟨247, false, (17439/31250)⟩, ⟨146, false, (274533/500000)⟩, ⟨346, true, (55733/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨17, true, (73127/500000)⟩, ⟨469, false, (2771/5000)⟩, ⟨269, true, (11203/50000)⟩, ⟨26, true, (29283/200000)⟩, ⟨479, true, (108223/1000000)⟩, ⟨247, false, (17439/31250)⟩, ⟨146, false, (274533/500000)⟩, ⟨346, true, (55733/500000)⟩, ⟨368, true, (130183/1000000)⟩, ⟨379, false, (409209/1000000)⟩, ⟨568, true, (29087/250000)⟩, ⟨378, false, (6043/12500)⟩, ⟨236, true, (4753/50000)⟩, ⟨123, true, (27123/250000)⟩, ⟨358, true, (88931/500000)⟩, ⟨347, true, (308869/1000000)⟩, ⟨278, true, (1531/5000)⟩, ⟨78, true, (142439/500000)⟩, ⟨467, true, (52211/500000)⟩, ⟨167, true, (50797/500000)⟩, ⟨379, true, (21823/125000)⟩, ⟨79, true, (6133/50000)⟩, ⟨39, true, (153859/1000000)⟩, ⟨268, true, (109151/1000000)⟩, ⟨369, true, (81397/500000)⟩, ⟨136, true, (8551/50000)⟩, ⟨478, true, (38421/250000)⟩, ⟨139, true, (1573/15625)⟩, ⟨234, true, (27123/250000)⟩, ⟨29, true, (110731/1000000)⟩, ⟨569, true, (19807/62500)⟩, ⟨89, true, (360289/1000000)⟩, ⟨24, true, (33233/100000)⟩, ⟨149, true, (24537/250000)⟩, ⟨129, true, (24459/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 21, 22, 24, 25, 27, 29, 31, 32, 33, 34, 35, 36, 37, 41, 43, 45, 51, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [41, 4, 20, 15, 13, 66, 34], ⟨127, true, (224859/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [12, 56, 9, 61, 75, 72, 71], ⟨56, true, (28949/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [13, 57, 10, 62, 24, 23, 33], ⟨69, true, (87187/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 22, 21, 61, 62, 60, 33], ⟨579, true, (5237/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 58, 8, 22, 36, 7, 33], ⟨27, true, (30977/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 59, 9, 23, 68, 30, 32], ⟨137, true, (8559/40000)⟩⟩, ⟨.polynomial 41, [9, 79, 71], ⟨24, true, (66483/200000)⟩⟩, ⟨.polynomial 42, [79, 7, 65], ⟨14, true, (166127/500000)⟩⟩]
def state57 : List Endpoint := [⟨14, true, (166127/500000)⟩, ⟨24, true, (66483/200000)⟩, ⟨137, true, (8559/40000)⟩, ⟨27, true, (30977/200000)⟩, ⟨579, true, (5237/40000)⟩, ⟨69, true, (87187/500000)⟩, ⟨56, true, (28949/100000)⟩, ⟨127, true, (224859/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 43, [76, 5, 61], ⟨89, true, (180187/500000)⟩⟩, ⟨.polynomial 45, [32, 11, 62], ⟨289, true, (426211/1000000)⟩⟩, ⟨.polynomial 46, [17, 70, 28], ⟨347, true, (38611/125000)⟩⟩, ⟨.polynomial 47, [71, 19, 66], ⟨378, true, (316183/1000000)⟩⟩, ⟨.polynomial 48, [20, 36, 65], ⟨389, true, (385977/1000000)⟩⟩, ⟨.polynomial 49, [31, 17, 67], ⟨469, true, (61129/200000)⟩⟩, ⟨.polynomial 50, [40, 18, 66], ⟨489, true, (354907/1000000)⟩⟩, ⟨.polynomial 51, [71, 11, 69], ⟨569, true, (12677/40000)⟩⟩]
def state58 : List Endpoint := [⟨569, true, (12677/40000)⟩, ⟨489, true, (354907/1000000)⟩, ⟨469, true, (61129/200000)⟩, ⟨389, true, (385977/1000000)⟩, ⟨378, true, (316183/1000000)⟩, ⟨347, true, (38611/125000)⟩, ⟨289, true, (426211/1000000)⟩, ⟨89, true, (180187/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 3, [92, 80, 45, 44, 67], ⟨239, true, (110949/1000000)⟩⟩, ⟨.polynomial 4, [10, 51, 92, 81, 62], ⟨29, true, (110741/1000000)⟩⟩, ⟨.polynomial 63, [94, 32, 92, 85, 67], ⟨235, true, (112429/1000000)⟩⟩, ⟨.polynomial 53, [86, 80, 2, 81, 57], ⟨234, true, (108493/1000000)⟩⟩, ⟨.polynomial 54, [0, 6, 85, 81, 64], ⟨346, true, (111469/1000000)⟩⟩, ⟨.polynomial 55, [10, 54, 82, 79, 63], ⟨479, true, (4329/40000)⟩⟩, ⟨.polynomial 10, [97, 85, 14, 35, 67], ⟨13, true, (57381/500000)⟩⟩, ⟨.polynomial 12, [0, 56, 92, 86, 70], ⟨139, true, (100673/1000000)⟩⟩]
def state59 : List Endpoint := [⟨139, true, (100673/1000000)⟩, ⟨13, true, (57381/500000)⟩, ⟨479, true, (4329/40000)⟩, ⟨346, true, (111469/1000000)⟩, ⟨234, true, (108493/1000000)⟩, ⟨235, true, (112429/1000000)⟩, ⟨29, true, (110741/1000000)⟩, ⟨239, true, (110949/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 14, [13, 76, 12, 2, 33], ⟨478, true, (76911/500000)⟩⟩, ⟨.polynomial 56, [44, 5, 85, 91, 19, 90, 30], ⟨136, true, (171067/1000000)⟩⟩, ⟨.polynomial 18, [86, 90, 80, 6, 46, 91, 31], ⟨369, true, (10177/62500)⟩⟩, ⟨.polynomial 57, [89, 29, 12, 39, 14, 92, 68], ⟨268, true, (109203/1000000)⟩⟩, ⟨.polynomial 58, [21, 4, 20, 11, 103, 89, 73], ⟨39, true, (76937/500000)⟩⟩, ⟨.polynomial 21, [46, 62, 81, 21, 20, 87, 66], ⟨79, true, (122677/1000000)⟩⟩, ⟨.polynomial 22, [46, 63, 82, 96, 20, 88, 67], ⟨279, true, (89133/500000)⟩⟩, ⟨.polynomial 23, [19, 64, 83, 94, 18, 89, 68], ⟨379, true, (87299/500000)⟩⟩]
def state60 : List Endpoint := [⟨379, true, (87299/500000)⟩, ⟨279, true, (89133/500000)⟩, ⟨79, true, (122677/1000000)⟩, ⟨39, true, (76937/500000)⟩, ⟨268, true, (109203/1000000)⟩, ⟨369, true, (10177/62500)⟩, ⟨136, true, (171067/1000000)⟩, ⟨478, true, (76911/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨379, true, (87299/500000)⟩, ⟨279, true, (89133/500000)⟩, ⟨79, true, (122677/1000000)⟩, ⟨39, true, (76937/500000)⟩, ⟨268, true, (109203/1000000)⟩, ⟨369, true, (10177/62500)⟩, ⟨136, true, (171067/1000000)⟩, ⟨478, true, (76911/500000)⟩, ⟨139, true, (100673/1000000)⟩, ⟨13, true, (57381/500000)⟩, ⟨479, true, (4329/40000)⟩, ⟨346, true, (111469/1000000)⟩, ⟨234, true, (108493/1000000)⟩, ⟨235, true, (112429/1000000)⟩, ⟨29, true, (110741/1000000)⟩, ⟨239, true, (110949/1000000)⟩, ⟨569, true, (12677/40000)⟩, ⟨489, true, (354907/1000000)⟩, ⟨378, true, (316183/1000000)⟩, ⟨347, true, (38611/125000)⟩, ⟨89, true, (180187/500000)⟩, ⟨14, true, (166127/500000)⟩, ⟨24, true, (66483/200000)⟩, ⟨137, true, (8559/40000)⟩, ⟨27, true, (30977/200000)⟩, ⟨56, true, (28949/100000)⟩, ⟨127, true, (224859/1000000)⟩, ⟨269, true, (11203/50000)⟩, ⟨26, true, (29283/200000)⟩, ⟨247, false, (17439/31250)⟩, ⟨568, true, (29087/250000)⟩, ⟨467, true, (52211/500000)⟩, ⟨149, true, (24537/250000)⟩, ⟨129, true, (24459/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (610669/1255000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (105104220669/156875000000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 30, 31, 34, 35, 37, 42, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 25, [12, 52, 62, 58, 15, 31, 40], ⟨267, true, (104069/1000000)⟩⟩, ⟨.polynomial 26, [62, 53, 33, 59, 9, 32, 41], ⟨167, true, (101613/1000000)⟩⟩, ⟨.polynomial 65, [27, 52, 56, 22, 71, 53, 37], ⟨67, true, (9889/100000)⟩⟩, ⟨.polynomial 59, [14, 53, 61, 20, 22, 54, 40], ⟨467, true, (26123/250000)⟩⟩, ⟨.polynomial 31, [1, 70, 57], ⟨78, true, (28489/100000)⟩⟩, ⟨.polynomial 33, [68, 4, 1], ⟨247, true, (301561/1000000)⟩⟩, ⟨.polynomial 34, [5, 10, 59], ⟨278, true, (9571/31250)⟩⟩, ⟨.polynomial 35, [18, 65, 3], ⟨347, true, (308961/1000000)⟩⟩]
def state61 : List Endpoint := [⟨347, true, (308961/1000000)⟩, ⟨278, true, (9571/31250)⟩, ⟨247, true, (301561/1000000)⟩, ⟨78, true, (28489/100000)⟩, ⟨467, true, (26123/250000)⟩, ⟨67, true, (9889/100000)⟩, ⟨167, true, (101613/1000000)⟩, ⟨267, true, (104069/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 36, [48, 8, 18], ⟨347, false, (545637/1000000)⟩⟩, ⟨.polynomial 38, [5, 19, 61], ⟨469, true, (305717/1000000)⟩⟩, ⟨.polynomial 39, [22], ⟨123, true, (108493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [60, 74, 82, 39, 59, 57], ⟨56, false, (296377/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [0, 66, 9, 81, 80, 42], ⟨578, true, (127139/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 43, 79, 38, 87, 26, 78], ⟨236, true, (95061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [59, 1, 9, 83, 61, 53], ⟨378, false, (483439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [59, 71, 41, 9, 30, 55, 23], ⟨379, false, (409113/1000000)⟩⟩]
def state62 : List Endpoint := [⟨379, false, (409113/1000000)⟩, ⟨378, false, (483439/1000000)⟩, ⟨236, true, (95061/1000000)⟩, ⟨578, true, (127139/1000000)⟩, ⟨56, false, (296377/500000)⟩, ⟨123, true, (108493/1000000)⟩, ⟨469, true, (305717/1000000)⟩, ⟨347, false, (545637/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [45, 12, 15, 79, 81, 76, 34], ⟨368, true, (130193/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [60, 7, 44, 80, 29, 76], ⟨346, true, (55739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [61, 8, 45, 81, 62, 50], ⟨146, false, (549021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [60, 75, 42, 11, 31, 63], ⟨247, false, (69751/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [61, 76, 43, 12, 79, 52], ⟨479, true, (108233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [12, 17, 79, 3, 95, 43, 45], ⟨26, true, (2929/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [13, 18, 80, 4, 37, 84, 23], ⟨269, true, (224079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [63, 13, 28, 5, 63], ⟨469, false, (11083/20000)⟩⟩]
def state63 : List Endpoint := [⟨469, false, (11083/20000)⟩, ⟨269, true, (224079/1000000)⟩, ⟨26, true, (2929/20000)⟩, ⟨479, true, (108233/1000000)⟩, ⟨247, false, (69751/125000)⟩, ⟨146, false, (549021/1000000)⟩, ⟨346, true, (55739/500000)⟩, ⟨368, true, (130193/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 3, 24, 16, 33, 45, 91], ⟨17, true, (29253/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [10, 78, 8, 83, 28, 27, 45], ⟨69, true, (43601/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 24, 22, 82, 83, 81, 42], ⟨579, true, (130931/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 79, 6, 23, 88, 33, 35], ⟨137, true, (53499/250000)⟩⟩, ⟨.polynomial 41, [6, 99, 91], ⟨24, true, (6649/20000)⟩⟩, ⟨.polynomial 42, [99, 4, 85], ⟨14, true, (66453/200000)⟩⟩, ⟨.polynomial 43, [96, 4, 81], ⟨89, true, (90101/250000)⟩⟩, ⟨.polynomial 45, [35, 8, 82], ⟨289, true, (213141/500000)⟩⟩]
def state64 : List Endpoint := [⟨289, true, (213141/500000)⟩, ⟨89, true, (90101/250000)⟩, ⟨14, true, (66453/200000)⟩, ⟨24, true, (6649/20000)⟩, ⟨137, true, (53499/250000)⟩, ⟨579, true, (130931/1000000)⟩, ⟨69, true, (43601/250000)⟩, ⟨17, true, (29253/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨289, true, (213141/500000)⟩, ⟨89, true, (90101/250000)⟩, ⟨14, true, (66453/200000)⟩, ⟨24, true, (6649/20000)⟩, ⟨137, true, (53499/250000)⟩, ⟨579, true, (130931/1000000)⟩, ⟨269, true, (224079/1000000)⟩, ⟨479, true, (108233/1000000)⟩, ⟨247, false, (69751/125000)⟩, ⟨346, true, (55739/500000)⟩, ⟨368, true, (130193/1000000)⟩, ⟨379, false, (409113/1000000)⟩, ⟨378, false, (483439/1000000)⟩, ⟨236, true, (95061/1000000)⟩, ⟨123, true, (108493/1000000)⟩, ⟨278, true, (9571/31250)⟩, ⟨78, true, (28489/100000)⟩, ⟨467, true, (26123/250000)⟩, ⟨167, true, (101613/1000000)⟩, ⟨379, true, (87299/500000)⟩, ⟨369, true, (10177/62500)⟩, ⟨478, true, (76911/500000)⟩, ⟨139, true, (100673/1000000)⟩, ⟨234, true, (108493/1000000)⟩, ⟨29, true, (110741/1000000)⟩, ⟨56, true, (28949/100000)⟩, ⟨568, true, (29087/250000)⟩, ⟨149, true, (24537/250000)⟩, ⟨129, true, (24459/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 9, 11, 12, 14, 15, 16, 17, 18, 21, 25, 27, 28, 30, 32, 37, 39, 40, 44, 46, 57, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [9, 50, 17], ⟨347, true, (30897/100000)⟩⟩, ⟨.polynomial 47, [51, 11, 46], ⟨378, true, (316193/1000000)⟩⟩, ⟨.polynomial 48, [12, 22, 45], ⟨389, true, (15441/40000)⟩⟩, ⟨.polynomial 49, [20, 10, 47], ⟨469, true, (12229/40000)⟩⟩, ⟨.polynomial 50, [25, 11, 46], ⟨489, true, (71011/200000)⟩⟩, ⟨.polynomial 51, [51, 10, 49], ⟨569, true, (316931/1000000)⟩⟩, ⟨.polynomial 3, [71, 60, 30, 29, 47], ⟨239, true, (110951/1000000)⟩⟩, ⟨.polynomial 4, [10, 35, 71, 61, 45], ⟨29, true, (22149/200000)⟩⟩]
def state65 : List Endpoint := [⟨29, true, (22149/200000)⟩, ⟨239, true, (110951/1000000)⟩, ⟨569, true, (316931/1000000)⟩, ⟨489, true, (71011/200000)⟩, ⟨469, true, (12229/40000)⟩, ⟨389, true, (15441/40000)⟩, ⟨378, true, (316193/1000000)⟩, ⟨347, true, (30897/100000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [31, 4, 63, 59, 45], ⟨346, true, (111479/1000000)⟩⟩, ⟨.polynomial 55, [8, 36, 60, 57, 44], ⟨479, true, (54117/500000)⟩⟩, ⟨.polynomial 10, [74, 63, 12, 24, 48], ⟨13, true, (28691/250000)⟩⟩, ⟨.polynomial 14, [10, 53, 9, 1, 22], ⟨478, true, (76943/500000)⟩⟩, ⟨.polynomial 56, [30, 35, 62, 68, 16, 67, 20], ⟨136, true, (171087/1000000)⟩⟩, ⟨.polynomial 18, [63, 67, 57, 36, 32, 68, 21], ⟨369, true, (81423/500000)⟩⟩, ⟨.polynomial 57, [66, 20, 9, 27, 11, 69, 48], ⟨268, true, (27307/250000)⟩⟩, ⟨.polynomial 58, [18, 37, 17, 8, 79, 66, 53], ⟨39, true, (153881/1000000)⟩⟩]
def state66 : List Endpoint := [⟨39, true, (153881/1000000)⟩, ⟨268, true, (27307/250000)⟩, ⟨369, true, (81423/500000)⟩, ⟨136, true, (171087/1000000)⟩, ⟨478, true, (76943/500000)⟩, ⟨13, true, (28691/250000)⟩, ⟨479, true, (54117/500000)⟩, ⟨346, true, (111479/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 21, [32, 43, 58, 18, 17, 64, 47], ⟨79, true, (30671/250000)⟩⟩, ⟨.polynomial 22, [32, 44, 59, 73, 17, 65, 48], ⟨279, true, (44571/250000)⟩⟩, ⟨.polynomial 23, [16, 45, 60, 71, 15, 66, 49], ⟨379, true, (34921/200000)⟩⟩, ⟨.polynomial 25, [42, 63, 73, 69, 12, 36, 53], ⟨267, true, (104079/1000000)⟩⟩, ⟨.polynomial 26, [73, 64, 47, 70, 42, 37, 54], ⟨167, true, (101621/1000000)⟩⟩, ⟨.polynomial 59, [12, 63, 71, 16, 20, 64, 53], ⟨467, true, (26131/250000)⟩⟩, ⟨.polynomial 34, [2, 7, 67], ⟨278, true, (306307/1000000)⟩⟩, ⟨.polynomial 35, [14, 73, 1], ⟨347, true, (309003/1000000)⟩⟩]
def state67 : List Endpoint := [⟨347, true, (309003/1000000)⟩, ⟨278, true, (306307/1000000)⟩, ⟨467, true, (26131/250000)⟩, ⟨167, true, (101621/1000000)⟩, ⟨267, true, (104079/1000000)⟩, ⟨379, true, (34921/200000)⟩, ⟨279, true, (44571/250000)⟩, ⟨79, true, (30671/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 36, [58, 5, 14], ⟨347, false, (545621/1000000)⟩⟩, ⟨.polynomial 60, [58, 6, 30], ⟨357, false, (447453/1000000)⟩⟩, ⟨.polynomial 38, [4, 16, 70], ⟨469, true, (152879/500000)⟩⟩, ⟨.polynomial 62, [25, 1], ⟨358, true, (44473/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [36, 6, 8, 83, 85, 80, 26], ⟨368, true, (65099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [66, 2, 35, 84, 52, 80], ⟨346, true, (111483/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 3, 36, 85, 68, 57], ⟨146, false, (274501/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [66, 79, 35, 7, 54, 69], ⟨247, false, (557987/1000000)⟩⟩]
def state68 : List Endpoint := [⟨247, false, (557987/1000000)⟩, ⟨146, false, (274501/500000)⟩, ⟨346, true, (111483/1000000)⟩, ⟨368, true, (65099/500000)⟩, ⟨358, true, (44473/250000)⟩, ⟨469, true, (152879/500000)⟩, ⟨357, false, (447453/1000000)⟩, ⟨347, false, (545621/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨247, false, (557987/1000000)⟩, ⟨146, false, (274501/500000)⟩, ⟨346, true, (111483/1000000)⟩, ⟨368, true, (65099/500000)⟩, ⟨358, true, (44473/250000)⟩, ⟨469, true, (152879/500000)⟩, ⟨347, false, (545621/1000000)⟩, ⟨347, true, (309003/1000000)⟩, ⟨278, true, (306307/1000000)⟩, ⟨467, true, (26131/250000)⟩, ⟨167, true, (101621/1000000)⟩, ⟨379, true, (34921/200000)⟩, ⟨279, true, (44571/250000)⟩, ⟨79, true, (30671/250000)⟩, ⟨39, true, (153881/1000000)⟩, ⟨268, true, (27307/250000)⟩, ⟨369, true, (81423/500000)⟩, ⟨136, true, (171087/1000000)⟩, ⟨478, true, (76943/500000)⟩, ⟨13, true, (28691/250000)⟩, ⟨29, true, (22149/200000)⟩, ⟨239, true, (110951/1000000)⟩, ⟨569, true, (316931/1000000)⟩, ⟨89, true, (90101/250000)⟩, ⟨14, true, (66453/200000)⟩, ⟨137, true, (53499/250000)⟩, ⟨378, false, (483439/1000000)⟩, ⟨139, true, (100673/1000000)⟩, ⟨234, true, (108493/1000000)⟩, ⟨56, true, (28949/100000)⟩, ⟨568, true, (29087/250000)⟩, ⟨149, true, (24537/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨589, false, (44013593341/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (69/100)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (644331/1255000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 33, 34, 36, 44, 54, 55, 57, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [37, 50, 25, 7, 53, 31], ⟨479, true, (54119/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [7, 10, 53, 3, 22, 56, 13], ⟨269, true, (28011/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [38, 7, 18, 4, 38], ⟨469, false, (554131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [39, 2, 14, 10, 22, 27, 63], ⟨17, true, (14627/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,9, true⟩, [30, 51, 7, 56, 18, 17, 27], ⟨69, true, (10901/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 15, 14, 55, 56, 54, 27], ⟨579, true, (130933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 52, 5, 15, 60, 23, 33], ⟨137, true, (42801/200000)⟩⟩, ⟨.polynomial 42, [70, 3, 57], ⟨14, true, (33227/100000)⟩⟩]
def state69 : List Endpoint := [⟨14, true, (33227/100000)⟩, ⟨137, true, (42801/200000)⟩, ⟨579, true, (130933/1000000)⟩, ⟨69, true, (10901/62500)⟩, ⟨17, true, (14627/100000)⟩, ⟨469, false, (554131/1000000)⟩, ⟨269, true, (28011/125000)⟩, ⟨479, true, (54119/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 43, [67, 3, 53], ⟨89, true, (11263/31250)⟩⟩, ⟨.polynomial 45, [24, 7, 54], ⟨289, true, (106579/250000)⟩⟩, ⟨.polynomial 46, [12, 62, 19], ⟨347, true, (309007/1000000)⟩⟩, ⟨.polynomial 47, [63, 14, 58], ⟨378, true, (158099/500000)⟩⟩, ⟨.polynomial 48, [15, 28, 57], ⟨389, true, (96511/250000)⟩⟩, ⟨.polynomial 50, [31, 12, 57], ⟨489, true, (88781/250000)⟩⟩, ⟨.polynomial 51, [62, 8, 60], ⟨569, true, (316933/1000000)⟩⟩, ⟨.polynomial 3, [80, 70, 35, 43, 58], ⟨239, true, (13869/125000)⟩⟩]
def state70 : List Endpoint := [⟨239, true, (13869/125000)⟩, ⟨569, true, (316933/1000000)⟩, ⟨489, true, (88781/250000)⟩, ⟨389, true, (96511/250000)⟩, ⟨378, true, (158099/500000)⟩, ⟨347, true, (309007/1000000)⟩, ⟨289, true, (106579/250000)⟩, ⟨89, true, (11263/31250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 63, [81, 20, 80, 74, 58], ⟨235, true, (56217/500000)⟩⟩, ⟨.polynomial 18, [69, 72, 63, 45, 28, 73, 17], ⟨369, true, (162853/1000000)⟩⟩, ⟨.polynomial 22, [26, 49, 62, 75, 8, 68, 52], ⟨279, true, (178293/1000000)⟩⟩, ⟨.polynomial 23, [7, 50, 63, 73, 6, 69, 53], ⟨379, true, (10913/62500)⟩⟩, ⟨.polynomial 26, [74, 66, 51, 72, 47, 29, 56], ⟨167, true, (813/8000)⟩⟩, ⟨.polynomial 65, [50, 65, 69, 12, 83, 66, 54], ⟨67, true, (19779/200000)⟩⟩, ⟨.polynomial 59, [24, 66, 74, 8, 11, 67, 57], ⟨467, true, (104539/1000000)⟩⟩, ⟨.polynomial 31, [1, 82, 70], ⟨78, true, (56979/200000)⟩⟩]
def state71 : List Endpoint := [⟨78, true, (56979/200000)⟩, ⟨467, true, (104539/1000000)⟩, ⟨67, true, (19779/200000)⟩, ⟨167, true, (813/8000)⟩, ⟨379, true, (10913/62500)⟩, ⟨279, true, (178293/1000000)⟩, ⟨369, true, (162853/1000000)⟩, ⟨235, true, (56217/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨78, true, (56979/200000)⟩, ⟨467, true, (104539/1000000)⟩, ⟨167, true, (813/8000)⟩, ⟨379, true, (10913/62500)⟩, ⟨279, true, (178293/1000000)⟩, ⟨369, true, (162853/1000000)⟩, ⟨235, true, (56217/500000)⟩, ⟨239, true, (13869/125000)⟩, ⟨569, true, (316933/1000000)⟩, ⟨378, true, (158099/500000)⟩, ⟨14, true, (33227/100000)⟩, ⟨137, true, (42801/200000)⟩, ⟨269, true, (28011/125000)⟩, ⟨479, true, (54119/500000)⟩, ⟨346, true, (111483/1000000)⟩, ⟨368, true, (65099/500000)⟩, ⟨234, true, (108493/1000000)⟩, ⟨56, true, (28949/100000)⟩, ⟨568, true, (29087/250000)⟩, ⟨149, true, (24537/250000)⟩, ⟨459, false, (17391/50000)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 22, 23, 26, 27, 52, 53, 54, 55, 56, 60, 61, 62, 63, 64, 65, 69, 70, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 87, 89] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 35, [14, 33, 1], ⟨347, true, (154511/500000)⟩⟩, ⟨.polynomial 66, [16, 6, 28], ⟨389, true, (386051/1000000)⟩⟩, ⟨.polynomial 67, [33, 3, 4], ⟨146, true, (74791/250000)⟩⟩, ⟨.polynomial 38, [4, 16, 31], ⟨469, true, (305777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [30, 22, 42, 21, 46, 10, 41], ⟨236, true, (47531/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [29, 1, 17, 41, 21, 39], ⟨346, true, (22297/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [30, 2, 18, 42, 31, 25], ⟨146, false, (548993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, true⟩, [31, 3, 19, 43, 30, 27], ⟨569, false, (284753/500000)⟩⟩]
def state72 : List Endpoint := [⟨569, false, (284753/500000)⟩, ⟨146, false, (548993/1000000)⟩, ⟨346, true, (22297/200000)⟩, ⟨236, true, (47531/500000)⟩, ⟨469, true, (305777/1000000)⟩, ⟨146, true, (74791/250000)⟩, ⟨389, true, (386051/1000000)⟩, ⟨347, true, (154511/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [30, 39, 19, 7, 42, 27], ⟨479, true, (1353/12500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,1, true⟩, [30, 0, 12, 8, 31, 28], ⟨147, false, (328213/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 12, 11, 41, 42, 40, 18], ⟨579, true, (65467/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,3, false⟩, [3, 39, 0, 40, 17, 6, 18], ⟨237, true, (100493/1000000)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (100493/1000000)⟩, ⟨579, true, (65467/500000)⟩, ⟨147, false, (328213/1000000)⟩, ⟨479, true, (1353/12500)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-33227/100000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-386051/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-47531/500000),[])]
def factor7 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-316933/1000000),[])]
def factor8 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-22297/200000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-100493/1000000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-158099/500000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-154511/500000),[])]
def factor12 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-162853/1000000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-10913/62500),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-74791/250000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((328213/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-178293/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-56979/200000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (33227/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((33227/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (386051/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((386051/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (47531/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((47531/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (316933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((316933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (22297/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((22297/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (100493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((100493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (158099/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((158099/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (154511/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((154511/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (162853/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((162853/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (10913/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((10913/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (74791/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((74791/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, false, (328213/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((328213/1000000):ℚ):ℝ) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (178293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((178293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (56979/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((56979/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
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

def terminalBox : Box := [((31/251),(133961/250000)), ((31/251),(31657/55000)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((43089/100000),(830651/1000000)), ((43301/200000),(577331/1000000)), ((150899/500000),(63433/100000)), ((209043/500000),(156699/200000)), ((803367/1000000),1), ((31/251),(230683/500000)), ((31/251),(273007/1000000)), ((711049/1000000),1)]

def box0 : Box := [((31/251),(108509/200000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((370113/1000000),(220/251)), ((31/251),(586671/1000000)), ((8717/40000),(716029/1000000)), ((4051/31250),(156699/200000)), ((11157/15625),1), ((31/251),(237107/500000)), ((31/251),(17307/62500)), ((10962/15625),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(713309/1000000)⟩, ⟨0,11,false,(237107/500000)⟩, ⟨1,0,false,(21769/40000)⟩, ⟨2,0,false,(108509/200000)⟩, ⟨3,13,true,(10962/15625)⟩, ⟨4,10,true,(11157/15625)⟩, ⟨5,3,true,(265387/500000)⟩, ⟨5,12,false,(17307/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(108509/200000)), ((31/251),(31657/55000)), ((32027/62500),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((13009/25000),(220/251)), ((16941/40000),(16687/20000)), ((63123/500000),(5791/10000)), ((35557/125000),(649939/1000000)), ((66729/500000),(156699/200000)), ((737753/1000000),1), ((31/251),(237107/500000)), ((31/251),(17307/62500)), ((10962/15625),1)]
def cutGroup1 : List Cut := [⟨6,7,true,(63123/500000)⟩, ⟨7,7,false,(5791/10000)⟩, ⟨8,6,false,(16687/20000)⟩, ⟨9,9,true,(66729/500000)⟩, ⟨10,10,true,(737753/1000000)⟩, ⟨11,8,false,(649939/1000000)⟩, ⟨12,6,true,(16941/40000)⟩, ⟨13,8,true,(35557/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(108509/200000)), ((31/251),(31657/55000)), ((13009/25000),(220/251)), ((265387/500000),(220/251)), ((13009/25000),(220/251)), ((265387/500000),(220/251)), ((16941/40000),(16687/20000)), ((194697/1000000),(577331/1000000)), ((150899/500000),(649939/1000000)), ((1021/2500),(156699/200000)), ((737753/1000000),1), ((31/251),(237107/500000)), ((31/251),(17307/62500)), ((10962/15625),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(577331/1000000)⟩, ⟨15,9,true,(195109/1000000)⟩, ⟨16,9,true,(66471/200000)⟩, ⟨17,7,true,(194697/1000000)⟩, ⟨18,8,true,(150899/500000)⟩, ⟨19,9,true,(1021/2500)⟩, ⟨20,5,true,(265387/500000)⟩, ⟨21,2,true,(13009/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(67581/125000)), ((31/251),(31657/55000)), ((13009/25000),(220/251)), ((135037/250000),(220/251)), ((265387/500000),(220/251)), ((265387/500000),(220/251)), ((16941/40000),(830651/1000000)), ((194697/1000000),(577331/1000000)), ((150899/500000),(649939/1000000)), ((1021/2500),(156699/200000)), ((793567/1000000),1), ((31/251),(467333/1000000)), ((31/251),(55159/200000)), ((175749/250000),1)]
def cutGroup3 : List Cut := [⟨22,0,false,(67581/125000)⟩, ⟨23,4,true,(265387/500000)⟩, ⟨0,11,false,(467333/1000000)⟩, ⟨5,3,true,(135037/250000)⟩, ⟨5,12,false,(55159/200000)⟩, ⟨24,13,true,(175749/250000)⟩, ⟨8,6,false,(830651/1000000)⟩, ⟨10,10,true,(793567/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(67411/125000)), ((31/251),(31657/55000)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((426101/1000000),(830651/1000000)), ((43301/200000),(577331/1000000)), ((150899/500000),(643981/1000000)), ((1021/2500),(156699/200000)), ((793567/1000000),1), ((31/251),(467333/1000000)), ((31/251),(55159/200000)), ((175749/250000),1)]
def cutGroup4 : List Cut := [⟨11,8,false,(643981/1000000)⟩, ⟨12,6,true,(426101/1000000)⟩, ⟨17,7,true,(43301/200000)⟩, ⟨20,5,true,(135037/250000)⟩, ⟨21,2,true,(265387/500000)⟩, ⟨22,0,false,(67411/125000)⟩, ⟨23,4,true,(135037/250000)⟩, ⟨25,2,true,(135037/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(67411/125000)), ((31/251),(31657/55000)), ((135037/250000),(220/251)), ((140497/250000),(220/251)), ((135037/250000),(220/251)), ((135037/250000),(220/251)), ((43089/100000),(830651/1000000)), ((43301/200000),(577331/1000000)), ((150899/500000),(63433/100000)), ((206681/500000),(156699/200000)), ((803367/1000000),1), ((31/251),(230683/500000)), ((31/251),(273007/1000000)), ((711049/1000000),1)]
def cutGroup5 : List Cut := [⟨0,11,false,(230683/500000)⟩, ⟨5,3,true,(140497/250000)⟩, ⟨5,12,false,(273007/1000000)⟩, ⟨24,13,true,(711049/1000000)⟩, ⟨10,9,true,(206681/500000)⟩, ⟨10,10,true,(803367/1000000)⟩, ⟨11,8,false,(63433/100000)⟩, ⟨12,6,true,(43089/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨20,5,true,(140497/250000)⟩, ⟨22,0,false,(133961/250000)⟩, ⟨23,4,true,(140497/250000)⟩, ⟨26,9,true,(209043/500000)⟩, ⟨25,2,true,(140497/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state73, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  exact coordinate_bounds p hbox hs hstate73


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (7,1,8) true, Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (7,9,4) false, Bracket.fact (7,8,0) false, Bracket.fact (7,2,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((307530872221/6275000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1835514815689/31375000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-64167841041/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((14733937967/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((64012421/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((6088480993/2761000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4644137001/6902500000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((174202285777/2200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6094724198141/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((36171/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2960616153539/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb16 := (Bracket.fact (8,9,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (8,9,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (7,1,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,1,8,9⟩) ht17
      (by decide : Plucker.infer ⟨7,0,1,8,9⟩ tb17 = some (Bracket.fact (7,1,8) true))
  let tb18 := (Bracket.fact (7,1,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨589, false, (43828327731/63001000000)⟩, ⟨158, false, (12952042843/15750250000)⟩, ⟨489, false, (43110001373/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨379, false, (10486074275467/25100000000000)⟩, ⟨139, false, (33718182784229/62750000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨347, false, (7566217807/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (18402400942447/31375000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9884260590741/15687500000000)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (8481243590153/12550000000000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (140497/250000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (279/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (2066270199627/12550000000000)⟩, ⟨35, true, (140497/250000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43828327731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43828327731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (12952042843/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((12952042843/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43110001373/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43110001373/63001000000))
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
    cap_seed hs (3,8,9) true (20089810882201/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((20089810882201/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (10486074275467/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((10486074275467/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (33718182784229/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((33718182784229/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (20180307632201/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((20180307632201/31375000000000))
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
    cap_seed hs (3,5,8) false (109503/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((109503/250000))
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
    cap_seed hs (3,4,7) true (7566217807/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((7566217807/12600200000))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (18402400942447/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((18402400942447/31375000000000))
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
    cap_seed hs (2,4,5) true (9884260590741/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((9884260590741/15687500000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (8481243590153/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((8481243590153/12550000000000))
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
    cap_seed hs (0,4,5) true (9884260590741/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((9884260590741/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (61748532217/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((61748532217/125000000000))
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
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (140497/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-140497/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (-1,[679, 234]), (-1,[379, 246]), (1,[369, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 7 2 4 6 9
def clause : Clause := [[(-1,[246, 379]), (-1,[469, 237]), (1,[269, 347]), (-1,[249, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (1,[359, 67]), (-1,[59, 367]), (-1,[39, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 3 4 9
def clause : Clause := [[(-1,[234, 679]), (1,[349, 267]), (-1,[249, 367]), (-1,[239, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 2 4 1 7
def clause : Clause := [[(-1,[124, 789]), (-1,[147, 289]), (1,[127, 489]), (-1,[247, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 3 4 6 7
def clause : Clause := [[(-1,[346, 789]), (1,[467, 389]), (-1,[367, 489]), (-1,[347, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(-1,[234, 469]), (-1,[246, 349]), (1,[249, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(1,[134, 479]), (-1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,3,6,8⟩
def clause : Clause := [[(-1,[37, 678]), (1,[67, 378]), (-1,[78, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 3 4 8 9
def clause : Clause := [[(-1,[348, 269]), (-1,[489, 236]), (-1,[389, 246]), (1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 6 8 0 3 5 7
def clause : Clause := [[(-1,[35, 678]), (-1,[357, 68]), (-1,[57, 368]), (1,[37, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(-1,[357, 789]), (-1,[378, 579]), (1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 61, 77, 64, 24], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [80, 59, 76, 65, 25], ⟨239, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [80, 59, 79, 60, 17], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [82, 50, 77, 65, 25], ⟨235, true, (12331/100000)⟩⟩, ⟨.polynomial 4, [66, 54, 2, 55, 8], ⟨234, true, (116203/1000000)⟩⟩, ⟨.polynomial 5, [0, 46, 65, 58, 20], ⟨346, true, (177/1600)⟩⟩, ⟨.polynomial 6, [65, 45, 64, 46, 21], ⟨479, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [76, 37, 74, 42, 8], ⟨59, true, (55019/500000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (55019/500000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨346, true, (177/1600)⟩, ⟨234, true, (116203/1000000)⟩, ⟨235, true, (12331/100000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨123, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 41, 75, 42, 27], ⟨578, true, (108303/1000000)⟩⟩, ⟨.polynomial 9, [86, 62, 81, 8, 24], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 10, [87, 49, 76, 71, 30], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [1, 50, 77, 64, 31], ⟨139, true, (98979/1000000)⟩⟩, ⟨.polynomial 12, [2, 47, 78, 61, 18], ⟨15, true, (57927/500000)⟩⟩, ⟨.polynomial 13, [65, 38, 58, 6, 18], ⟨478, true, (65527/500000)⟩⟩, ⟨.polynomial 14, [81, 42, 79, 5, 31], ⟨568, true, (113053/1000000)⟩⟩, ⟨.polynomial 15, [65, 50, 3, 57, 23], ⟨149, true, (97939/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (97939/1000000)⟩, ⟨568, true, (113053/1000000)⟩, ⟨478, true, (65527/500000)⟩, ⟨15, true, (57927/500000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨13, true, (107401/1000000)⟩, ⟨578, true, (108303/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 41, 60, 9, 18], ⟨379, true, (27283/200000)⟩⟩, ⟨.polynomial 17, [63, 75, 44, 12, 0, 77, 31], ⟨369, true, (30019/200000)⟩⟩, ⟨.polynomial 18, [78, 1, 55, 81, 76, 64, 29], ⟨269, true, (8591/50000)⟩⟩, ⟨.polynomial 19, [74, 3, 44, 80, 73, 59, 22], ⟨279, true, (156461/1000000)⟩⟩, ⟨.polynomial 20, [65, 4, 45, 73, 64, 60, 23], ⟨379, true, (156461/1000000)⟩⟩, ⟨.polynomial 21, [95, 48, 13, 67, 94, 55, 29], ⟨67, true, (20667/200000)⟩⟩, ⟨.polynomial 22, [17, 49, 80, 68, 20, 60, 32], ⟨267, true, (103623/1000000)⟩⟩, ⟨.polynomial 23, [76, 50, 7, 69, 11, 61, 33], ⟨167, true, (20151/200000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (20151/200000)⟩, ⟨267, true, (103623/1000000)⟩, ⟨67, true, (20667/200000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨279, true, (156461/1000000)⟩, ⟨269, true, (8591/50000)⟩, ⟨369, true, (30019/200000)⟩, ⟨379, true, (27283/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 49, 8, 69, 12, 10, 34], ⟨178, true, (1992/15625)⟩⟩, ⟨.polynomial 25, [86, 50, 65, 79, 84, 54, 27], ⟨127, true, (170159/1000000)⟩⟩, ⟨.polynomial 26, [79, 51, 66, 70, 78, 55, 28], ⟨137, true, (170159/1000000)⟩⟩, ⟨.polynomial 27, [21, 52, 73, 63, 79, 53, 31], ⟨467, true, (12139/125000)⟩⟩, ⟨.polynomial 28, [96, 6, 62], ⟨56, true, (57867/200000)⟩⟩, ⟨.polynomial 29, [7, 94, 57], ⟨78, true, (57867/200000)⟩⟩, ⟨.polynomial 30, [90, 7, 2], ⟨247, true, (58747/200000)⟩⟩, ⟨.polynomial 31, [8, 87, 59], ⟨278, true, (289623/1000000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (289623/1000000)⟩, ⟨247, true, (58747/200000)⟩, ⟨78, true, (57867/200000)⟩, ⟨56, true, (57867/200000)⟩, ⟨467, true, (12139/125000)⟩, ⟨137, true, (170159/1000000)⟩, ⟨127, true, (170159/1000000)⟩, ⟨178, true, (1992/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨278, true, (289623/1000000)⟩, ⟨247, true, (58747/200000)⟩, ⟨78, true, (57867/200000)⟩, ⟨56, true, (57867/200000)⟩, ⟨467, true, (12139/125000)⟩, ⟨137, true, (170159/1000000)⟩, ⟨127, true, (170159/1000000)⟩, ⟨178, true, (1992/15625)⟩, ⟨167, true, (20151/200000)⟩, ⟨267, true, (103623/1000000)⟩, ⟨67, true, (20667/200000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨279, true, (156461/1000000)⟩, ⟨269, true, (8591/50000)⟩, ⟨369, true, (30019/200000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨568, true, (113053/1000000)⟩, ⟨478, true, (65527/500000)⟩, ⟨15, true, (57927/500000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨479, true, (103239/1000000)⟩, ⟨346, true, (177/1600)⟩, ⟨234, true, (116203/1000000)⟩, ⟨235, true, (12331/100000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨239, true, (106073/1000000)⟩, ⟨589, false, (43828327731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (9884260590741/15687500000000)⟩, ⟨78, false, (33131449/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30, 32, 35, 36, 39, 40, 41, 42, 44, 45, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 66, 67, 72, 74, 75, 77, 78, 80, 82, 83, 85, 88, 90, 92, 93, 94, 97, 98, 99, 100, 102, 103, 104, 106, 108, 109, 110, 111] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 57, 4], ⟨347, true, (300737/1000000)⟩⟩, ⟨.polynomial 33, [34, 12, 22], ⟨347, false, (562639/1000000)⟩⟩, ⟨.polynomial 34, [33, 13, 51], ⟨357, false, (62941/125000)⟩⟩, ⟨.polynomial 35, [7, 24, 50], ⟨469, true, (293351/1000000)⟩⟩, ⟨.polynomial 36, [21, 25, 49], ⟨489, true, (327293/1000000)⟩⟩, ⟨.polynomial 37, [61, 43], ⟨38, true, (49501/500000)⟩⟩, ⟨.polynomial 38, [62, 3], ⟨358, true, (70837/500000)⟩⟩, ⟨.polynomial 39, [30], ⟨123, true, (116203/1000000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (116203/1000000)⟩, ⟨358, true, (70837/500000)⟩, ⟨38, true, (49501/500000)⟩, ⟨489, true, (327293/1000000)⟩, ⟨469, true, (293351/1000000)⟩, ⟨357, false, (62941/125000)⟩, ⟨347, false, (562639/1000000)⟩, ⟨347, true, (300737/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [26], ⟨13, true, (57927/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [53, 73, 81, 84, 52, 50], ⟨56, false, (588923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [51, 65, 80, 81, 54, 47], ⟨247, false, (57931/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [1, 62, 21, 81, 80, 27], ⟨578, true, (63723/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 28, 79, 15, 90, 36, 78], ⟨236, true, (12027/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [52, 1, 15, 83, 87, 7], ⟨37, true, (196019/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [53, 2, 16, 84, 53], ⟨78, false, (656049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [54, 3, 17, 85, 57, 47], ⟨378, false, (52887/125000)⟩⟩]
def state5 : List Endpoint := [⟨378, false, (52887/125000)⟩, ⟨78, false, (656049/1000000)⟩, ⟨37, true, (196019/1000000)⟩, ⟨236, true, (12027/125000)⟩, ⟨578, true, (63723/500000)⟩, ⟨247, false, (57931/100000)⟩, ⟨56, false, (588923/1000000)⟩, ⟨13, true, (57927/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [1, 64, 83, 26, 85, 4], ⟨568, true, (58223/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [53, 70, 23, 18, 9, 51], ⟨137, false, (47743/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [54, 71, 24, 19, 81, 33], ⟨479, true, (53229/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [8, 23, 28, 83, 85, 79, 75], ⟨368, true, (122859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [55, 16, 33, 84, 43, 79], ⟨346, true, (7033/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 2, 33, 22, 97, 94, 89], ⟨17, true, (63101/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [56, 75, 27, 21, 100, 99, 98], ⟨27, true, (129109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [57, 76, 28, 22, 82, 38], ⟨479, true, (2681/25000)⟩⟩]
def state6 : List Endpoint := [⟨479, true, (2681/25000)⟩, ⟨27, true, (129109/1000000)⟩, ⟨17, true, (63101/500000)⟩, ⟨346, true, (7033/62500)⟩, ⟨368, true, (122859/1000000)⟩, ⟨479, true, (53229/500000)⟩, ⟨137, false, (47743/100000)⟩, ⟨568, true, (58223/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [22, 28, 81, 3, 102, 101, 1], ⟨26, true, (65483/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [23, 29, 82, 4, 16, 98, 3], ⟨16, true, (14489/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [24, 30, 83, 5, 18, 91, 32], ⟨126, true, (222499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [25, 31, 84, 6, 53, 90, 39], ⟨269, true, (21333/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [26, 32, 85, 7, 89, 33], ⟨136, true, (18593/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [62, 25, 43, 8, 63, 44], ⟨146, false, (23327/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [63, 26, 44, 9, 63], ⟨469, false, (139929/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,8, true⟩, [64, 7, 42, 30, 91, 26], ⟨478, true, (65911/500000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (65911/500000)⟩, ⟨469, false, (139929/250000)⟩, ⟨146, false, (23327/40000)⟩, ⟨136, true, (18593/125000)⟩, ⟨269, true, (21333/100000)⟩, ⟨126, true, (222499/1000000)⟩, ⟨16, true, (14489/100000)⟩, ⟨26, true, (65483/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (65911/500000)⟩, ⟨469, false, (139929/250000)⟩, ⟨146, false, (23327/40000)⟩, ⟨136, true, (18593/125000)⟩, ⟨269, true, (21333/100000)⟩, ⟨126, true, (222499/1000000)⟩, ⟨16, true, (14489/100000)⟩, ⟨26, true, (65483/500000)⟩, ⟨479, true, (2681/25000)⟩, ⟨346, true, (7033/62500)⟩, ⟨368, true, (122859/1000000)⟩, ⟨137, false, (47743/100000)⟩, ⟨568, true, (58223/500000)⟩, ⟨378, false, (52887/125000)⟩, ⟨78, false, (656049/1000000)⟩, ⟨37, true, (196019/1000000)⟩, ⟨236, true, (12027/125000)⟩, ⟨56, false, (588923/1000000)⟩, ⟨123, true, (116203/1000000)⟩, ⟨358, true, (70837/500000)⟩, ⟨38, true, (49501/500000)⟩, ⟨278, true, (289623/1000000)⟩, ⟨78, true, (57867/200000)⟩, ⟨467, true, (12139/125000)⟩, ⟨178, true, (1992/15625)⟩, ⟨167, true, (20151/200000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨369, true, (30019/200000)⟩, ⟨149, true, (97939/1000000)⟩, ⟨139, true, (98979/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨234, true, (116203/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨589, false, (43828327731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 32, 34, 36, 39, 40, 43, 46, 47, 51, 52, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [13, 52, 10, 58, 75, 71, 70], ⟨56, true, (5128/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [14, 53, 11, 59, 16, 23], ⟨67, true, (26671/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [15, 54, 12, 60, 22, 16], ⟨68, false, (172939/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 28, 26, 59, 60, 58, 56], ⟨579, true, (122661/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 55, 12, 27, 78, 10, 73], ⟨17, true, (66923/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 56, 13, 28, 71, 10, 35], ⟨127, true, (13773/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [7, 57, 14, 29, 68, 9, 35], ⟨137, true, (207379/1000000)⟩⟩, ⟨.polynomial 41, [14, 80, 72], ⟨24, true, (158483/500000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (158483/500000)⟩, ⟨137, true, (207379/1000000)⟩, ⟨127, true, (13773/62500)⟩, ⟨17, true, (66923/500000)⟩, ⟨579, true, (122661/1000000)⟩, ⟨68, false, (172939/500000)⟩, ⟨67, true, (26671/250000)⟩, ⟨56, true, (5128/15625)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [80, 3, 64], ⟨14, true, (159923/500000)⟩⟩, ⟨.polynomial 43, [7, 77, 61], ⟨78, true, (73171/250000)⟩⟩, ⟨.polynomial 44, [52, 4, 66], ⟨247, false, (563127/1000000)⟩⟩, ⟨.polynomial 45, [74, 15, 61], ⟨289, true, (39933/100000)⟩⟩, ⟨.polynomial 46, [21, 70, 35], ⟨347, true, (3783/12500)⟩⟩, ⟨.polynomial 47, [52, 0, 21], ⟨379, false, (412459/1000000)⟩⟩, ⟨.polynomial 48, [72, 24, 66], ⟨378, true, (308859/1000000)⟩⟩, ⟨.polynomial 49, [25, 42, 65], ⟨389, true, (182977/500000)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (182977/500000)⟩, ⟨378, true, (308859/1000000)⟩, ⟨379, false, (412459/1000000)⟩, ⟨347, true, (3783/12500)⟩, ⟨289, true, (39933/100000)⟩, ⟨247, false, (563127/1000000)⟩, ⟨78, true, (73171/250000)⟩, ⟨14, true, (159923/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [39, 24, 67], ⟨469, true, (37169/125000)⟩⟩, ⟨.polynomial 51, [17, 25, 66], ⟨489, true, (166031/500000)⟩⟩, ⟨.polynomial 52, [72, 14, 69], ⟨569, true, (308661/1000000)⟩⟩, ⟨.polynomial 53, [94, 9, 39, 90, 62], ⟨37, true, (99083/500000)⟩⟩, ⟨.polynomial 1, [97, 84, 52, 51, 68], ⟨239, true, (4437/40000)⟩⟩, ⟨.polynomial 2, [13, 51, 97, 85, 63], ⟨29, true, (54393/500000)⟩⟩, ⟨.polynomial 3, [99, 41, 97, 89, 68], ⟨235, true, (132473/1000000)⟩⟩, ⟨.polynomial 54, [41, 84, 90, 85, 59], ⟨234, true, (117147/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (117147/1000000)⟩, ⟨235, true, (132473/1000000)⟩, ⟨29, true, (54393/500000)⟩, ⟨239, true, (4437/40000)⟩, ⟨37, true, (99083/500000)⟩, ⟨569, true, (308661/1000000)⟩, ⟨489, true, (166031/500000)⟩, ⟨469, true, (37169/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [0, 7, 89, 84, 65], ⟨346, true, (56689/500000)⟩⟩, ⟨.polynomial 56, [12, 53, 85, 81, 65], ⟨479, true, (107453/1000000)⟩⟩, ⟨.polynomial 8, [97, 38, 96, 80, 43], ⟨578, true, (127981/1000000)⟩⟩, ⟨.polynomial 9, [103, 89, 18, 45, 69], ⟨13, true, (2901/25000)⟩⟩, ⟨.polynomial 10, [104, 56, 97, 94, 72], ⟨129, true, (9781/100000)⟩⟩, ⟨.polynomial 11, [1, 57, 98, 91, 73], ⟨139, true, (100807/1000000)⟩⟩, ⟨.polynomial 57, [10, 82, 20, 88, 43], ⟨67, true, (26973/250000)⟩⟩, ⟨.polynomial 58, [18, 55, 16, 87, 42], ⟨478, true, (140977/1000000)⟩⟩]
def state11 : List Endpoint := [⟨478, true, (140977/1000000)⟩, ⟨67, true, (26973/250000)⟩, ⟨139, true, (100807/1000000)⟩, ⟨129, true, (9781/100000)⟩, ⟨13, true, (2901/25000)⟩, ⟨578, true, (127981/1000000)⟩, ⟨479, true, (107453/1000000)⟩, ⟨346, true, (56689/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨478, true, (140977/1000000)⟩, ⟨67, true, (26973/250000)⟩, ⟨139, true, (100807/1000000)⟩, ⟨129, true, (9781/100000)⟩, ⟨578, true, (127981/1000000)⟩, ⟨479, true, (107453/1000000)⟩, ⟨346, true, (56689/500000)⟩, ⟨234, true, (117147/1000000)⟩, ⟨235, true, (132473/1000000)⟩, ⟨29, true, (54393/500000)⟩, ⟨239, true, (4437/40000)⟩, ⟨569, true, (308661/1000000)⟩, ⟨489, true, (166031/500000)⟩, ⟨389, true, (182977/500000)⟩, ⟨378, true, (308859/1000000)⟩, ⟨379, false, (412459/1000000)⟩, ⟨347, true, (3783/12500)⟩, ⟨289, true, (39933/100000)⟩, ⟨247, false, (563127/1000000)⟩, ⟨14, true, (159923/500000)⟩, ⟨24, true, (158483/500000)⟩, ⟨137, true, (207379/1000000)⟩, ⟨127, true, (13773/62500)⟩, ⟨579, true, (122661/1000000)⟩, ⟨68, false, (172939/500000)⟩, ⟨56, true, (5128/15625)⟩, ⟨269, true, (21333/100000)⟩, ⟨26, true, (65483/500000)⟩, ⟨378, false, (52887/125000)⟩, ⟨78, false, (656049/1000000)⟩, ⟨236, true, (12027/125000)⟩, ⟨278, true, (289623/1000000)⟩, ⟨167, true, (20151/200000)⟩, ⟨379, true, (156461/1000000)⟩, ⟨589, false, (43828327731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 31, 36, 39, 45, 46, 48, 53, 57, 58, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [16, 53, 58, 0, 28], ⟨467, true, (9751/100000)⟩⟩, ⟨.polynomial 13, [17, 51, 15, 6, 16], ⟨478, true, (148701/1000000)⟩⟩, ⟨.polynomial 14, [71, 55, 69, 6, 31], ⟨568, true, (58261/500000)⟩⟩, ⟨.polynomial 15, [63, 58, 5, 60, 41], ⟨149, true, (24541/250000)⟩⟩, ⟨.polynomial 60, [36, 11, 62, 69, 25, 68, 22], ⟨136, true, (84911/500000)⟩⟩, ⟨.polynomial 17, [63, 68, 57, 12, 38, 69, 23], ⟨369, true, (159799/1000000)⟩⟩, ⟨.polynomial 61, [67, 32, 18, 36, 19, 70, 46], ⟨268, true, (26091/250000)⟩⟩, ⟨.polynomial 19, [38, 3, 57, 72, 24, 63, 42], ⟨279, true, (172791/1000000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (172791/1000000)⟩, ⟨268, true, (26091/250000)⟩, ⟨369, true, (159799/1000000)⟩, ⟨136, true, (84911/500000)⟩, ⟨149, true, (24541/250000)⟩, ⟨568, true, (58261/500000)⟩, ⟨478, true, (148701/1000000)⟩, ⟨467, true, (9751/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [22, 4, 58, 70, 21, 64, 43], ⟨379, true, (171177/1000000)⟩⟩, ⟨.polynomial 22, [16, 61, 72, 67, 19, 8, 49], ⟨267, true, (104887/1000000)⟩⟩, ⟨.polynomial 23, [72, 62, 6, 68, 12, 9, 50], ⟨167, true, (5077/50000)⟩⟩, ⟨.polynomial 27, [17, 61, 69, 23, 27, 62, 47], ⟨467, true, (27163/250000)⟩⟩, ⟨.polynomial 62, [82, 56, 16], ⟨78, false, (327757/500000)⟩⟩, ⟨.polynomial 29, [14, 80, 66], ⟨78, true, (73473/250000)⟩⟩, ⟨.polynomial 30, [78, 4, 2], ⟨247, true, (306539/1000000)⟩⟩, ⟨.polynomial 31, [5, 8, 68], ⟨278, true, (302251/1000000)⟩⟩]
def state13 : List Endpoint := [⟨278, true, (302251/1000000)⟩, ⟨247, true, (306539/1000000)⟩, ⟨78, true, (73473/250000)⟩, ⟨78, false, (327757/500000)⟩, ⟨467, true, (27163/250000)⟩, ⟨167, true, (5077/50000)⟩, ⟨267, true, (104887/1000000)⟩, ⟨379, true, (171177/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [22, 74, 4], ⟨347, true, (31503/100000)⟩⟩, ⟨.polynomial 33, [57, 8, 22], ⟨347, false, (543709/1000000)⟩⟩, ⟨.polynomial 34, [56, 9, 41], ⟨357, false, (459151/1000000)⟩⟩, ⟨.polynomial 35, [7, 24, 71], ⟨469, true, (61821/200000)⟩⟩, ⟨.polynomial 37, [34, 7], ⟨38, true, (110949/1000000)⟩⟩, ⟨.polynomial 63, [40, 67], ⟨15, true, (2457/20000)⟩⟩, ⟨.polynomial 38, [36, 3], ⟨358, true, (85117/500000)⟩⟩, ⟨.polynomial 39, [30], ⟨123, true, (117147/1000000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (117147/1000000)⟩, ⟨358, true, (85117/500000)⟩, ⟨15, true, (2457/20000)⟩, ⟨38, true, (110949/1000000)⟩, ⟨469, true, (61821/200000)⟩, ⟨357, false, (459151/1000000)⟩, ⟨347, false, (543709/1000000)⟩, ⟨347, true, (31503/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [2], ⟨13, true, (2457/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [74, 89, 97, 52, 73, 71], ⟨56, false, (292813/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [0, 80, 27, 96, 70, 50], ⟨78, false, (653039/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [1, 81, 28, 97, 96, 24], ⟨578, true, (64357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 25, 95, 53, 103, 36, 94], ⟨236, true, (24297/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [73, 1, 15, 99, 102, 8], ⟨37, true, (200209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [74, 2, 16, 100, 77, 69], ⟨378, false, (84561/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [4, 84, 98, 32, 100, 3], ⟨568, true, (117163/1000000)⟩⟩]
def state15 : List Endpoint := [⟨568, true, (117163/1000000)⟩, ⟨378, false, (84561/200000)⟩, ⟨37, true, (200209/1000000)⟩, ⟨236, true, (24297/250000)⟩, ⟨578, true, (64357/500000)⟩, ⟨78, false, (653039/1000000)⟩, ⟨56, false, (292813/500000)⟩, ⟨13, true, (2457/20000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [75, 88, 54, 17, 95, 28], ⟨479, true, (107967/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [51, 21, 23, 97, 99, 94, 47], ⟨368, true, (16081/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [76, 14, 60, 98, 41, 94], ⟨346, true, (114949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [77, 15, 61, 99, 78, 31], ⟨146, false, (559749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [78, 3, 28, 21, 110, 55, 104], ⟨17, true, (3443/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [78, 93, 58, 20, 112, 57, 111], ⟨27, true, (14599/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [79, 94, 59, 21, 98, 34], ⟨479, true, (54459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [21, 27, 97, 4, 114, 59, 1], ⟨26, true, (142511/1000000)⟩⟩]
def state16 : List Endpoint := [⟨26, true, (142511/1000000)⟩, ⟨479, true, (54459/500000)⟩, ⟨27, true, (14599/100000)⟩, ⟨17, true, (3443/25000)⟩, ⟨146, false, (559749/1000000)⟩, ⟨346, true, (114949/1000000)⟩, ⟨368, true, (16081/125000)⟩, ⟨479, true, (107967/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨26, true, (142511/1000000)⟩, ⟨479, true, (54459/500000)⟩, ⟨17, true, (3443/25000)⟩, ⟨146, false, (559749/1000000)⟩, ⟨346, true, (114949/1000000)⟩, ⟨368, true, (16081/125000)⟩, ⟨568, true, (117163/1000000)⟩, ⟨378, false, (84561/200000)⟩, ⟨37, true, (200209/1000000)⟩, ⟨236, true, (24297/250000)⟩, ⟨578, true, (64357/500000)⟩, ⟨78, false, (653039/1000000)⟩, ⟨56, false, (292813/500000)⟩, ⟨13, true, (2457/20000)⟩, ⟨123, true, (117147/1000000)⟩, ⟨358, true, (85117/500000)⟩, ⟨38, true, (110949/1000000)⟩, ⟨469, true, (61821/200000)⟩, ⟨347, false, (543709/1000000)⟩, ⟨278, true, (302251/1000000)⟩, ⟨78, true, (73473/250000)⟩, ⟨467, true, (27163/250000)⟩, ⟨167, true, (5077/50000)⟩, ⟨379, true, (171177/1000000)⟩, ⟨279, true, (172791/1000000)⟩, ⟨268, true, (26091/250000)⟩, ⟨369, true, (159799/1000000)⟩, ⟨136, true, (84911/500000)⟩, ⟨149, true, (24541/250000)⟩, ⟨478, true, (148701/1000000)⟩, ⟨139, true, (100807/1000000)⟩, ⟨129, true, (9781/100000)⟩, ⟨234, true, (117147/1000000)⟩, ⟨29, true, (54393/500000)⟩, ⟨239, true, (4437/40000)⟩, ⟨569, true, (308661/1000000)⟩, ⟨14, true, (159923/500000)⟩, ⟨24, true, (158483/500000)⟩, ⟨127, true, (13773/62500)⟩, ⟨589, false, (43828327731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 28, 29, 31, 32, 33, 34, 35, 36, 38, 42, 43, 47, 49, 50, 51, 59, 60, 62, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 21, 63, 4, 13, 36, 2], ⟨16, true, (159689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 22, 64, 5, 15, 71, 39], ⟨126, true, (118819/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [20, 23, 65, 6, 36, 70, 26], ⟨269, true, (223737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [48, 20, 29, 7, 48], ⟨469, false, (547591/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [11, 62, 9, 67, 82, 79, 78], ⟨56, true, (164177/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [12, 63, 10, 68, 13, 25], ⟨67, true, (54341/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [13, 64, 11, 69, 22, 17], ⟨68, false, (341351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 29, 28, 68, 69, 67, 42], ⟨579, true, (128831/1000000)⟩⟩]
def state17 : List Endpoint := [⟨579, true, (128831/1000000)⟩, ⟨68, false, (341351/1000000)⟩, ⟨67, true, (54341/500000)⟩, ⟨56, true, (164177/500000)⟩, ⟨469, false, (547591/1000000)⟩, ⟨269, true, (223737/1000000)⟩, ⟨126, true, (118819/500000)⟩, ⟨16, true, (159689/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [4, 65, 9, 29, 45, 8, 41], ⟨27, true, (3017/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 66, 10, 30, 45, 8, 82], ⟨17, true, (144791/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [6, 67, 11, 31, 80, 8, 41], ⟨127, true, (56719/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [7, 68, 12, 32, 78, 38, 41], ⟨137, true, (215279/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 5,8, false⟩, [51, 67, 4, 22, 51], ⟨578, false, (236923/500000)⟩⟩, ⟨.polynomial 41, [13, 90, 82], ⟨24, true, (328511/1000000)⟩⟩, ⟨.polynomial 42, [90, 4, 75], ⟨14, true, (330791/1000000)⟩⟩, ⟨.polynomial 43, [9, 87, 73], ⟨78, true, (147341/500000)⟩⟩]
def state18 : List Endpoint := [⟨78, true, (147341/500000)⟩, ⟨14, true, (330791/1000000)⟩, ⟨24, true, (328511/1000000)⟩, ⟨578, false, (236923/500000)⟩, ⟨137, true, (215279/1000000)⟩, ⟨127, true, (56719/250000)⟩, ⟨17, true, (144791/1000000)⟩, ⟨27, true, (3017/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 64, [64, 85, 14], ⟨146, false, (545857/1000000)⟩⟩, ⟨.polynomial 44, [65, 6, 78], ⟨247, false, (556619/1000000)⟩⟩, ⟨.polynomial 45, [43, 15, 74], ⟨289, true, (421101/1000000)⟩⟩, ⟨.polynomial 46, [23, 82, 40], ⟨347, true, (316601/1000000)⟩⟩, ⟨.polynomial 47, [65, 0, 21], ⟨379, false, (19841/50000)⟩⟩, ⟨.polynomial 48, [84, 26, 79], ⟨378, true, (39331/125000)⟩⟩, ⟨.polynomial 49, [27, 48, 78], ⟨389, true, (381447/1000000)⟩⟩, ⟨.polynomial 50, [44, 24, 80], ⟨469, true, (31057/100000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (31057/100000)⟩, ⟨389, true, (381447/1000000)⟩, ⟨378, true, (39331/125000)⟩, ⟨379, false, (19841/50000)⟩, ⟨347, true, (316601/1000000)⟩, ⟨289, true, (421101/1000000)⟩, ⟨247, false, (556619/1000000)⟩, ⟨146, false, (545857/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [53, 25, 79], ⟨489, true, (350619/1000000)⟩⟩, ⟨.polynomial 52, [84, 17, 82], ⟨569, true, (314831/1000000)⟩⟩, ⟨.polynomial 53, [104, 10, 42, 101, 75], ⟨37, true, (40143/200000)⟩⟩, ⟨.polynomial 1, [107, 95, 60, 59, 81], ⟨239, true, (14001/125000)⟩⟩, ⟨.polynomial 2, [14, 59, 107, 96, 76], ⟨29, true, (22059/200000)⟩⟩, ⟨.polynomial 3, [109, 44, 107, 100, 81], ⟨235, true, (2757/20000)⟩⟩, ⟨.polynomial 54, [44, 96, 101, 97, 72], ⟨234, true, (117283/1000000)⟩⟩, ⟨.polynomial 55, [0, 7, 100, 96, 78], ⟨346, true, (115193/1000000)⟩⟩]
def state20 : List Endpoint := [⟨346, true, (115193/1000000)⟩, ⟨234, true, (117283/1000000)⟩, ⟨235, true, (2757/20000)⟩, ⟨29, true, (22059/200000)⟩, ⟨239, true, (14001/125000)⟩, ⟨37, true, (40143/200000)⟩, ⟨569, true, (314831/1000000)⟩, ⟨489, true, (350619/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨346, true, (115193/1000000)⟩, ⟨234, true, (117283/1000000)⟩, ⟨235, true, (2757/20000)⟩, ⟨29, true, (22059/200000)⟩, ⟨239, true, (14001/125000)⟩, ⟨37, true, (40143/200000)⟩, ⟨569, true, (314831/1000000)⟩, ⟨489, true, (350619/1000000)⟩, ⟨389, true, (381447/1000000)⟩, ⟨378, true, (39331/125000)⟩, ⟨379, false, (19841/50000)⟩, ⟨347, true, (316601/1000000)⟩, ⟨289, true, (421101/1000000)⟩, ⟨247, false, (556619/1000000)⟩, ⟨146, false, (545857/1000000)⟩, ⟨78, true, (147341/500000)⟩, ⟨14, true, (330791/1000000)⟩, ⟨24, true, (328511/1000000)⟩, ⟨578, false, (236923/500000)⟩, ⟨137, true, (215279/1000000)⟩, ⟨127, true, (56719/250000)⟩, ⟨17, true, (144791/1000000)⟩, ⟨27, true, (3017/20000)⟩, ⟨579, true, (128831/1000000)⟩, ⟨68, false, (341351/1000000)⟩, ⟨56, true, (164177/500000)⟩, ⟨269, true, (223737/1000000)⟩, ⟨26, true, (142511/1000000)⟩, ⟨568, true, (117163/1000000)⟩, ⟨378, false, (84561/200000)⟩, ⟨236, true, (24297/250000)⟩, ⟨78, false, (653039/1000000)⟩, ⟨56, false, (292813/500000)⟩, ⟨13, true, (2457/20000)⟩, ⟨278, true, (302251/1000000)⟩, ⟨467, true, (27163/250000)⟩, ⟨167, true, (5077/50000)⟩, ⟨379, true, (171177/1000000)⟩, ⟨149, true, (24541/250000)⟩, ⟨589, false, (43828327731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 32, 38, 39, 41, 43, 44, 45, 51, 53, 54, 55, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [11, 38, 65, 61, 46], ⟨479, true, (54547/500000)⟩⟩, ⟨.polynomial 8, [76, 29, 75, 60, 33], ⟨578, true, (8051/62500)⟩⟩, ⟨.polynomial 10, [81, 40, 75, 72, 52], ⟨129, true, (48919/500000)⟩⟩, ⟨.polynomial 11, [36, 41, 76, 70, 53], ⟨139, true, (101729/1000000)⟩⟩, ⟨.polynomial 57, [9, 62, 19, 67, 33], ⟨67, true, (108967/1000000)⟩⟩, ⟨.polynomial 13, [16, 60, 14, 4, 15], ⟨478, true, (80351/500000)⟩⟩, ⟨.polynomial 14, [80, 64, 78, 4, 37], ⟨568, true, (58589/500000)⟩⟩, ⟨.polynomial 15, [72, 67, 3, 69, 50], ⟨149, true, (49139/500000)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (49139/500000)⟩, ⟨568, true, (58589/500000)⟩, ⟨478, true, (80351/500000)⟩, ⟨67, true, (108967/1000000)⟩, ⟨139, true, (101729/1000000)⟩, ⟨129, true, (48919/500000)⟩, ⟨578, true, (8051/62500)⟩, ⟨479, true, (54547/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [44, 9, 71, 78, 27, 77, 21], ⟨136, true, (173317/1000000)⟩⟩, ⟨.polynomial 17, [72, 77, 66, 10, 46, 78, 22], ⟨369, true, (164149/1000000)⟩⟩, ⟨.polynomial 61, [76, 36, 17, 40, 18, 79, 55], ⟨268, true, (109879/1000000)⟩⟩, ⟨.polynomial 19, [45, 3, 66, 81, 23, 72, 51], ⟨279, true, (44293/250000)⟩⟩, ⟨.polynomial 20, [21, 4, 67, 79, 20, 73, 52], ⟨379, true, (173893/1000000)⟩⟩, ⟨.polynomial 22, [14, 70, 81, 76, 17, 48, 58], ⟨267, true, (26637/250000)⟩⟩, ⟨.polynomial 23, [81, 71, 6, 77, 10, 49, 59], ⟨167, true, (103041/1000000)⟩⟩, ⟨.polynomial 27, [15, 70, 78, 22, 26, 71, 56], ⟨467, true, (56819/500000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (56819/500000)⟩, ⟨167, true, (103041/1000000)⟩, ⟨267, true, (26637/250000)⟩, ⟨379, true, (173893/1000000)⟩, ⟨279, true, (44293/250000)⟩, ⟨268, true, (109879/1000000)⟩, ⟨369, true, (164149/1000000)⟩, ⟨136, true, (173317/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [11, 88, 74], ⟨78, true, (294967/1000000)⟩⟩, ⟨.polynomial 31, [3, 6, 75], ⟨278, true, (309427/1000000)⟩⟩, ⟨.polynomial 32, [18, 81, 2], ⟨347, true, (321831/1000000)⟩⟩, ⟨.polynomial 33, [64, 6, 18], ⟨347, false, (67419/125000)⟩⟩, ⟨.polynomial 34, [63, 7, 43], ⟨357, false, (90053/200000)⟩⟩, ⟨.polynomial 35, [5, 20, 78], ⟨469, true, (78933/250000)⟩⟩, ⟨.polynomial 37, [31, 53], ⟨38, true, (11379/100000)⟩⟩, ⟨.polynomial 63, [39, 74], ⟨15, true, (63527/500000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (63527/500000)⟩, ⟨38, true, (11379/100000)⟩, ⟨469, true, (78933/250000)⟩, ⟨357, false, (90053/200000)⟩, ⟨347, false, (67419/125000)⟩, ⟨347, true, (321831/1000000)⟩, ⟨278, true, (309427/1000000)⟩, ⟨78, true, (294967/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 38, [33, 3], ⟨358, true, (88079/500000)⟩⟩, ⟨.polynomial 39, [26], ⟨123, true, (117283/1000000)⟩⟩, ⟨.polynomial 40, [2], ⟨13, true, (63527/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [81, 96, 104, 54, 80, 78], ⟨56, false, (584623/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [0, 87, 23, 103, 77, 52], ⟨78, false, (20373/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [1, 88, 24, 104, 103, 22], ⟨578, true, (129039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 23, 102, 55, 110, 32, 101], ⟨236, true, (48879/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,3, false⟩, [80, 1, 14, 106, 109, 8], ⟨37, true, (201199/1000000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (201199/1000000)⟩, ⟨236, true, (48879/500000)⟩, ⟨578, true, (129039/1000000)⟩, ⟨78, false, (20373/31250)⟩, ⟨56, false, (584623/1000000)⟩, ⟨13, true, (63527/500000)⟩, ⟨123, true, (117283/1000000)⟩, ⟨358, true, (88079/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [81, 2, 15, 107, 84, 76], ⟨378, false, (422737/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [4, 91, 105, 28, 107, 3], ⟨568, true, (3669/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [47, 18, 20, 103, 105, 100, 43], ⟨368, true, (8127/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [82, 13, 61, 104, 36, 100], ⟨346, true, (28971/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [82, 97, 55, 17, 101, 28], ⟨479, true, (54861/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [17, 21, 100, 1, 117, 54, 59], ⟨26, true, (73019/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 22, 101, 2, 11, 54, 59], ⟨16, true, (33199/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 23, 102, 3, 13, 109, 59], ⟨126, true, (15017/62500)⟩⟩]
def state25 : List Endpoint := [⟨126, true, (15017/62500)⟩, ⟨16, true, (33199/200000)⟩, ⟨26, true, (73019/500000)⟩, ⟨479, true, (54861/500000)⟩, ⟨346, true, (28971/250000)⟩, ⟨368, true, (8127/62500)⟩, ⟨568, true, (3669/31250)⟩, ⟨378, false, (422737/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨126, true, (15017/62500)⟩, ⟨16, true, (33199/200000)⟩, ⟨26, true, (73019/500000)⟩, ⟨479, true, (54861/500000)⟩, ⟨346, true, (28971/250000)⟩, ⟨368, true, (8127/62500)⟩, ⟨568, true, (3669/31250)⟩, ⟨378, false, (422737/1000000)⟩, ⟨37, true, (201199/1000000)⟩, ⟨236, true, (48879/500000)⟩, ⟨578, true, (129039/1000000)⟩, ⟨78, false, (20373/31250)⟩, ⟨56, false, (584623/1000000)⟩, ⟨13, true, (63527/500000)⟩, ⟨123, true, (117283/1000000)⟩, ⟨358, true, (88079/500000)⟩, ⟨38, true, (11379/100000)⟩, ⟨469, true, (78933/250000)⟩, ⟨347, false, (67419/125000)⟩, ⟨278, true, (309427/1000000)⟩, ⟨78, true, (294967/1000000)⟩, ⟨467, true, (56819/500000)⟩, ⟨167, true, (103041/1000000)⟩, ⟨379, true, (173893/1000000)⟩, ⟨279, true, (44293/250000)⟩, ⟨268, true, (109879/1000000)⟩, ⟨369, true, (164149/1000000)⟩, ⟨136, true, (173317/1000000)⟩, ⟨149, true, (49139/500000)⟩, ⟨478, true, (80351/500000)⟩, ⟨139, true, (101729/1000000)⟩, ⟨129, true, (48919/500000)⟩, ⟨234, true, (117283/1000000)⟩, ⟨29, true, (22059/200000)⟩, ⟨239, true, (14001/125000)⟩, ⟨569, true, (314831/1000000)⟩, ⟨146, false, (545857/1000000)⟩, ⟨14, true, (330791/1000000)⟩, ⟨24, true, (328511/1000000)⟩, ⟨578, false, (236923/500000)⟩, ⟨589, false, (43828327731/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36, 37, 41, 43, 44, 46, 54, 56, 57, 58, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [18, 21, 64, 4, 34, 69, 24], ⟨269, true, (226361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [47, 18, 27, 5, 47], ⟨469, false, (271153/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [9, 61, 7, 66, 81, 78, 77], ⟨56, true, (328391/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 62, 8, 67, 11, 23], ⟨67, true, (54577/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [11, 63, 9, 68, 20, 15], ⟨68, false, (170029/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 64, 10, 69, 50, 44], ⟨568, false, (361719/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [42, 28, 27, 68, 69, 67, 41], ⟨579, true, (65397/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 65, 10, 28, 45, 9, 40], ⟨27, true, (38737/250000)⟩⟩]
def state26 : List Endpoint := [⟨27, true, (38737/250000)⟩, ⟨579, true, (65397/500000)⟩, ⟨568, false, (361719/1000000)⟩, ⟨68, false, (170029/500000)⟩, ⟨67, true, (54577/500000)⟩, ⟨56, true, (328391/1000000)⟩, ⟨469, false, (271153/500000)⟩, ⟨269, true, (226361/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 66, 11, 29, 45, 9, 82], ⟨17, true, (148547/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 67, 12, 30, 80, 9, 40], ⟨127, true, (228891/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 68, 13, 31, 78, 37, 40], ⟨137, true, (217781/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 5,8, false⟩, [51, 67, 4, 21, 51], ⟨578, false, (471883/1000000)⟩⟩, ⟨.polynomial 41, [14, 90, 82], ⟨24, true, (166019/500000)⟩⟩, ⟨.polynomial 42, [90, 4, 75], ⟨14, true, (334547/1000000)⟩⟩, ⟨.polynomial 43, [10, 87, 73], ⟨78, true, (147577/500000)⟩⟩, ⟨.polynomial 64, [64, 85, 15], ⟨146, false, (543223/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, false, (543223/1000000)⟩, ⟨78, true, (147577/500000)⟩, ⟨14, true, (334547/1000000)⟩, ⟨24, true, (166019/500000)⟩, ⟨578, false, (471883/1000000)⟩, ⟨137, true, (217781/1000000)⟩, ⟨127, true, (228891/1000000)⟩, ⟨17, true, (148547/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [65, 6, 78], ⟨247, false, (138651/250000)⟩⟩, ⟨.polynomial 45, [42, 16, 74], ⟨289, true, (10731/25000)⟩⟩, ⟨.polynomial 46, [22, 82, 39], ⟨347, true, (161261/500000)⟩⟩, ⟨.polynomial 47, [65, 0, 22], ⟨379, false, (78019/200000)⟩⟩, ⟨.polynomial 48, [84, 25, 79], ⟨378, true, (4938/15625)⟩⟩, ⟨.polynomial 49, [26, 47, 78], ⟨389, true, (387181/1000000)⟩⟩, ⟨.polynomial 50, [43, 25, 80], ⟨469, true, (7909/25000)⟩⟩, ⟨.polynomial 51, [52, 26, 79], ⟨489, true, (11357/31250)⟩⟩]
def state28 : List Endpoint := [⟨489, true, (11357/31250)⟩, ⟨469, true, (7909/25000)⟩, ⟨389, true, (387181/1000000)⟩, ⟨378, true, (4938/15625)⟩, ⟨379, false, (78019/200000)⟩, ⟨347, true, (161261/500000)⟩, ⟨289, true, (10731/25000)⟩, ⟨247, false, (138651/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 52, [84, 17, 82], ⟨569, true, (158397/500000)⟩⟩, ⟨.polynomial 53, [104, 10, 41, 101, 75], ⟨37, true, (201319/1000000)⟩⟩, ⟨.polynomial 1, [107, 95, 59, 58, 81], ⟨239, true, (56143/500000)⟩⟩, ⟨.polynomial 2, [14, 58, 107, 96, 76], ⟨29, true, (1107/10000)⟩⟩, ⟨.polynomial 3, [109, 43, 107, 100, 81], ⟨235, true, (69483/500000)⟩⟩, ⟨.polynomial 54, [43, 96, 101, 97, 72], ⟨234, true, (117303/1000000)⟩⟩, ⟨.polynomial 55, [0, 7, 100, 96, 78], ⟨346, true, (4639/40000)⟩⟩, ⟨.polynomial 56, [12, 59, 97, 93, 78], ⟨479, true, (109799/1000000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (109799/1000000)⟩, ⟨346, true, (4639/40000)⟩, ⟨234, true, (117303/1000000)⟩, ⟨235, true, (69483/500000)⟩, ⟨29, true, (1107/10000)⟩, ⟨239, true, (56143/500000)⟩, ⟨37, true, (201319/1000000)⟩, ⟨569, true, (158397/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [108, 38, 107, 92, 44], ⟨578, true, (32269/250000)⟩⟩, ⟨.polynomial 10, [113, 61, 107, 104, 84], ⟨129, true, (24463/250000)⟩⟩, ⟨.polynomial 11, [47, 62, 108, 102, 85], ⟨139, true, (102297/1000000)⟩⟩, ⟨.polynomial 57, [9, 94, 20, 99, 42], ⟨67, true, (109221/1000000)⟩⟩, ⟨.polynomial 13, [17, 92, 15, 4, 16], ⟨478, true, (165843/1000000)⟩⟩, ⟨.polynomial 14, [112, 96, 110, 4, 48], ⟨568, true, (117413/1000000)⟩⟩, ⟨.polynomial 15, [104, 99, 3, 101, 82], ⟨149, true, (24587/250000)⟩⟩, ⟨.polynomial 60, [61, 9, 103, 110, 28, 109, 22], ⟨136, true, (174687/1000000)⟩⟩]
def state30 : List Endpoint := [⟨136, true, (174687/1000000)⟩, ⟨149, true, (24587/250000)⟩, ⟨568, true, (117413/1000000)⟩, ⟨478, true, (165843/1000000)⟩, ⟨67, true, (109221/1000000)⟩, ⟨139, true, (102297/1000000)⟩, ⟨129, true, (24463/250000)⟩, ⟨578, true, (32269/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨136, true, (174687/1000000)⟩, ⟨149, true, (24587/250000)⟩, ⟨568, true, (117413/1000000)⟩, ⟨478, true, (165843/1000000)⟩, ⟨67, true, (109221/1000000)⟩, ⟨139, true, (102297/1000000)⟩, ⟨129, true, (24463/250000)⟩, ⟨479, true, (109799/1000000)⟩, ⟨346, true, (4639/40000)⟩, ⟨234, true, (117303/1000000)⟩, ⟨235, true, (69483/500000)⟩, ⟨29, true, (1107/10000)⟩, ⟨239, true, (56143/500000)⟩, ⟨569, true, (158397/500000)⟩, ⟨489, true, (11357/31250)⟩, ⟨389, true, (387181/1000000)⟩, ⟨378, true, (4938/15625)⟩, ⟨347, true, (161261/500000)⟩, ⟨289, true, (10731/25000)⟩, ⟨247, false, (138651/250000)⟩, ⟨146, false, (543223/1000000)⟩, ⟨14, true, (334547/1000000)⟩, ⟨24, true, (166019/500000)⟩, ⟨578, false, (471883/1000000)⟩, ⟨137, true, (217781/1000000)⟩, ⟨127, true, (228891/1000000)⟩, ⟨17, true, (148547/1000000)⟩, ⟨27, true, (38737/250000)⟩, ⟨579, true, (65397/500000)⟩, ⟨568, false, (361719/1000000)⟩, ⟨68, false, (170029/500000)⟩, ⟨56, true, (328391/1000000)⟩, ⟨269, true, (226361/1000000)⟩, ⟨26, true, (73019/500000)⟩, ⟨368, true, (8127/62500)⟩, ⟨236, true, (48879/500000)⟩, ⟨78, false, (20373/31250)⟩, ⟨278, true, (309427/1000000)⟩, ⟨467, true, (56819/500000)⟩, ⟨379, true, (173893/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 42, 45, 49, 51, 59, 61, 63, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [63, 68, 57, 9, 39, 69, 19], ⟨369, true, (41301/250000)⟩⟩, ⟨.polynomial 61, [67, 33, 15, 36, 16, 70, 46], ⟨268, true, (112589/1000000)⟩⟩, ⟨.polynomial 19, [39, 3, 57, 72, 20, 63, 42], ⟨279, true, (179143/1000000)⟩⟩, ⟨.polynomial 20, [19, 4, 58, 70, 18, 64, 43], ⟨379, true, (174811/1000000)⟩⟩, ⟨.polynomial 22, [13, 61, 72, 67, 16, 42, 49], ⟨267, true, (26817/250000)⟩⟩, ⟨.polynomial 23, [72, 62, 6, 68, 10, 43, 50], ⟨167, true, (1621/15625)⟩⟩, ⟨.polynomial 65, [84, 64, 70, 78, 81, 40, 35], ⟨37, true, (201833/1000000)⟩⟩, ⟨.polynomial 27, [15, 62, 70, 21, 24, 63, 48], ⟨467, true, (14559/125000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (14559/125000)⟩, ⟨37, true, (201833/1000000)⟩, ⟨167, true, (1621/15625)⟩, ⟨267, true, (26817/250000)⟩, ⟨379, true, (174811/1000000)⟩, ⟨279, true, (179143/1000000)⟩, ⟨268, true, (112589/1000000)⟩, ⟨369, true, (41301/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [12, 80, 66], ⟨78, true, (295221/1000000)⟩⟩, ⟨.polynomial 31, [4, 7, 67], ⟨278, true, (312857/1000000)⟩⟩, ⟨.polynomial 32, [18, 73, 2], ⟨347, true, (325447/1000000)⟩⟩, ⟨.polynomial 33, [56, 7, 18], ⟨347, false, (537729/1000000)⟩⟩, ⟨.polynomial 34, [55, 8, 40], ⟨357, false, (55923/125000)⟩⟩, ⟨.polynomial 35, [5, 20, 70], ⟨469, true, (319271/1000000)⟩⟩, ⟨.polynomial 37, [30, 50], ⟨38, true, (114631/1000000)⟩⟩, ⟨.polynomial 63, [36, 66], ⟨15, true, (128497/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (128497/1000000)⟩, ⟨38, true, (114631/1000000)⟩, ⟨469, true, (319271/1000000)⟩, ⟨357, false, (55923/125000)⟩, ⟨347, false, (537729/1000000)⟩, ⟨347, true, (325447/1000000)⟩, ⟨278, true, (312857/1000000)⟩, ⟨78, true, (295221/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [32, 3], ⟨358, true, (177823/1000000)⟩⟩, ⟨.polynomial 39, [26], ⟨123, true, (117303/1000000)⟩⟩, ⟨.polynomial 40, [2], ⟨13, true, (128497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [73, 88, 96, 52, 72, 70], ⟨56, false, (584317/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [0, 79, 24, 95, 69, 50], ⟨78, false, (162903/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [1, 80, 25, 96, 95, 23], ⟨578, true, (16143/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 24, 94, 53, 102, 32, 93], ⟨236, true, (97877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [72, 1, 14, 98, 75, 67], ⟨378, false, (1321/3125)⟩⟩]
def state33 : List Endpoint := [⟨378, false, (1321/3125)⟩, ⟨236, true, (97877/1000000)⟩, ⟨578, true, (16143/125000)⟩, ⟨78, false, (162903/250000)⟩, ⟨56, false, (584317/1000000)⟩, ⟨13, true, (128497/1000000)⟩, ⟨123, true, (117303/1000000)⟩, ⟨358, true, (177823/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [43, 16, 19, 93, 95, 90, 40], ⟨368, true, (130399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [72, 11, 57, 94, 34, 90], ⟨346, true, (23273/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [72, 87, 50, 15, 35, 74], ⟨247, false, (553267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [73, 88, 51, 16, 92, 28], ⟨479, true, (110153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 20, 91, 2, 108, 50, 55], ⟨26, true, (147747/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [17, 21, 92, 3, 10, 50, 55], ⟨16, true, (21059/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [18, 22, 93, 4, 12, 100, 55], ⟨126, true, (24119/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [19, 23, 94, 5, 43, 99, 28], ⟨269, true, (227361/1000000)⟩⟩]
def state34 : List Endpoint := [⟨269, true, (227361/1000000)⟩, ⟨126, true, (24119/100000)⟩, ⟨16, true, (21059/125000)⟩, ⟨26, true, (147747/1000000)⟩, ⟨479, true, (110153/1000000)⟩, ⟨247, false, (553267/1000000)⟩, ⟨346, true, (23273/200000)⟩, ⟨368, true, (130399/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨269, true, (227361/1000000)⟩, ⟨126, true, (24119/100000)⟩, ⟨16, true, (21059/125000)⟩, ⟨26, true, (147747/1000000)⟩, ⟨479, true, (110153/1000000)⟩, ⟨247, false, (553267/1000000)⟩, ⟨346, true, (23273/200000)⟩, ⟨368, true, (130399/1000000)⟩, ⟨378, false, (1321/3125)⟩, ⟨236, true, (97877/1000000)⟩, ⟨78, false, (162903/250000)⟩, ⟨13, true, (128497/1000000)⟩, ⟨123, true, (117303/1000000)⟩, ⟨358, true, (177823/1000000)⟩, ⟨38, true, (114631/1000000)⟩, ⟨469, true, (319271/1000000)⟩, ⟨278, true, (312857/1000000)⟩, ⟨78, true, (295221/1000000)⟩, ⟨467, true, (14559/125000)⟩, ⟨37, true, (201833/1000000)⟩, ⟨167, true, (1621/15625)⟩, ⟨379, true, (174811/1000000)⟩, ⟨268, true, (112589/1000000)⟩, ⟨369, true, (41301/250000)⟩, ⟨136, true, (174687/1000000)⟩, ⟨149, true, (24587/250000)⟩, ⟨478, true, (165843/1000000)⟩, ⟨139, true, (102297/1000000)⟩, ⟨129, true, (24463/250000)⟩, ⟨234, true, (117303/1000000)⟩, ⟨29, true, (1107/10000)⟩, ⟨569, true, (158397/500000)⟩, ⟨146, false, (543223/1000000)⟩, ⟨14, true, (334547/1000000)⟩, ⟨24, true, (166019/500000)⟩, ⟨578, false, (471883/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨138, false, (20180307632201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 17, 18, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 35, 37, 38, 41, 43, 45, 52, 53, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [41, 15, 23, 6, 41], ⟨469, false, (54077/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [9, 55, 8, 60, 75, 72, 71], ⟨56, true, (328401/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 56, 9, 61, 21, 19], ⟨67, true, (109353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [11, 57, 10, 62, 17, 13], ⟨68, false, (339679/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [12, 58, 11, 63, 44, 39], ⟨568, false, (45077/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 25, 23, 62, 63, 61, 36], ⟨579, true, (131313/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [5, 59, 10, 24, 40, 9, 36], ⟨27, true, (156311/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 60, 11, 25, 40, 9, 76], ⟨17, true, (149913/1000000)⟩⟩]
def state35 : List Endpoint := [⟨17, true, (149913/1000000)⟩, ⟨27, true, (156311/1000000)⟩, ⟨579, true, (131313/1000000)⟩, ⟨568, false, (45077/125000)⟩, ⟨68, false, (339679/1000000)⟩, ⟨67, true, (109353/1000000)⟩, ⟨56, true, (328401/1000000)⟩, ⟨469, false, (54077/100000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [7, 61, 12, 26, 74, 9, 36], ⟨127, true, (229573/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [8, 62, 13, 27, 72, 33, 36], ⟨137, true, (218801/1000000)⟩⟩, ⟨.polynomial 41, [13, 83, 75], ⟨24, true, (333747/1000000)⟩⟩, ⟨.polynomial 42, [83, 3, 68], ⟨14, true, (335913/1000000)⟩⟩, ⟨.polynomial 43, [9, 80, 66], ⟨78, true, (295353/1000000)⟩⟩, ⟨.polynomial 64, [57, 78, 14], ⟨146, false, (108461/200000)⟩⟩, ⟨.polynomial 45, [36, 14, 66], ⟨289, true, (8659/20000)⟩⟩, ⟨.polynomial 46, [21, 74, 33], ⟨347, true, (325837/1000000)⟩⟩]
def state36 : List Endpoint := [⟨347, true, (325837/1000000)⟩, ⟨289, true, (8659/20000)⟩, ⟨146, false, (108461/200000)⟩, ⟨78, true, (295353/1000000)⟩, ⟨14, true, (335913/1000000)⟩, ⟨24, true, (333747/1000000)⟩, ⟨137, true, (218801/1000000)⟩, ⟨127, true, (229573/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [57, 0, 20], ⟨379, false, (386349/1000000)⟩⟩, ⟨.polynomial 48, [76, 24, 71], ⟨378, true, (316399/1000000)⟩⟩, ⟨.polynomial 49, [25, 41, 70], ⟨389, true, (388603/1000000)⟩⟩, ⟨.polynomial 50, [37, 23, 72], ⟨469, true, (2557/8000)⟩⟩, ⟨.polynomial 51, [46, 24, 71], ⟨489, true, (92249/250000)⟩⟩, ⟨.polynomial 52, [76, 15, 74], ⟨569, true, (317313/1000000)⟩⟩, ⟨.polynomial 1, [98, 86, 52, 51, 72], ⟨239, true, (56179/500000)⟩⟩, ⟨.polynomial 2, [12, 51, 98, 87, 67], ⟨29, true, (6931/62500)⟩⟩]
def state37 : List Endpoint := [⟨29, true, (6931/62500)⟩, ⟨239, true, (56179/500000)⟩, ⟨569, true, (317313/1000000)⟩, ⟨489, true, (92249/250000)⟩, ⟨469, true, (2557/8000)⟩, ⟨389, true, (388603/1000000)⟩, ⟨378, true, (316399/1000000)⟩, ⟨379, false, (386349/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 3, [100, 37, 98, 91, 72], ⟨235, true, (139279/1000000)⟩⟩, ⟨.polynomial 54, [37, 87, 92, 88, 63], ⟨234, true, (58653/500000)⟩⟩, ⟨.polynomial 55, [0, 6, 91, 87, 69], ⟨346, true, (116413/1000000)⟩⟩, ⟨.polynomial 56, [11, 52, 88, 84, 69], ⟨479, true, (110197/1000000)⟩⟩, ⟨.polynomial 10, [103, 53, 97, 94, 74], ⟨129, true, (97861/1000000)⟩⟩, ⟨.polynomial 11, [40, 54, 98, 92, 75], ⟨139, true, (102497/1000000)⟩⟩, ⟨.polynomial 57, [49, 84, 17, 89, 38], ⟨67, true, (54691/500000)⟩⟩, ⟨.polynomial 13, [15, 82, 13, 3, 14], ⟨478, true, (168679/1000000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (168679/1000000)⟩, ⟨67, true, (54691/500000)⟩, ⟨139, true, (102497/1000000)⟩, ⟨129, true, (97861/1000000)⟩, ⟨479, true, (110197/1000000)⟩, ⟨346, true, (116413/1000000)⟩, ⟨234, true, (58653/500000)⟩, ⟨235, true, (139279/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [92, 83, 14, 26, 15], ⟨578, true, (32481/250000)⟩⟩, ⟨.polynomial 14, [103, 87, 101, 0, 43], ⟨568, true, (14699/125000)⟩⟩, ⟨.polynomial 15, [95, 90, 4, 92, 73], ⟨149, true, (98373/1000000)⟩⟩, ⟨.polynomial 60, [55, 9, 94, 101, 25, 100, 40], ⟨136, true, (175431/1000000)⟩⟩, ⟨.polynomial 17, [95, 100, 89, 10, 57, 101, 41], ⟨369, true, (82879/500000)⟩⟩, ⟨.polynomial 61, [99, 37, 16, 46, 18, 102, 78], ⟨268, true, (113579/1000000)⟩⟩, ⟨.polynomial 19, [54, 3, 89, 104, 23, 95, 74], ⟨279, true, (9003/50000)⟩⟩, ⟨.polynomial 20, [21, 4, 90, 102, 20, 96, 75], ⟨379, true, (35009/200000)⟩⟩]
def state39 : List Endpoint := [⟨379, true, (35009/200000)⟩, ⟨279, true, (9003/50000)⟩, ⟨268, true, (113579/1000000)⟩, ⟨369, true, (82879/500000)⟩, ⟨136, true, (175431/1000000)⟩, ⟨149, true, (98373/1000000)⟩, ⟨568, true, (14699/125000)⟩, ⟨578, true, (32481/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨379, true, (35009/200000)⟩, ⟨279, true, (9003/50000)⟩, ⟨268, true, (113579/1000000)⟩, ⟨369, true, (82879/500000)⟩, ⟨136, true, (175431/1000000)⟩, ⟨149, true, (98373/1000000)⟩, ⟨568, true, (14699/125000)⟩, ⟨578, true, (32481/250000)⟩, ⟨478, true, (168679/1000000)⟩, ⟨67, true, (54691/500000)⟩, ⟨139, true, (102497/1000000)⟩, ⟨129, true, (97861/1000000)⟩, ⟨479, true, (110197/1000000)⟩, ⟨346, true, (116413/1000000)⟩, ⟨234, true, (58653/500000)⟩, ⟨235, true, (139279/1000000)⟩, ⟨29, true, (6931/62500)⟩, ⟨239, true, (56179/500000)⟩, ⟨569, true, (317313/1000000)⟩, ⟨489, true, (92249/250000)⟩, ⟨378, true, (316399/1000000)⟩, ⟨347, true, (325837/1000000)⟩, ⟨146, false, (108461/200000)⟩, ⟨14, true, (335913/1000000)⟩, ⟨24, true, (333747/1000000)⟩, ⟨137, true, (218801/1000000)⟩, ⟨127, true, (229573/1000000)⟩, ⟨17, true, (149913/1000000)⟩, ⟨27, true, (156311/1000000)⟩, ⟨579, true, (131313/1000000)⟩, ⟨568, false, (45077/125000)⟩, ⟨68, false, (339679/1000000)⟩, ⟨56, true, (328401/1000000)⟩, ⟨269, true, (227361/1000000)⟩, ⟨26, true, (147747/1000000)⟩, ⟨247, false, (553267/1000000)⟩, ⟨368, true, (130399/1000000)⟩, ⟨78, false, (162903/250000)⟩, ⟨467, true, (14559/125000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 43, 45, 47, 50, 58, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [14, 55, 66, 61, 17, 38, 43], ⟨267, true, (53833/500000)⟩⟩, ⟨.polynomial 23, [66, 56, 6, 62, 11, 39, 44], ⟨167, true, (1627/15625)⟩⟩, ⟨.polynomial 65, [78, 58, 64, 72, 75, 38, 32], ⟨37, true, (40509/200000)⟩⟩, ⟨.polynomial 27, [16, 56, 64, 22, 24, 57, 43], ⟨467, true, (58913/500000)⟩⟩, ⟨.polynomial 29, [13, 74, 60], ⟨78, true, (147691/500000)⟩⟩, ⟨.polynomial 31, [4, 7, 61], ⟨278, true, (62849/200000)⟩⟩, ⟨.polynomial 32, [19, 67, 2], ⟨347, true, (327239/1000000)⟩⟩, ⟨.polynomial 33, [50, 7, 19], ⟨347, false, (537097/1000000)⟩⟩]
def state40 : List Endpoint := [⟨347, false, (537097/1000000)⟩, ⟨347, true, (327239/1000000)⟩, ⟨278, true, (62849/200000)⟩, ⟨78, true, (147691/500000)⟩, ⟨467, true, (58913/500000)⟩, ⟨37, true, (40509/200000)⟩, ⟨167, true, (1627/15625)⟩, ⟨267, true, (53833/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [49, 8, 37], ⟨357, false, (446631/1000000)⟩⟩, ⟨.polynomial 35, [5, 21, 64], ⟨469, true, (321023/1000000)⟩⟩, ⟨.polynomial 37, [30, 47], ⟨38, true, (7179/62500)⟩⟩, ⟨.polynomial 63, [34, 60], ⟨15, true, (129021/1000000)⟩⟩, ⟨.polynomial 38, [32, 3], ⟨358, true, (89131/500000)⟩⟩, ⟨.polynomial 39, [27], ⟨123, true, (58653/500000)⟩⟩, ⟨.polynomial 40, [2], ⟨13, true, (129021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [67, 82, 90, 49, 66, 64], ⟨56, false, (73021/125000)⟩⟩]
def state41 : List Endpoint := [⟨56, false, (73021/125000)⟩, ⟨13, true, (129021/1000000)⟩, ⟨123, true, (58653/500000)⟩, ⟨358, true, (89131/500000)⟩, ⟨15, true, (129021/1000000)⟩, ⟨38, true, (7179/62500)⟩, ⟨469, true, (321023/1000000)⟩, ⟨357, false, (446631/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [0, 73, 25, 89, 63, 47], ⟨78, false, (130299/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 23, 87, 49, 95, 32, 86], ⟨236, true, (9791/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [65, 25, 13, 91, 68, 60], ⟨378, false, (42271/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [54, 15, 18, 86, 88, 83, 39], ⟨368, true, (130551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [65, 10, 53, 87, 34, 83], ⟨346, true, (583/5000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [65, 80, 46, 14, 35, 67], ⟨247, false, (552247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [66, 81, 47, 15, 85, 27], ⟨479, true, (27591/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [15, 19, 84, 2, 101, 47, 51], ⟨26, true, (14843/100000)⟩⟩]
def state42 : List Endpoint := [⟨26, true, (14843/100000)⟩, ⟨479, true, (27591/250000)⟩, ⟨247, false, (552247/1000000)⟩, ⟨346, true, (583/5000)⟩, ⟨368, true, (130551/1000000)⟩, ⟨378, false, (42271/100000)⟩, ⟨236, true, (9791/100000)⟩, ⟨78, false, (130299/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 20, 85, 3, 9, 47, 51], ⟨16, true, (8469/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [17, 21, 86, 4, 11, 93, 51], ⟨126, true, (120767/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [18, 22, 87, 5, 43, 92, 27], ⟨269, true, (28471/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [70, 17, 30, 6, 70], ⟨469, false, (539981/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [9, 84, 8, 89, 104, 101, 100], ⟨56, true, (164203/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [10, 85, 9, 90, 26, 24], ⟨67, true, (27387/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,8, true⟩, [11, 86, 10, 91, 19, 13], ⟨68, false, (67911/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [53, 29, 27, 90, 91, 89, 49], ⟨579, true, (131467/1000000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (131467/1000000)⟩, ⟨68, false, (67911/200000)⟩, ⟨67, true, (27387/250000)⟩, ⟨56, true, (164203/500000)⟩, ⟨469, false, (539981/1000000)⟩, ⟨269, true, (28471/125000)⟩, ⟨126, true, (120767/500000)⟩, ⟨16, true, (8469/50000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨579, true, (131467/1000000)⟩, ⟨68, false, (67911/200000)⟩, ⟨67, true, (27387/250000)⟩, ⟨56, true, (164203/500000)⟩, ⟨469, false, (539981/1000000)⟩, ⟨269, true, (28471/125000)⟩, ⟨126, true, (120767/500000)⟩, ⟨16, true, (8469/50000)⟩, ⟨26, true, (14843/100000)⟩, ⟨479, true, (27591/250000)⟩, ⟨247, false, (552247/1000000)⟩, ⟨346, true, (583/5000)⟩, ⟨368, true, (130551/1000000)⟩, ⟨378, false, (42271/100000)⟩, ⟨236, true, (9791/100000)⟩, ⟨78, false, (130299/200000)⟩, ⟨13, true, (129021/1000000)⟩, ⟨358, true, (89131/500000)⟩, ⟨278, true, (62849/200000)⟩, ⟨467, true, (58913/500000)⟩, ⟨37, true, (40509/200000)⟩, ⟨167, true, (1627/15625)⟩, ⟨379, true, (35009/200000)⟩, ⟨268, true, (113579/1000000)⟩, ⟨369, true, (82879/500000)⟩, ⟨136, true, (175431/1000000)⟩, ⟨149, true, (98373/1000000)⟩, ⟨478, true, (168679/1000000)⟩, ⟨139, true, (102497/1000000)⟩, ⟨129, true, (97861/1000000)⟩, ⟨234, true, (58653/500000)⟩, ⟨29, true, (6931/62500)⟩, ⟨14, true, (335913/1000000)⟩, ⟨24, true, (333747/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 26, 28, 29, 30, 32, 34, 35, 36, 37, 40, 42, 43, 46, 48, 55, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [4, 50, 9, 19, 33, 8, 31], ⟨27, true, (39237/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [5, 51, 10, 20, 33, 8, 67], ⟨17, true, (150447/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [6, 52, 11, 21, 62, 27, 30], ⟨137, true, (219277/1000000)⟩⟩, ⟨.polynomial 41, [11, 73, 65], ⟨24, true, (33443/100000)⟩⟩, ⟨.polynomial 42, [73, 2, 58], ⟨14, true, (336447/1000000)⟩⟩, ⟨.polynomial 43, [7, 70, 56], ⟨78, true, (73887/250000)⟩⟩, ⟨.polynomial 64, [47, 68, 12], ⟨146, false, (541961/1000000)⟩⟩, ⟨.polynomial 45, [30, 12, 56], ⟨289, true, (434347/1000000)⟩⟩]
def state44 : List Endpoint := [⟨289, true, (434347/1000000)⟩, ⟨146, false, (541961/1000000)⟩, ⟨78, true, (73887/250000)⟩, ⟨14, true, (336447/1000000)⟩, ⟨24, true, (33443/100000)⟩, ⟨137, true, (219277/1000000)⟩, ⟨17, true, (150447/1000000)⟩, ⟨27, true, (39237/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [19, 64, 27], ⟨347, true, (163713/500000)⟩⟩, ⟨.polynomial 47, [47, 0, 18], ⟨379, false, (384549/1000000)⟩⟩, ⟨.polynomial 48, [66, 22, 61], ⟨378, true, (316551/1000000)⟩⟩, ⟨.polynomial 49, [23, 35, 60], ⟨389, true, (389309/1000000)⟩⟩, ⟨.polynomial 50, [31, 21, 62], ⟨469, true, (32119/100000)⟩⟩, ⟨.polynomial 51, [40, 22, 61], ⟨489, true, (372043/1000000)⟩⟩, ⟨.polynomial 52, [66, 14, 64], ⟨569, true, (317467/1000000)⟩⟩, ⟨.polynomial 1, [88, 76, 46, 45, 62], ⟨239, true, (14049/125000)⟩⟩]
def state45 : List Endpoint := [⟨239, true, (14049/125000)⟩, ⟨569, true, (317467/1000000)⟩, ⟨489, true, (372043/1000000)⟩, ⟨469, true, (32119/100000)⟩, ⟨389, true, (389309/1000000)⟩, ⟨378, true, (316551/1000000)⟩, ⟨379, false, (384549/1000000)⟩, ⟨347, true, (163713/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 2, [12, 45, 88, 77, 57], ⟨29, true, (4439/40000)⟩⟩, ⟨.polynomial 3, [90, 34, 88, 81, 62], ⟨235, true, (69681/500000)⟩⟩, ⟨.polynomial 55, [48, 5, 80, 76, 58], ⟨346, true, (116623/1000000)⟩⟩, ⟨.polynomial 56, [10, 45, 77, 73, 58], ⟨479, true, (22077/200000)⟩⟩, ⟨.polynomial 10, [92, 46, 86, 83, 63], ⟨129, true, (12233/125000)⟩⟩, ⟨.polynomial 11, [37, 47, 87, 81, 64], ⟨139, true, (10257/100000)⟩⟩, ⟨.polynomial 57, [42, 73, 16, 78, 35], ⟨67, true, (6849/62500)⟩⟩, ⟨.polynomial 13, [14, 71, 12, 3, 13], ⟨478, true, (170051/1000000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (170051/1000000)⟩, ⟨67, true, (6849/62500)⟩, ⟨139, true, (10257/100000)⟩, ⟨129, true, (12233/125000)⟩, ⟨479, true, (22077/200000)⟩, ⟨346, true, (116623/1000000)⟩, ⟨235, true, (69681/500000)⟩, ⟨29, true, (4439/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 66, [81, 72, 13, 24, 14], ⟨578, true, (130711/1000000)⟩⟩, ⟨.polynomial 14, [92, 76, 90, 0, 40], ⟨568, true, (58863/500000)⟩⟩, ⟨.polynomial 15, [84, 79, 4, 81, 62], ⟨149, true, (49191/500000)⟩⟩, ⟨.polynomial 60, [48, 57, 83, 90, 24, 89, 37], ⟨136, true, (43979/250000)⟩⟩, ⟨.polynomial 17, [84, 89, 78, 58, 50, 90, 38], ⟨369, true, (20763/125000)⟩⟩, ⟨.polynomial 61, [88, 34, 15, 43, 17, 91, 67], ⟨268, true, (114083/1000000)⟩⟩, ⟨.polynomial 19, [48, 3, 78, 93, 22, 84, 64], ⟨279, true, (180417/1000000)⟩⟩, ⟨.polynomial 20, [20, 4, 79, 91, 19, 85, 65], ⟨379, true, (43789/250000)⟩⟩]
def state47 : List Endpoint := [⟨379, true, (43789/250000)⟩, ⟨279, true, (180417/1000000)⟩, ⟨268, true, (114083/1000000)⟩, ⟨369, true, (20763/125000)⟩, ⟨136, true, (43979/250000)⟩, ⟨149, true, (49191/500000)⟩, ⟨568, true, (58863/500000)⟩, ⟨578, true, (130711/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 22, [62, 82, 93, 88, 16, 51, 70], ⟨267, true, (21571/200000)⟩⟩, ⟨.polynomial 23, [93, 83, 6, 89, 11, 52, 71], ⟨167, true, (26077/250000)⟩⟩, ⟨.polynomial 27, [15, 82, 90, 20, 25, 83, 69], ⟨467, true, (11853/100000)⟩⟩, ⟨.polynomial 29, [12, 100, 86], ⟨78, true, (9237/31250)⟩⟩, ⟨.polynomial 31, [3, 6, 87], ⟨278, true, (157469/500000)⟩⟩, ⟨.polynomial 32, [18, 93, 2], ⟨347, true, (328153/1000000)⟩⟩, ⟨.polynomial 33, [76, 6, 18], ⟨347, false, (268399/500000)⟩⟩, ⟨.polynomial 34, [75, 7, 39], ⟨357, false, (223183/500000)⟩⟩]
def state48 : List Endpoint := [⟨357, false, (223183/500000)⟩, ⟨347, false, (268399/500000)⟩, ⟨347, true, (328153/1000000)⟩, ⟨278, true, (157469/500000)⟩, ⟨78, true, (9237/31250)⟩, ⟨467, true, (11853/100000)⟩, ⟨167, true, (26077/250000)⟩, ⟨267, true, (21571/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨357, false, (223183/500000)⟩, ⟨347, false, (268399/500000)⟩, ⟨347, true, (328153/1000000)⟩, ⟨278, true, (157469/500000)⟩, ⟨78, true, (9237/31250)⟩, ⟨467, true, (11853/100000)⟩, ⟨167, true, (26077/250000)⟩, ⟨267, true, (21571/200000)⟩, ⟨379, true, (43789/250000)⟩, ⟨279, true, (180417/1000000)⟩, ⟨268, true, (114083/1000000)⟩, ⟨369, true, (20763/125000)⟩, ⟨136, true, (43979/250000)⟩, ⟨149, true, (49191/500000)⟩, ⟨568, true, (58863/500000)⟩, ⟨578, true, (130711/1000000)⟩, ⟨478, true, (170051/1000000)⟩, ⟨67, true, (6849/62500)⟩, ⟨139, true, (10257/100000)⟩, ⟨129, true, (12233/125000)⟩, ⟨479, true, (22077/200000)⟩, ⟨235, true, (69681/500000)⟩, ⟨29, true, (4439/40000)⟩, ⟨239, true, (14049/125000)⟩, ⟨569, true, (317467/1000000)⟩, ⟨378, true, (316551/1000000)⟩, ⟨146, false, (541961/1000000)⟩, ⟨14, true, (336447/1000000)⟩, ⟨24, true, (33443/100000)⟩, ⟨137, true, (219277/1000000)⟩, ⟨17, true, (150447/1000000)⟩, ⟨27, true, (39237/250000)⟩, ⟨68, false, (67911/200000)⟩, ⟨56, true, (164203/500000)⟩, ⟨269, true, (28471/125000)⟩, ⟨26, true, (14843/100000)⟩, ⟨247, false, (552247/1000000)⟩, ⟨234, true, (58653/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (109503/250000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 33, 35, 36, 37, 38, 39, 41, 43, 45, 48, 50, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 35, [5, 20, 54], ⟨469, true, (64383/200000)⟩⟩, ⟨.polynomial 63, [28, 49], ⟨15, true, (129227/1000000)⟩⟩, ⟨.polynomial 38, [27, 2], ⟨358, true, (17843/100000)⟩⟩, ⟨.polynomial 40, [1], ⟨13, true, (129227/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [55, 70, 78, 39, 54, 52], ⟨56, false, (584109/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [0, 61, 22, 77, 51, 37], ⟨78, false, (162863/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 20, 75, 39, 83, 27, 74], ⟨236, true, (97919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 22, 11, 79, 56, 48], ⟨378, false, (422697/1000000)⟩⟩]
def state49 : List Endpoint := [⟨378, false, (422697/1000000)⟩, ⟨236, true, (97919/1000000)⟩, ⟨78, false, (162863/250000)⟩, ⟨56, false, (584109/1000000)⟩, ⟨13, true, (129227/1000000)⟩, ⟨358, true, (17843/100000)⟩, ⟨15, true, (129227/1000000)⟩, ⟨469, true, (64383/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 13, 15, 74, 76, 71, 33], ⟨368, true, (65323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [53, 8, 43, 75, 46, 71], ⟨346, true, (1459/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [53, 68, 39, 12, 47, 55], ⟨247, false, (551771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [54, 69, 40, 13, 73, 24], ⟨479, true, (11047/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [13, 17, 72, 2, 89, 40, 43], ⟨26, true, (37183/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [14, 18, 73, 3, 9, 40, 43], ⟨16, true, (169741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [15, 19, 74, 4, 37, 79, 23], ⟨269, true, (113973/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [57, 14, 26, 5, 57], ⟨469, false, (107903/200000)⟩⟩]
def state50 : List Endpoint := [⟨469, false, (107903/200000)⟩, ⟨269, true, (113973/500000)⟩, ⟨16, true, (169741/1000000)⟩, ⟨26, true, (37183/250000)⟩, ⟨479, true, (11047/100000)⟩, ⟨247, false, (551771/1000000)⟩, ⟨346, true, (1459/12500)⟩, ⟨368, true, (65323/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,5, true⟩, [8, 71, 7, 76, 91, 88, 87], ⟨56, true, (164207/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [43, 23, 22, 75, 76, 74, 41], ⟨579, true, (65759/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [2, 72, 6, 23, 46, 5, 40], ⟨27, true, (19653/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 73, 7, 24, 46, 5, 89], ⟨17, true, (75339/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [4, 74, 8, 25, 84, 32, 38], ⟨137, true, (219537/1000000)⟩⟩, ⟨.polynomial 41, [8, 95, 87], ⟨24, true, (83683/250000)⟩⟩, ⟨.polynomial 42, [95, 2, 80], ⟨14, true, (168339/500000)⟩⟩, ⟨.polynomial 45, [33, 8, 76], ⟨289, true, (435029/1000000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (435029/1000000)⟩, ⟨14, true, (168339/500000)⟩, ⟨24, true, (83683/250000)⟩, ⟨137, true, (219537/1000000)⟩, ⟨17, true, (75339/500000)⟩, ⟨27, true, (19653/125000)⟩, ⟨579, true, (65759/500000)⟩, ⟨56, true, (164207/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨289, true, (435029/1000000)⟩, ⟨14, true, (168339/500000)⟩, ⟨24, true, (83683/250000)⟩, ⟨137, true, (219537/1000000)⟩, ⟨17, true, (75339/500000)⟩, ⟨27, true, (19653/125000)⟩, ⟨579, true, (65759/500000)⟩, ⟨56, true, (164207/500000)⟩, ⟨269, true, (113973/500000)⟩, ⟨479, true, (11047/100000)⟩, ⟨247, false, (551771/1000000)⟩, ⟨346, true, (1459/12500)⟩, ⟨368, true, (65323/500000)⟩, ⟨236, true, (97919/1000000)⟩, ⟨78, false, (162863/250000)⟩, ⟨13, true, (129227/1000000)⟩, ⟨358, true, (17843/100000)⟩, ⟨278, true, (157469/500000)⟩, ⟨467, true, (11853/100000)⟩, ⟨167, true, (26077/250000)⟩, ⟨379, true, (43789/250000)⟩, ⟨369, true, (20763/125000)⟩, ⟨149, true, (49191/500000)⟩, ⟨478, true, (170051/1000000)⟩, ⟨129, true, (12233/125000)⟩, ⟨29, true, (4439/40000)⟩, ⟨234, true, (58653/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨38, false, (61748532217/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (140497/250000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 17, 18, 20, 21, 27, 29, 30, 32, 35, 37, 40, 43, 46, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 46, [11, 46, 18], ⟨347, true, (1313/4000)⟩⟩, ⟨.polynomial 47, [31, 0, 10], ⟨379, false, (383619/1000000)⟩⟩, ⟨.polynomial 48, [48, 14, 44], ⟨378, true, (158323/500000)⟩⟩, ⟨.polynomial 49, [15, 24, 43], ⟨389, true, (1559/4000)⟩⟩, ⟨.polynomial 50, [22, 13, 45], ⟨469, true, (161/500)⟩⟩, ⟨.polynomial 51, [28, 14, 44], ⟨489, true, (373521/1000000)⟩⟩, ⟨.polynomial 1, [68, 57, 31, 32, 44], ⟨239, true, (22481/200000)⟩⟩, ⟨.polynomial 2, [9, 31, 68, 58, 40], ⟨29, true, (11101/100000)⟩⟩]
def state52 : List Endpoint := [⟨29, true, (11101/100000)⟩, ⟨239, true, (22481/200000)⟩, ⟨489, true, (373521/1000000)⟩, ⟨469, true, (161/500)⟩, ⟨389, true, (1559/4000)⟩, ⟨378, true, (158323/500000)⟩, ⟨379, false, (383619/1000000)⟩, ⟨347, true, (1313/4000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 3, [70, 24, 68, 62, 45], ⟨235, true, (139393/1000000)⟩⟩, ⟨.polynomial 55, [35, 4, 61, 57, 41], ⟨346, true, (116731/1000000)⟩⟩, ⟨.polynomial 56, [9, 32, 58, 54, 41], ⟨479, true, (1381/12500)⟩⟩, ⟨.polynomial 10, [72, 33, 67, 64, 46], ⟨129, true, (19573/200000)⟩⟩, ⟨.polynomial 11, [27, 34, 68, 62, 47], ⟨139, true, (51299/500000)⟩⟩, ⟨.polynomial 13, [12, 52, 10, 2, 11], ⟨478, true, (170769/1000000)⟩⟩, ⟨.polynomial 66, [61, 53, 11, 20, 12], ⟨578, true, (131103/1000000)⟩⟩, ⟨.polynomial 14, [72, 57, 70, 0, 29], ⟨568, true, (11779/100000)⟩⟩]
def state53 : List Endpoint := [⟨568, true, (11779/100000)⟩, ⟨578, true, (131103/1000000)⟩, ⟨478, true, (170769/1000000)⟩, ⟨139, true, (51299/500000)⟩, ⟨129, true, (19573/200000)⟩, ⟨479, true, (1381/12500)⟩, ⟨346, true, (116731/1000000)⟩, ⟨235, true, (139393/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 15, [64, 59, 3, 61, 45], ⟨149, true, (49193/500000)⟩⟩, ⟨.polynomial 60, [36, 43, 63, 70, 20, 69, 27], ⟨136, true, (3523/20000)⟩⟩, ⟨.polynomial 17, [64, 69, 59, 44, 38, 70, 28], ⟨369, true, (83133/500000)⟩⟩, ⟨.polynomial 61, [68, 27, 13, 32, 15, 71, 49], ⟨268, true, (114333/1000000)⟩⟩, ⟨.polynomial 19, [37, 3, 59, 73, 20, 64, 47], ⟨279, true, (90297/500000)⟩⟩, ⟨.polynomial 20, [18, 4, 60, 71, 17, 65, 48], ⟨379, true, (21903/125000)⟩⟩, ⟨.polynomial 22, [48, 63, 73, 68, 15, 40, 52], ⟨267, true, (53977/500000)⟩⟩, ⟨.polynomial 23, [73, 64, 6, 69, 10, 41, 53], ⟨167, true, (261/2500)⟩⟩]
def state54 : List Endpoint := [⟨167, true, (261/2500)⟩, ⟨267, true, (53977/500000)⟩, ⟨379, true, (21903/125000)⟩, ⟨279, true, (90297/500000)⟩, ⟨268, true, (114333/1000000)⟩, ⟨369, true, (83133/500000)⟩, ⟨136, true, (3523/20000)⟩, ⟨149, true, (49193/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 27, [14, 63, 70, 18, 23, 64, 52], ⟨467, true, (743/6250)⟩⟩, ⟨.polynomial 31, [2, 5, 67], ⟨278, true, (315287/1000000)⟩⟩, ⟨.polynomial 32, [16, 72, 1], ⟨347, true, (328611/1000000)⟩⟩, ⟨.polynomial 33, [57, 5, 16], ⟨347, false, (107327/200000)⟩⟩, ⟨.polynomial 35, [3, 17, 69], ⟨469, true, (8059/25000)⟩⟩, ⟨.polynomial 63, [30, 65], ⟨15, true, (25863/200000)⟩⟩, ⟨.polynomial 40, [0], ⟨13, true, (25863/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 15, 86, 38, 93, 22, 85], ⟨236, true, (48961/500000)⟩⟩]
def state55 : List Endpoint := [⟨236, true, (48961/500000)⟩, ⟨13, true, (25863/200000)⟩, ⟨15, true, (25863/200000)⟩, ⟨469, true, (8059/25000)⟩, ⟨347, false, (107327/200000)⟩, ⟨347, true, (328611/1000000)⟩, ⟨278, true, (315287/1000000)⟩, ⟨467, true, (743/6250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨236, true, (48961/500000)⟩, ⟨13, true, (25863/200000)⟩, ⟨469, true, (8059/25000)⟩, ⟨347, false, (107327/200000)⟩, ⟨347, true, (328611/1000000)⟩, ⟨278, true, (315287/1000000)⟩, ⟨467, true, (743/6250)⟩, ⟨167, true, (261/2500)⟩, ⟨267, true, (53977/500000)⟩, ⟨379, true, (21903/125000)⟩, ⟨279, true, (90297/500000)⟩, ⟨268, true, (114333/1000000)⟩, ⟨369, true, (83133/500000)⟩, ⟨136, true, (3523/20000)⟩, ⟨149, true, (49193/500000)⟩, ⟨478, true, (170769/1000000)⟩, ⟨139, true, (51299/500000)⟩, ⟨129, true, (19573/200000)⟩, ⟨29, true, (11101/100000)⟩, ⟨239, true, (22481/200000)⟩, ⟨378, true, (158323/500000)⟩, ⟨14, true, (168339/500000)⟩, ⟨24, true, (83683/250000)⟩, ⟨137, true, (219537/1000000)⟩, ⟨17, true, (75339/500000)⟩, ⟨27, true, (19653/125000)⟩, ⟨269, true, (113973/500000)⟩, ⟨247, false, (551771/1000000)⟩, ⟨234, true, (58653/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 24, 25, 29, 33, 34, 35, 36, 37, 40, 42, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [27, 6, 8, 51, 53, 48, 20], ⟨368, true, (26139/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [35, 3, 27, 52, 29, 48], ⟨346, true, (116779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [35, 46, 25, 6, 30, 37], ⟨247, false, (551511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [36, 47, 26, 7, 50, 17], ⟨479, true, (55261/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [7, 10, 50, 2, 63, 26, 29], ⟨26, true, (37217/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [8, 11, 51, 3, 6, 26, 29], ⟨16, true, (1699/10000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [9, 12, 52, 4, 25, 56, 16], ⟨269, true, (45607/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [39, 9, 19, 5, 39], ⟨469, false, (269647/500000)⟩⟩]
def state56 : List Endpoint := [⟨469, false, (269647/500000)⟩, ⟨269, true, (45607/200000)⟩, ⟨16, true, (1699/10000)⟩, ⟨26, true, (37217/250000)⟩, ⟨479, true, (55261/500000)⟩, ⟨247, false, (551511/1000000)⟩, ⟨346, true, (116779/1000000)⟩, ⟨368, true, (26139/200000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 49, 4, 14, 29, 2, 62], ⟨17, true, (150781/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 50, 5, 15, 58, 22, 25], ⟨137, true, (219657/1000000)⟩⟩, ⟨.polynomial 41, [5, 67, 61], ⟨24, true, (83717/250000)⟩⟩, ⟨.polynomial 42, [67, 2, 55], ⟨14, true, (336781/1000000)⟩⟩, ⟨.polynomial 45, [23, 5, 52], ⟨289, true, (54421/125000)⟩⟩, ⟨.polynomial 46, [11, 59, 19], ⟨347, true, (328659/1000000)⟩⟩, ⟨.polynomial 47, [46, 0, 10], ⟨379, false, (191579/500000)⟩⟩, ⟨.polynomial 48, [61, 14, 57], ⟨378, true, (63339/200000)⟩⟩]
def state57 : List Endpoint := [⟨378, true, (63339/200000)⟩, ⟨379, false, (191579/500000)⟩, ⟨347, true, (328659/1000000)⟩, ⟨289, true, (54421/125000)⟩, ⟨14, true, (336781/1000000)⟩, ⟨24, true, (83717/250000)⟩, ⟨137, true, (219657/1000000)⟩, ⟨17, true, (150781/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [15, 28, 56], ⟨389, true, (389961/1000000)⟩⟩, ⟨.polynomial 50, [23, 13, 58], ⟨469, true, (161201/500000)⟩⟩, ⟨.polynomial 51, [33, 14, 57], ⟨489, true, (374291/1000000)⟩⟩, ⟨.polynomial 1, [78, 69, 37, 47, 57], ⟨239, true, (112411/1000000)⟩⟩, ⟨.polynomial 2, [9, 37, 78, 70, 55], ⟨29, true, (55513/500000)⟩⟩, ⟨.polynomial 55, [49, 3, 72, 68, 55], ⟨346, true, (23357/200000)⟩⟩, ⟨.polynomial 56, [8, 36, 69, 66, 55], ⟨479, true, (1727/15625)⟩⟩, ⟨.polynomial 11, [24, 37, 77, 72, 59], ⟨139, true, (10261/100000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (10261/100000)⟩, ⟨479, true, (1727/15625)⟩, ⟨346, true, (23357/200000)⟩, ⟨29, true, (55513/500000)⟩, ⟨239, true, (112411/1000000)⟩, ⟨489, true, (374291/1000000)⟩, ⟨469, true, (161201/500000)⟩, ⟨389, true, (389961/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨139, true, (10261/100000)⟩, ⟨479, true, (1727/15625)⟩, ⟨346, true, (23357/200000)⟩, ⟨29, true, (55513/500000)⟩, ⟨239, true, (112411/1000000)⟩, ⟨489, true, (374291/1000000)⟩, ⟨389, true, (389961/1000000)⟩, ⟨378, true, (63339/200000)⟩, ⟨379, false, (191579/500000)⟩, ⟨347, true, (328659/1000000)⟩, ⟨289, true, (54421/125000)⟩, ⟨14, true, (336781/1000000)⟩, ⟨137, true, (219657/1000000)⟩, ⟨17, true, (150781/1000000)⟩, ⟨269, true, (45607/200000)⟩, ⟨247, false, (551511/1000000)⟩, ⟨236, true, (48961/500000)⟩, ⟨278, true, (315287/1000000)⟩, ⟨467, true, (743/6250)⟩, ⟨167, true, (261/2500)⟩, ⟨379, true, (21903/125000)⟩, ⟨234, true, (58653/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 24, 29, 30, 31, 33, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [9, 32, 7, 1, 8], ⟨478, true, (171127/1000000)⟩⟩, ⟨.polynomial 15, [41, 37, 1, 39, 25], ⟨149, true, (98387/1000000)⟩⟩, ⟨.polynomial 60, [21, 23, 41, 47, 14, 46, 17], ⟨136, true, (176273/1000000)⟩⟩, ⟨.polynomial 17, [42, 46, 37, 24, 23, 47, 18], ⟨369, true, (41589/250000)⟩⟩, ⟨.polynomial 61, [45, 18, 9, 20, 10, 48, 29], ⟨268, true, (5723/50000)⟩⟩, ⟨.polynomial 19, [22, 3, 37, 50, 15, 42, 27], ⟨279, true, (180681/1000000)⟩⟩, ⟨.polynomial 20, [13, 4, 38, 48, 12, 43, 28], ⟨379, true, (175257/1000000)⟩⟩, ⟨.polynomial 22, [28, 41, 50, 46, 11, 25, 32], ⟨267, true, (54001/500000)⟩⟩]
def state59 : List Endpoint := [⟨267, true, (54001/500000)⟩, ⟨379, true, (175257/1000000)⟩, ⟨279, true, (180681/1000000)⟩, ⟨268, true, (5723/50000)⟩, ⟨369, true, (41589/250000)⟩, ⟨136, true, (176273/1000000)⟩, ⟨149, true, (98387/1000000)⟩, ⟨478, true, (171127/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 27, [10, 40, 47, 13, 17, 41, 31], ⟨467, true, (119059/1000000)⟩⟩, ⟨.polynomial 31, [1, 4, 44], ⟨278, true, (157731/500000)⟩⟩, ⟨.polynomial 32, [12, 49, 1], ⟨347, true, (82211/250000)⟩⟩, ⟨.polynomial 33, [36, 4, 12], ⟨347, false, (268277/500000)⟩⟩, ⟨.polynomial 35, [3, 13, 46], ⟨469, true, (322587/1000000)⟩⟩, ⟨.polynomial 63, [24, 43], ⟨15, true, (25871/200000)⟩⟩, ⟨.polynomial 40, [0], ⟨13, true, (25871/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [30, 6, 7, 59, 61, 56, 22], ⟨368, true, (130721/1000000)⟩⟩]
def state60 : List Endpoint := [⟨368, true, (130721/1000000)⟩, ⟨13, true, (25871/200000)⟩, ⟨15, true, (25871/200000)⟩, ⟨469, true, (322587/1000000)⟩, ⟨347, false, (268277/500000)⟩, ⟨347, true, (82211/250000)⟩, ⟨278, true, (157731/500000)⟩, ⟨467, true, (119059/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [43, 3, 30, 60, 37, 56], ⟨346, true, (11681/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [43, 54, 29, 6, 38, 45], ⟨247, false, (551391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [44, 55, 30, 7, 58, 16], ⟨479, true, (110549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [7, 10, 58, 2, 4, 30, 32], ⟨16, true, (42493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [8, 11, 59, 3, 24, 63, 14], ⟨269, true, (228079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [46, 8, 17, 4, 46], ⟨469, false, (539173/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 56, 3, 13, 33, 2, 69], ⟨17, true, (15083/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [1, 57, 4, 14, 65, 20, 23], ⟨137, true, (5493/25000)⟩⟩]
def state61 : List Endpoint := [⟨137, true, (5493/25000)⟩, ⟨17, true, (15083/100000)⟩, ⟨469, false, (539173/1000000)⟩, ⟨269, true, (228079/1000000)⟩, ⟨16, true, (42493/250000)⟩, ⟨479, true, (110549/1000000)⟩, ⟨247, false, (551391/1000000)⟩, ⟨346, true, (11681/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 42, [73, 1, 61], ⟨14, true, (33683/100000)⟩⟩, ⟨.polynomial 45, [20, 4, 58], ⟨289, true, (435539/1000000)⟩⟩, ⟨.polynomial 46, [9, 65, 17], ⟨347, true, (328869/1000000)⟩⟩, ⟨.polynomial 47, [52, 0, 8], ⟨379, false, (382921/1000000)⟩⟩, ⟨.polynomial 48, [67, 12, 63], ⟨378, true, (316721/1000000)⟩⟩, ⟨.polynomial 49, [13, 25, 62], ⟨389, true, (390077/1000000)⟩⟩, ⟨.polynomial 50, [21, 11, 64], ⟨469, true, (20163/62500)⟩⟩, ⟨.polynomial 51, [30, 12, 63], ⟨489, true, (93669/250000)⟩⟩]
def state62 : List Endpoint := [⟨489, true, (93669/250000)⟩, ⟨469, true, (20163/62500)⟩, ⟨389, true, (390077/1000000)⟩, ⟨378, true, (316721/1000000)⟩, ⟨379, false, (382921/1000000)⟩, ⟨347, true, (328869/1000000)⟩, ⟨289, true, (435539/1000000)⟩, ⟨14, true, (33683/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨489, true, (93669/250000)⟩, ⟨469, true, (20163/62500)⟩, ⟨389, true, (390077/1000000)⟩, ⟨378, true, (316721/1000000)⟩, ⟨379, false, (382921/1000000)⟩, ⟨347, true, (328869/1000000)⟩, ⟨289, true, (435539/1000000)⟩, ⟨14, true, (33683/100000)⟩, ⟨137, true, (5493/25000)⟩, ⟨269, true, (228079/1000000)⟩, ⟨247, false, (551391/1000000)⟩, ⟨13, true, (25871/200000)⟩, ⟨278, true, (157731/500000)⟩, ⟨467, true, (119059/1000000)⟩, ⟨379, true, (175257/1000000)⟩, ⟨149, true, (98387/1000000)⟩, ⟨29, true, (55513/500000)⟩, ⟨234, true, (58653/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (9884260590741/15687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 17, 22, 23, 25, 30, 35, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 1, [45, 39, 16, 17, 27], ⟨239, true, (56207/500000)⟩⟩, ⟨.polynomial 55, [18, 2, 41, 37, 24], ⟨346, true, (29203/250000)⟩⟩, ⟨.polynomial 56, [7, 17, 38, 35, 24], ⟨479, true, (13819/125000)⟩⟩, ⟨.polynomial 11, [14, 18, 46, 41, 28], ⟨139, true, (12827/125000)⟩⟩, ⟨.polynomial 13, [9, 32, 7, 1, 8], ⟨478, true, (171311/1000000)⟩⟩, ⟨.polynomial 15, [41, 37, 1, 39, 25], ⟨149, true, (24597/250000)⟩⟩, ⟨.polynomial 17, [41, 45, 36, 23, 20, 46, 16], ⟨369, true, (166397/1000000)⟩⟩, ⟨.polynomial 19, [19, 1, 35, 48, 13, 40, 25], ⟨279, true, (90363/500000)⟩⟩]
def state63 : List Endpoint := [⟨279, true, (90363/500000)⟩, ⟨369, true, (166397/1000000)⟩, ⟨149, true, (24597/250000)⟩, ⟨478, true, (171311/1000000)⟩, ⟨139, true, (12827/125000)⟩, ⟨479, true, (13819/125000)⟩, ⟨346, true, (29203/250000)⟩, ⟨239, true, (56207/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 20, [11, 2, 36, 46, 10, 41, 26], ⟨379, true, (7011/40000)⟩⟩, ⟨.polynomial 22, [26, 39, 48, 44, 8, 22, 30], ⟨267, true, (108027/1000000)⟩⟩, ⟨.polynomial 27, [8, 38, 45, 10, 15, 39, 29], ⟨467, true, (119149/1000000)⟩⟩, ⟨.polynomial 32, [9, 46, 0], ⟨347, true, (328961/1000000)⟩⟩, ⟨.polynomial 33, [33, 3, 9], ⟨347, false, (8383/15625)⟩⟩, ⟨.polynomial 35, [2, 10, 43], ⟨469, true, (322701/1000000)⟩⟩, ⟨.polynomial 63, [21, 40], ⟨15, true, (64687/500000)⟩⟩, ⟨.polynomial 40, [0], ⟨13, true, (64687/500000)⟩⟩]
def state64 : List Endpoint := [⟨13, true, (64687/500000)⟩, ⟨15, true, (64687/500000)⟩, ⟨469, true, (322701/1000000)⟩, ⟨347, false, (8383/15625)⟩, ⟨347, true, (328961/1000000)⟩, ⟨467, true, (119149/1000000)⟩, ⟨267, true, (108027/1000000)⟩, ⟨379, true, (7011/40000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [26, 5, 6, 56, 58, 53, 19], ⟨368, true, (130733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [40, 3, 26, 57, 34, 53], ⟨346, true, (4673/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 51, 26, 6, 35, 42], ⟨247, false, (17229/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,9, false⟩, [41, 52, 27, 7, 55, 13], ⟨479, true, (110563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,9, true⟩, [7, 9, 55, 2, 19, 59, 12], ⟨269, true, (114051/500000)⟩⟩, ⟨.polynomial 46, [3, 56, 10], ⟨347, true, (164487/500000)⟩⟩, ⟨.polynomial 48, [57, 5, 53], ⟨378, true, (316733/1000000)⟩⟩, ⟨.polynomial 49, [6, 16, 52], ⟨389, true, (39013/100000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (39013/100000)⟩, ⟨378, true, (316733/1000000)⟩, ⟨347, true, (164487/500000)⟩, ⟨269, true, (114051/500000)⟩, ⟨479, true, (110563/1000000)⟩, ⟨247, false, (17229/31250)⟩, ⟨346, true, (4673/40000)⟩, ⟨368, true, (130733/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨389, true, (39013/100000)⟩, ⟨378, true, (316733/1000000)⟩, ⟨347, true, (164487/500000)⟩, ⟨269, true, (114051/500000)⟩, ⟨479, true, (110563/1000000)⟩, ⟨247, false, (17229/31250)⟩, ⟨13, true, (64687/500000)⟩, ⟨467, true, (119149/1000000)⟩, ⟨379, true, (7011/40000)⟩, ⟨149, true, (24597/250000)⟩, ⟨478, true, (171311/1000000)⟩, ⟨234, true, (58653/500000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (20089810882201/31375000000000)⟩, ⟨349, false, (12952042843/15750250000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨134, true, (347/500)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 8, 13, 15, 18, 19, 41, 42, 43, 45, 46, 47, 49, 52, 53, 54, 56, 57, 59, 60, 62, 63, 64, 67, 68] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 50, [7, 4, 20], ⟨469, true, (40339/125000)⟩⟩, ⟨.polynomial 51, [11, 5, 19], ⟨489, true, (187437/500000)⟩⟩, ⟨.polynomial 55, [13, 1, 29, 26, 18], ⟨346, true, (58413/500000)⟩⟩, ⟨.polynomial 56, [5, 12, 27, 25, 18], ⟨479, true, (27641/250000)⟩⟩, ⟨.polynomial 11, [10, 13, 32, 29, 21], ⟨139, true, (51309/500000)⟩⟩, ⟨.polynomial 17, [28, 31, 25, 16, 13, 32, 10], ⟨369, true, (8321/50000)⟩⟩, ⟨.polynomial 20, [7, 15, 24, 31, 6, 28, 18], ⟨379, true, (43821/250000)⟩⟩, ⟨.polynomial 23, [32, 27, 16, 30, 2, 14, 21], ⟨167, true, (104481/1000000)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (104481/1000000)⟩, ⟨379, true, (43821/250000)⟩, ⟨369, true, (8321/50000)⟩, ⟨139, true, (51309/500000)⟩, ⟨479, true, (27641/250000)⟩, ⟨346, true, (58413/500000)⟩, ⟨489, true, (187437/500000)⟩, ⟨469, true, (40339/125000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 27, [5, 26, 31, 6, 10, 27, 21], ⟨467, true, (23839/200000)⟩⟩, ⟨.polynomial 32, [6, 32, 0], ⟨347, true, (329021/1000000)⟩⟩, ⟨.polynomial 67, [32, 1, 2], ⟨146, true, (79169/250000)⟩⟩, ⟨.polynomial 35, [2, 7, 31], ⟨469, true, (322759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,4, false⟩, [28, 0, 15, 39, 23, 36], ⟨346, true, (116833/1000000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (116833/1000000)⟩, ⟨469, true, (322759/1000000)⟩, ⟨146, true, (79169/250000)⟩, ⟨347, true, (329021/1000000)⟩, ⟨467, true, (23839/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-116833/1000000),[])]
def factor4 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-316733/1000000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-329021/1000000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-8321/50000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-43821/250000),[])]
def factor8 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-79169/250000),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation13
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation13
def factor13 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation14
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation14
def factor14 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (116833/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((116833/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (316733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((316733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (329021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((329021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (8321/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((8321/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (43821/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((43821/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (79169/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((79169/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation13.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation13.rel.index facts true).getD [] = (CoordinateRelation13.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.rel.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation14.terms (by simpa [CoordinateRelation14.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(524323/1000000)), ((31/251),(31657/55000)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((619823/1000000),(220/251)), ((469883/1000000),(80887/100000)), ((43301/200000),(559819/1000000)), ((66957/200000),(117841/200000)), ((517819/1000000),(156699/200000)), ((855039/1000000),1), ((31/251),(106471/250000)), ((31/251),(66019/250000)), ((765501/1000000),1)]

def box0 : Box := [((31/251),(133961/250000)), ((31/251),(31657/55000)), ((140497/250000),(220/251)), ((116761/200000),(220/251)), ((140497/250000),(220/251)), ((140497/250000),(220/251)), ((43089/100000),(16491/20000)), ((43301/200000),(577331/1000000)), ((150899/500000),(611513/1000000)), ((456851/1000000),(156699/200000)), ((81739/100000),1), ((31/251),(112059/250000)), ((31/251),(269929/1000000)), ((182453/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(112059/250000)⟩, ⟨1,3,true,(116761/200000)⟩, ⟨1,12,false,(269929/1000000)⟩, ⟨2,13,true,(182453/250000)⟩, ⟨3,6,false,(16491/20000)⟩, ⟨4,9,true,(456851/1000000)⟩, ⟨4,10,true,(81739/100000)⟩, ⟨5,8,false,(611513/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(531959/1000000)), ((31/251),(31657/55000)), ((140497/250000),(220/251)), ((116761/200000),(220/251)), ((116761/200000),(220/251)), ((116761/200000),(220/251)), ((8863/20000),(823263/1000000)), ((43301/200000),(559819/1000000)), ((61659/200000),(611513/1000000)), ((462743/1000000),(156699/200000)), ((81739/100000),1), ((31/251),(112059/250000)), ((31/251),(269929/1000000)), ((182453/250000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(8863/20000)⟩, ⟨7,8,true,(61659/200000)⟩, ⟨8,7,false,(559819/1000000)⟩, ⟨9,6,false,(823263/1000000)⟩, ⟨10,5,true,(116761/200000)⟩, ⟨11,0,false,(531959/1000000)⟩, ⟨12,4,true,(116761/200000)⟩, ⟨13,9,true,(462743/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(531959/1000000)), ((31/251),(31657/55000)), ((116761/200000),(220/251)), ((603531/1000000),(220/251)), ((116761/200000),(220/251)), ((116761/200000),(220/251)), ((8863/20000),(411041/500000)), ((43301/200000),(559819/1000000)), ((61659/200000),(611513/1000000)), ((472333/1000000),(156699/200000)), ((83471/100000),1), ((31/251),(436101/1000000)), ((31/251),(53371/200000)), ((149711/200000),1)]
def cutGroup2 : List Cut := [⟨14,2,true,(116761/200000)⟩, ⟨0,11,false,(436101/1000000)⟩, ⟨1,3,true,(603531/1000000)⟩, ⟨1,12,false,(53371/200000)⟩, ⟨2,13,true,(149711/200000)⟩, ⟨3,6,false,(411041/500000)⟩, ⟨4,9,true,(472333/1000000)⟩, ⟨4,10,true,(83471/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(527991/1000000)), ((31/251),(31657/55000)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((115471/250000),(12737/15625)), ((43301/200000),(559819/1000000)), ((161261/500000),(611513/1000000)), ((6057/12500),(156699/200000)), ((83471/100000),1), ((31/251),(436101/1000000)), ((31/251),(53371/200000)), ((149711/200000),1)]
def cutGroup3 : List Cut := [⟨6,6,true,(115471/250000)⟩, ⟨7,8,true,(161261/500000)⟩, ⟨9,6,false,(12737/15625)⟩, ⟨10,5,true,(603531/1000000)⟩, ⟨11,0,false,(527991/1000000)⟩, ⟨12,4,true,(603531/1000000)⟩, ⟨13,9,true,(6057/12500)⟩, ⟨14,2,true,(603531/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(527991/1000000)), ((31/251),(31657/55000)), ((603531/1000000),(220/251)), ((619823/1000000),(220/251)), ((603531/1000000),(220/251)), ((603531/1000000),(220/251)), ((469883/1000000),(12737/15625)), ((43301/200000),(559819/1000000)), ((161261/500000),(117841/200000)), ((248513/500000),(156699/200000)), ((855039/1000000),1), ((31/251),(106471/250000)), ((31/251),(66019/250000)), ((765501/1000000),1)]
def cutGroup4 : List Cut := [⟨0,11,false,(106471/250000)⟩, ⟨1,3,true,(619823/1000000)⟩, ⟨1,12,false,(66019/250000)⟩, ⟨2,13,true,(765501/1000000)⟩, ⟨4,8,false,(117841/200000)⟩, ⟨4,9,true,(248513/500000)⟩, ⟨4,10,true,(855039/1000000)⟩, ⟨6,6,true,(469883/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨7,8,true,(66957/200000)⟩, ⟨9,6,false,(80887/100000)⟩, ⟨10,5,true,(619823/1000000)⟩, ⟨11,0,false,(524323/1000000)⟩, ⟨12,4,true,(619823/1000000)⟩, ⟨13,9,true,(517819/1000000)⟩, ⟨14,2,true,(619823/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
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
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.BoundsRppmmmpmp
