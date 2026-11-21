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

/-! The scalar contradiction of the CR/FS route Rppmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmmp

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

def facts : List SFact := [Bracket.fact (7,2,8) true, Bracket.fact (1,8,7) true, Bracket.fact (8,0,7) false, Bracket.fact (8,9,7) false, Bracket.fact (3,5,7) true, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,2,9) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (4,6,9) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb12 := (Bracket.fact (7,2,1) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 5) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 2 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (8,5,7)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (3,5,7) true
    change 0 < sarea (W 3) (W 5) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb14 := (Bracket.fact (8,9,7) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb14
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht14⟩
    have hl := p.domain.triangle_checked (t := (0,3,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
          [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((35881091/62750000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb15 := (Bracket.fact (8,0,7) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    have hp : InTriangle (W 6) (W 8) (W 1) (W 3) := ⟨Bracket.read_sound (b := (8,1,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 1) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (1,8,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (7,2,8) true) :=
    Plucker.infer_sound (p := ⟨7,0,2,3,8⟩) ht16
      (by decide : Plucker.infer ⟨7,0,2,3,8⟩ tb16 = some (Bracket.fact (7,2,8) true))
  let tb17 := (Bracket.fact (7,2,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨489, false, (11022047447/15750250000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (709469130523/1255000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (23154148483/55000000000)⟩, ⟨124, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (10113378357/12600200000)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨123, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (2590003159/15750250000)⟩, ⟨39, true, (439819329103/3137500000000)⟩, ⟨38, true, (279/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (11022047447/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((11022047447/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11991/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11991/25000))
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
    cap_seed hs (3,1,9) false (709469130523/1255000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((709469130523/1255000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (3,4,8) false (5759397/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5759397/15687500))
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
    cap_seed hs (2,1,9) false (23154148483/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((23154148483/55000000000))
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
    cap_seed hs (0,3,9) true (10113378357/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10113378357/12600200000))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (13009/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13009/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (2590003159/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2590003159/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (439819329103/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-439819329103/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,7,8⟩
def clause : Clause := [[(-1,[34, 78]), (1,[37, 48]), (-1,[38, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (1,[36, 347]), (-1,[37, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(1,[34, 147]), (-1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,7,9⟩
def clause : Clause := [[(1,[34, 479]), (-1,[47, 349]), (-1,[49, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 0 1 8 9
def clause : Clause := [[(-1,[18, 349]), (-1,[189, 34]), (1,[89, 134]), (-1,[19, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 3 4 1 9
def clause : Clause := [[(-1,[134, 679]), (-1,[149, 367]), (-1,[139, 467]), (1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 4 9
def clause : Clause := [[(1,[34, 689]), (-1,[349, 68]), (-1,[49, 368]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 0 3 4 7
def clause : Clause := [[(-1,[34, 789]), (-1,[347, 89]), (-1,[47, 389]), (1,[37, 489])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (1,[137, 489]), (-1,[347, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportQuad (4,0,2,3) [6, 7] true 1
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(-1,[346, 379]), (1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨9,3,1,7,8⟩
def clause : Clause := [[(-1,[139, 789]), (1,[379, 189]), (-1,[389, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 3 4 9
def clause : Clause := [[(-1,[34, 679]), (1,[349, 67]), (-1,[49, 367]), (-1,[39, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (6,0,1,9,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (1,6,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨0,3,1,7,8⟩
def clause : Clause := [[(-1,[13, 78]), (1,[37, 18]), (-1,[38, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,5,6,9⟩
def clause : Clause := [[(1,[15, 169]), (-1,[16, 159]), (-1,[19, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(1,[37, 147]), (-1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (1,[78, 379]), (-1,[79, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(-1,[367, 49]), (-1,[679, 34]), (1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(1,[134, 79]), (-1,[149, 37]), (-1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 7 0 4 1 9
def clause : Clause := [[(-1,[14, 379]), (-1,[149, 37]), (-1,[19, 347]), (1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (-1,[139, 47]), (-1,[19, 347]), (1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 7 3 4 6 8
def clause : Clause := [[(-1,[346, 178]), (1,[468, 137]), (-1,[368, 147]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 9 0 3 4 6
def clause : Clause := [[(1,[34, 169]), (-1,[346, 19]), (-1,[46, 139]), (-1,[36, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 9 3 4 1 7
def clause : Clause := [[(-1,[134, 679]), (-1,[147, 369]), (1,[137, 469]), (-1,[347, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,6,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,4,1,6,9⟩
def clause : Clause := [[(1,[14, 69]), (-1,[46, 19]), (-1,[49, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (-1,[347, 139]), (1,[349, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,3,4,7,9⟩
def clause : Clause := [[(-1,[346, 679]), (-1,[367, 469]), (1,[369, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (1,[67, 379]), (-1,[79, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,3,4,6,9⟩
def clause : Clause := [[(-1,[347, 679]), (-1,[367, 479]), (1,[379, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(-1,[139, 679]), (-1,[369, 179]), (1,[379, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 3 4 6 7 9
def clause : Clause := [[(-1,[467, 39]), (-1,[679, 34]), (-1,[479, 36]), (1,[469, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(1,[137, 48]), (-1,[178, 34]), (-1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 1 3 4 6 9
def clause : Clause := [[(-1,[346, 19]), (-1,[469, 13]), (-1,[369, 14]), (1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 1 3 4 7 9
def clause : Clause := [[(-1,[347, 19]), (-1,[479, 13]), (-1,[379, 14]), (1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 0 6 3 1 7 8
def clause : Clause := [[(-1,[137, 68]), (-1,[178, 36]), (-1,[378, 16]), (1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 3 7 8 9
def clause : Clause := [[(-1,[378, 69]), (-1,[789, 36]), (1,[389, 67]), (-1,[379, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 6 4 7 8 9
def clause : Clause := [[(-1,[478, 69]), (-1,[789, 46]), (1,[489, 67]), (-1,[479, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 4 0 7 8 9
def clause : Clause := [[(1,[78, 349]), (-1,[789, 34]), (-1,[89, 347]), (-1,[79, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 1 0 7 8 9
def clause : Clause := [[(-1,[78, 139]), (-1,[789, 13]), (1,[89, 137]), (-1,[79, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 6 0 4 7 8
def clause : Clause := [[(-1,[47, 368]), (1,[478, 36]), (-1,[78, 346]), (-1,[48, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 6 0 7 8 9
def clause : Clause := [[(1,[78, 369]), (-1,[789, 36]), (-1,[89, 367]), (-1,[79, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 6 0 3 4 7
def clause : Clause := [[(-1,[34, 167]), (-1,[347, 16]), (-1,[47, 136]), (1,[37, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 6 4 7 8 9
def clause : Clause := [[(-1,[478, 169]), (-1,[789, 146]), (1,[489, 167]), (-1,[479, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 7 0 3 6 9
def clause : Clause := [[(-1,[36, 179]), (-1,[369, 17]), (1,[69, 137]), (-1,[39, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 3 1 9
def clause : Clause := [[(-1,[13, 689]), (-1,[139, 68]), (-1,[19, 368]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(1,[14, 689]), (1,[149, 68]), (-1,[19, 468]), (-1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 6 9 0 3 4 7
def clause : Clause := [[(-1,[34, 679]), (-1,[347, 69]), (-1,[47, 369]), (1,[37, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 6 9 0 3 1 7
def clause : Clause := [[(-1,[13, 679]), (1,[137, 69]), (-1,[17, 369]), (-1,[37, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 9 0 4 1 7
def clause : Clause := [[(1,[14, 679]), (1,[147, 69]), (-1,[17, 469]), (-1,[47, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 6 9 3 4 7 8
def clause : Clause := [[(-1,[347, 689]), (-1,[478, 369]), (1,[378, 469]), (-1,[348, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(-1,[147, 689]), (-1,[178, 469]), (1,[478, 169]), (1,[148, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 7 8 0 4 1 9
def clause : Clause := [[(-1,[14, 789]), (-1,[149, 78]), (-1,[19, 478]), (1,[49, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,0,2,3) [6, 7] true 1 (by decide +kernel) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 31, 25], ⟨347, false, (32123/50000)⟩⟩, ⟨.polynomial 0, [7, 39, 26], ⟨379, false, (22823/50000)⟩⟩, ⟨.polynomial 1, [58, 52, 57, 56, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [57, 51, 55, 54, 18], ⟨49, true, (3123/31250)⟩⟩, ⟨.polynomial 3, [58, 50, 1, 0, 17], ⟨14, true, (93619/1000000)⟩⟩, ⟨.polynomial 4, [59, 49, 58, 54, 16], ⟨37, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [60, 40, 0, 45, 5], ⟨36, true, (3683/31250)⟩⟩, ⟨.polynomial 6, [2, 45, 56, 47, 23], ⟨147, true, (13563/125000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (13563/125000)⟩, ⟨36, true, (3683/31250)⟩, ⟨37, true, (120173/1000000)⟩, ⟨14, true, (93619/1000000)⟩, ⟨49, true, (3123/31250)⟩, ⟨13, true, (106073/1000000)⟩, ⟨379, false, (22823/50000)⟩, ⟨347, false, (32123/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 35, 3, 44, 16], ⟨49, true, (147763/1000000)⟩⟩, ⟨.polynomial 8, [58, 45, 0, 47, 25], ⟨479, true, (126583/1000000)⟩⟩, ⟨.polynomial 9, [65, 37, 56, 52, 19], ⟨14, true, (135497/1000000)⟩⟩, ⟨.polynomial 10, [8, 38, 57, 51, 23], ⟨139, true, (19763/200000)⟩⟩, ⟨.polynomial 11, [9, 36, 58, 47, 15], ⟨15, true, (102429/1000000)⟩⟩, ⟨.polynomial 12, [51, 31, 45, 3, 11], ⟨478, true, (67107/500000)⟩⟩, ⟨.polynomial 13, [50, 38, 2, 42, 18], ⟨149, true, (48959/500000)⟩⟩, ⟨.polynomial 14, [47, 6, 33, 69, 45, 64, 26], ⟨379, true, (87461/500000)⟩⟩]
def state1 : List Endpoint := [⟨379, true, (87461/500000)⟩, ⟨149, true, (48959/500000)⟩, ⟨478, true, (67107/500000)⟩, ⟨15, true, (102429/1000000)⟩, ⟨139, true, (19763/200000)⟩, ⟨14, true, (135497/1000000)⟩, ⟨479, true, (126583/1000000)⟩, ⟨49, true, (147763/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [48, 7, 34, 70, 46, 65, 14], ⟨48, true, (288557/1000000)⟩⟩, ⟨.polynomial 15, [56, 61, 51, 0, 55, 62, 31], ⟨467, true, (107433/1000000)⟩⟩, ⟨.polynomial 16, [72, 59, 54, 73, 9, 61, 28], ⟨39, true, (162951/1000000)⟩⟩, ⟨.polynomial 17, [66, 55, 40, 73, 65, 56, 27], ⟨89, true, (7857/50000)⟩⟩, ⟨.polynomial 18, [74, 44, 56, 7, 1, 49, 25], ⟨49, true, (1777/10000)⟩⟩, ⟨.polynomial 19, [61, 40, 6, 55, 9, 3, 27], ⟨167, true, (6357/62500)⟩⟩, ⟨.polynomial 20, [62, 67, 11, 55, 19, 48, 38], ⟨168, true, (104131/1000000)⟩⟩, ⟨.polynomial 21, [59, 68, 2, 56, 4, 49, 39], ⟨689, true, (115159/1000000)⟩⟩]
def state2 : List Endpoint := [⟨689, true, (115159/1000000)⟩, ⟨168, true, (104131/1000000)⟩, ⟨167, true, (6357/62500)⟩, ⟨49, true, (1777/10000)⟩, ⟨89, true, (7857/50000)⟩, ⟨39, true, (162951/1000000)⟩, ⟨467, true, (107433/1000000)⟩, ⟨48, true, (288557/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [78, 42, 3, 56, 5, 10, 30], ⟨78, true, (41037/250000)⟩⟩, ⟨.polynomial 23, [79, 47, 14, 9, 22, 15, 33], ⟨79, true, (28999/250000)⟩⟩, ⟨.polynomial 24, [80, 44, 64, 6, 75, 56, 26], ⟨37, true, (38391/200000)⟩⟩, ⟨.polynomial 25, [67, 45, 19, 57, 65, 48, 27], ⟨137, true, (34513/200000)⟩⟩, ⟨.polynomial 26, [21, 73, 61], ⟨38, true, (18991/62500)⟩⟩, ⟨.polynomial 27, [78, 4, 15], ⟨48, true, (195681/500000)⟩⟩, ⟨.polynomial 28, [69, 64, 12], ⟨347, true, (293433/1000000)⟩⟩, ⟨.polynomial 29, [37, 15, 21], ⟨347, false, (105391/200000)⟩⟩]
def state3 : List Endpoint := [⟨347, false, (105391/200000)⟩, ⟨347, true, (293433/1000000)⟩, ⟨48, true, (195681/500000)⟩, ⟨38, true, (18991/62500)⟩, ⟨137, true, (34513/200000)⟩, ⟨37, true, (38391/200000)⟩, ⟨79, true, (28999/250000)⟩, ⟨78, true, (41037/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [1, 38, 16], ⟨479, false, (72021/200000)⟩⟩, ⟨.polynomial 30, [25, 15, 11], ⟨146, true, (317649/1000000)⟩⟩, ⟨.polynomial 31, [16, 24, 53], ⟨469, true, (40877/125000)⟩⟩, ⟨.polynomial 32, [89, 52], ⟨234, true, (130401/1000000)⟩⟩, ⟨.polynomial 33, [0], ⟨123, true, (130401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [53, 6, 86, 10, 34, 45], ⟨137, false, (216939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, false⟩, [54, 7, 87, 11, 19, 44], ⟨379, false, (97021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [55, 8, 88, 12, 28, 79], ⟨147, true, (31207/250000)⟩⟩]
def state4 : List Endpoint := [⟨147, true, (31207/250000)⟩, ⟨379, false, (97021/250000)⟩, ⟨137, false, (216939/500000)⟩, ⟨123, true, (130401/1000000)⟩, ⟨234, true, (130401/1000000)⟩, ⟨469, true, (40877/125000)⟩, ⟨146, true, (317649/1000000)⟩, ⟨479, false, (72021/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨147, true, (31207/250000)⟩, ⟨379, false, (97021/250000)⟩, ⟨137, false, (216939/500000)⟩, ⟨123, true, (130401/1000000)⟩, ⟨469, true, (40877/125000)⟩, ⟨146, true, (317649/1000000)⟩, ⟨479, false, (72021/200000)⟩, ⟨347, false, (105391/200000)⟩, ⟨347, true, (293433/1000000)⟩, ⟨48, true, (195681/500000)⟩, ⟨38, true, (18991/62500)⟩, ⟨137, true, (34513/200000)⟩, ⟨37, true, (38391/200000)⟩, ⟨79, true, (28999/250000)⟩, ⟨78, true, (41037/250000)⟩, ⟨689, true, (115159/1000000)⟩, ⟨168, true, (104131/1000000)⟩, ⟨49, true, (1777/10000)⟩, ⟨39, true, (162951/1000000)⟩, ⟨467, true, (107433/1000000)⟩, ⟨379, true, (87461/500000)⟩, ⟨149, true, (48959/500000)⟩, ⟨139, true, (19763/200000)⟩, ⟨14, true, (135497/1000000)⟩, ⟨36, true, (3683/31250)⟩, ⟨13, true, (106073/1000000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨149, false, (11991/25000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (709469130523/1255000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (23154148483/55000000000)⟩, ⟨124, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 28, 29, 33, 37, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 54, 56, 57, 58, 60, 63, 64, 66, 68, 69, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 85, 86, 89, 94, 95, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [38, 8, 59, 12, 9, 52], ⟨478, true, (14779/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,9, false⟩, [39, 9, 60, 13, 18, 52], ⟨479, true, (139649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [40, 10, 61, 14, 60, 24, 23], ⟨179, true, (94777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [40, 51, 60, 27, 16, 23, 43], ⟨679, true, (6879/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [11, 23, 53, 57, 58, 15], ⟨136, true, (19117/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [12, 24, 54, 58, 56, 25], ⟨369, true, (19169/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,7, false⟩, [13, 25, 55, 59, 8, 6], ⟨167, false, (129351/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [14, 26, 56, 60, 29, 28, 4], ⟨169, true, (48077/500000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (48077/500000)⟩, ⟨167, false, (129351/500000)⟩, ⟨369, true, (19169/125000)⟩, ⟨136, true, (19117/125000)⟩, ⟨679, true, (6879/62500)⟩, ⟨179, true, (94777/1000000)⟩, ⟨479, true, (139649/1000000)⟩, ⟨478, true, (14779/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [39, 12, 2, 61, 39], ⟨469, false, (145527/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [40, 7, 29, 17, 34, 32, 67], ⟨17, true, (6511/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,9, false⟩, [41, 8, 30, 18, 39, 37], ⟨179, false, (86749/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [2, 7, 9, 30, 65, 6, 33], ⟨137, true, (44867/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [38, 52, 10, 11, 72, 22, 30], ⟨37, true, (130821/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [39, 53, 11, 12, 18, 29, 5], ⟨167, true, (127181/1000000)⟩⟩, ⟨.polynomial 34, [52, 1, 73], ⟨347, false, (120229/250000)⟩⟩, ⟨.polynomial 35, [74, 29, 14], ⟨48, true, (202469/500000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (202469/500000)⟩, ⟨347, false, (120229/250000)⟩, ⟨167, true, (127181/1000000)⟩, ⟨37, true, (130821/500000)⟩, ⟨137, true, (44867/200000)⟩, ⟨179, false, (86749/250000)⟩, ⟨17, true, (6511/62500)⟩, ⟨469, false, (145527/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [64, 10, 31], ⟨389, true, (361511/1000000)⟩⟩, ⟨.polynomial 1, [79, 40, 78, 77, 56], ⟨13, true, (111801/1000000)⟩⟩, ⟨.polynomial 37, [78, 40, 0, 69, 51], ⟨39, true, (166763/1000000)⟩⟩, ⟨.polynomial 5, [79, 68, 6, 72, 4], ⟨36, true, (92401/500000)⟩⟩, ⟨.polynomial 38, [74, 69, 73, 8, 5], ⟨136, true, (44397/250000)⟩⟩, ⟨.polynomial 39, [74, 41, 72, 70, 6], ⟨369, true, (5251/31250)⟩⟩, ⟨.polynomial 7, [82, 43, 45, 73, 55], ⟨49, true, (36963/200000)⟩⟩, ⟨.polynomial 8, [82, 74, 0, 31, 61], ⟨479, true, (142147/1000000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (142147/1000000)⟩, ⟨49, true, (36963/200000)⟩, ⟨369, true, (5251/31250)⟩, ⟨136, true, (44397/250000)⟩, ⟨36, true, (92401/500000)⟩, ⟨39, true, (166763/1000000)⟩, ⟨13, true, (111801/1000000)⟩, ⟨389, true, (361511/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 8, [62, 30, 83, 75, 32], ⟨49, false, (402727/500000)⟩⟩, ⟨.polynomial 9, [86, 46, 83, 81, 59], ⟨14, true, (17073/125000)⟩⟩, ⟨.polynomial 11, [8, 69, 84, 76, 55], ⟨15, true, (103371/1000000)⟩⟩, ⟨.polynomial 12, [35, 67, 74, 3, 28], ⟨478, true, (172509/1000000)⟩⟩, ⟨.polynomial 40, [9, 49, 86, 79, 3], ⟨139, true, (25101/250000)⟩⟩, ⟨.polynomial 13, [80, 72, 0, 74, 59], ⟨149, true, (19623/200000)⟩⟩, ⟨.polynomial 41, [1, 70, 13, 27, 31], ⟨189, true, (28087/250000)⟩⟩, ⟨.polynomial 14, [78, 8, 71, 91, 14, 90, 67], ⟨379, true, (99421/500000)⟩⟩]
def state8 : List Endpoint := [⟨379, true, (99421/500000)⟩, ⟨189, true, (28087/250000)⟩, ⟨149, true, (19623/200000)⟩, ⟨139, true, (25101/250000)⟩, ⟨478, true, (172509/1000000)⟩, ⟨15, true, (103371/1000000)⟩, ⟨14, true, (17073/125000)⟩, ⟨49, false, (402727/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨379, true, (99421/500000)⟩, ⟨189, true, (28087/250000)⟩, ⟨149, true, (19623/200000)⟩, ⟨139, true, (25101/250000)⟩, ⟨478, true, (172509/1000000)⟩, ⟨15, true, (103371/1000000)⟩, ⟨14, true, (17073/125000)⟩, ⟨479, true, (142147/1000000)⟩, ⟨49, true, (36963/200000)⟩, ⟨369, true, (5251/31250)⟩, ⟨136, true, (44397/250000)⟩, ⟨36, true, (92401/500000)⟩, ⟨13, true, (111801/1000000)⟩, ⟨48, true, (202469/500000)⟩, ⟨347, false, (120229/250000)⟩, ⟨167, true, (127181/1000000)⟩, ⟨37, true, (130821/500000)⟩, ⟨179, false, (86749/250000)⟩, ⟨17, true, (6511/62500)⟩, ⟨167, false, (129351/500000)⟩, ⟨679, true, (6879/62500)⟩, ⟨179, true, (94777/1000000)⟩, ⟨147, true, (31207/250000)⟩, ⟨123, true, (130401/1000000)⟩, ⟨347, true, (293433/1000000)⟩, ⟨78, true, (41037/250000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (23154148483/55000000000)⟩, ⟨124, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (1614241919/3125000000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨129, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 25, 28, 29, 32, 35, 40, 46, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [51, 25, 47, 13, 24, 55, 35], ⟨467, true, (140281/1000000)⟩⟩, ⟨.polynomial 16, [59, 54, 50, 60, 9, 24, 34], ⟨39, true, (174769/1000000)⟩⟩, ⟨.polynomial 42, [60, 22, 10, 49, 0, 1, 31], ⟨67, true, (7127/50000)⟩⟩, ⟨.polynomial 20, [55, 58, 9, 49, 15, 45, 39], ⟨168, true, (10489/100000)⟩⟩, ⟨.polynomial 21, [53, 59, 12, 50, 2, 46, 40], ⟨689, true, (58633/500000)⟩⟩, ⟨.polynomial 22, [63, 43, 13, 50, 3, 9, 34], ⟨78, true, (88269/500000)⟩⟩, ⟨.polynomial 23, [64, 27, 12, 6, 18, 13, 37], ⟨79, true, (388/3125)⟩⟩, ⟨.polynomial 26, [18, 62, 53], ⟨38, true, (185401/500000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (185401/500000)⟩, ⟨79, true, (388/3125)⟩, ⟨78, true, (88269/500000)⟩, ⟨689, true, (58633/500000)⟩, ⟨168, true, (10489/100000)⟩, ⟨67, true, (7127/50000)⟩, ⟨39, true, (174769/1000000)⟩, ⟨467, true, (140281/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [65, 5, 7], ⟨46, true, (375821/1000000)⟩⟩, ⟨.polynomial 27, [66, 3, 13], ⟨48, true, (442047/1000000)⟩⟩, ⟨.polynomial 28, [61, 57, 9], ⟨347, true, (326281/1000000)⟩⟩, ⟨.polynomial 44, [62, 40, 20], ⟨469, false, (141857/250000)⟩⟩, ⟨.polynomial 30, [34, 11, 27], ⟨146, true, (39229/100000)⟩⟩, ⟨.polynomial 31, [12, 20, 33], ⟨469, true, (98123/250000)⟩⟩, ⟨.polynomial 45, [5, 2], ⟨69, true, (41841/250000)⟩⟩, ⟨.polynomial 46, [34, 32], ⟨169, false, (78299/200000)⟩⟩]
def state10 : List Endpoint := [⟨169, false, (78299/200000)⟩, ⟨69, true, (41841/250000)⟩, ⟨469, true, (98123/250000)⟩, ⟨146, true, (39229/100000)⟩, ⟨469, false, (141857/250000)⟩, ⟨347, true, (326281/1000000)⟩, ⟨48, true, (442047/1000000)⟩, ⟨46, true, (375821/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [52, 5, 73, 32, 52], ⟨37, false, (416277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,8, true⟩, [53, 6, 74, 33, 9, 51], ⟨78, false, (33387/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [54, 7, 75, 34, 30, 49], ⟨137, false, (196507/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,8, true⟩, [55, 8, 76, 35, 54, 49], ⟨378, false, (17763/40000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, false⟩, [56, 9, 77, 36, 18, 49], ⟨379, false, (68899/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,1, false⟩, [57, 10, 78, 37, 27, 73], ⟨147, true, (130579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [58, 11, 79, 38, 12, 72], ⟨478, true, (22871/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,9, false⟩, [59, 12, 80, 39, 31, 72], ⟨479, true, (149413/1000000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (149413/1000000)⟩, ⟨478, true, (22871/125000)⟩, ⟨147, true, (130579/1000000)⟩, ⟨379, false, (68899/200000)⟩, ⟨378, false, (17763/40000)⟩, ⟨137, false, (196507/500000)⟩, ⟨78, false, (33387/100000)⟩, ⟨37, false, (416277/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [60, 13, 81, 40, 29, 72, 68], ⟨157, true, (9729/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [60, 71, 80, 36, 18, 25, 63], ⟨679, true, (57641/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 1,9, true⟩, [60, 3, 20, 83, 82, 28, 27], ⟨179, true, (24147/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 26, 74, 78, 39, 33, 45], ⟨16, true, (112667/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [42, 27, 75, 79, 11, 85], ⟨67, false, (237293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [43, 28, 76, 80, 78, 29], ⟨369, true, (86329/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,4, false⟩, [59, 16, 0, 81, 66, 38], ⟨46, false, (546877/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,9, true⟩, [60, 17, 1, 82, 60], ⟨469, false, (281401/500000)⟩⟩]
def state12 : List Endpoint := [⟨469, false, (281401/500000)⟩, ⟨46, false, (546877/1000000)⟩, ⟨369, true, (86329/500000)⟩, ⟨67, false, (237293/1000000)⟩, ⟨16, true, (112667/1000000)⟩, ⟨179, true, (24147/250000)⟩, ⟨679, true, (57641/500000)⟩, ⟨157, true, (9729/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 4,1, true⟩, [61, 8, 32, 21, 63, 34], ⟨147, false, (282283/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 1,9, true⟩, [13, 72, 79, 80, 36, 6, 34], ⟨169, true, (100687/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 8, 10, 33, 40, 6, 90], ⟨17, true, (26787/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [3, 9, 11, 34, 87, 45, 38], ⟨137, true, (60621/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [62, 74, 12, 13, 94, 28, 34], ⟨37, true, (142813/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,6, false⟩, [63, 75, 13, 14, 28, 92, 22], ⟨67, true, (37507/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [64, 76, 14, 15, 25, 34, 4], ⟨167, true, (8771/62500)⟩⟩, ⟨.polynomial 34, [2, 96, 28], ⟨34, true, (704907/1000000)⟩⟩]
def state13 : List Endpoint := [⟨34, true, (704907/1000000)⟩, ⟨167, true, (8771/62500)⟩, ⟨67, true, (37507/250000)⟩, ⟨37, true, (142813/500000)⟩, ⟨137, true, (60621/250000)⟩, ⟨17, true, (26787/250000)⟩, ⟨169, true, (100687/1000000)⟩, ⟨147, false, (282283/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨34, true, (704907/1000000)⟩, ⟨167, true, (8771/62500)⟩, ⟨67, true, (37507/250000)⟩, ⟨37, true, (142813/500000)⟩, ⟨137, true, (60621/250000)⟩, ⟨17, true, (26787/250000)⟩, ⟨147, false, (282283/1000000)⟩, ⟨469, false, (281401/500000)⟩, ⟨46, false, (546877/1000000)⟩, ⟨369, true, (86329/500000)⟩, ⟨67, false, (237293/1000000)⟩, ⟨16, true, (112667/1000000)⟩, ⟨179, true, (24147/250000)⟩, ⟨679, true, (57641/500000)⟩, ⟨157, true, (9729/62500)⟩, ⟨478, true, (22871/125000)⟩, ⟨147, true, (130579/1000000)⟩, ⟨379, false, (68899/200000)⟩, ⟨137, false, (196507/500000)⟩, ⟨78, false, (33387/100000)⟩, ⟨37, false, (416277/1000000)⟩, ⟨169, false, (78299/200000)⟩, ⟨347, true, (326281/1000000)⟩, ⟨38, true, (185401/500000)⟩, ⟨78, true, (88269/500000)⟩, ⟨689, true, (58633/500000)⟩, ⟨467, true, (140281/1000000)⟩, ⟨379, true, (99421/500000)⟩, ⟨149, true, (19623/200000)⟩, ⟨14, true, (17073/125000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (23154148483/55000000000)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨124, true, (13009/25000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 29, 32, 34, 35, 39, 40, 42, 46, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 89, 90, 91, 94, 95, 96, 97, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [39, 3, 55], ⟨347, false, (114233/250000)⟩⟩, ⟨.polynomial 47, [56, 3, 27], ⟨46, true, (383309/1000000)⟩⟩, ⟨.polynomial 35, [57, 26, 17], ⟨48, true, (226253/500000)⟩⟩, ⟨.polynomial 48, [25, 7, 19], ⟨134, true, (43709/62500)⟩⟩, ⟨.polynomial 36, [51, 13, 29], ⟨389, true, (95731/250000)⟩⟩, ⟨.polynomial 49, [19, 48, 6], ⟨156, true, (389/1000)⟩⟩, ⟨.polynomial 1, [63, 35, 62, 6, 46], ⟨13, true, (56709/500000)⟩⟩, ⟨.polynomial 50, [0, 31, 30, 12, 27], ⟨18, true, (71771/500000)⟩⟩]
def state14 : List Endpoint := [⟨18, true, (71771/500000)⟩, ⟨13, true, (56709/500000)⟩, ⟨156, true, (389/1000)⟩, ⟨389, true, (95731/250000)⟩, ⟨134, true, (43709/62500)⟩, ⟨48, true, (226253/500000)⟩, ⟨46, true, (383309/1000000)⟩, ⟨347, false, (114233/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [8, 56, 11, 59, 7], ⟨36, true, (50401/250000)⟩⟩, ⟨.polynomial 39, [60, 36, 58, 57, 8], ⟨369, true, (181721/1000000)⟩⟩, ⟨.polynomial 6, [49, 16, 65, 6, 32], ⟨14, false, (16361/31250)⟩⟩, ⟨.polynomial 7, [11, 39, 40, 60, 46], ⟨49, true, (187053/1000000)⟩⟩, ⟨.polynomial 8, [67, 61, 0, 34, 51], ⟨479, true, (150287/1000000)⟩⟩, ⟨.polynomial 9, [69, 41, 67, 65, 49], ⟨14, true, (136627/1000000)⟩⟩, ⟨.polynomial 10, [7, 42, 68, 10, 3], ⟨139, true, (145481/1000000)⟩⟩, ⟨.polynomial 51, [26, 59, 69, 9, 36], ⟨15, true, (119171/1000000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (119171/1000000)⟩, ⟨139, true, (145481/1000000)⟩, ⟨14, true, (136627/1000000)⟩, ⟨479, true, (150287/1000000)⟩, ⟨49, true, (187053/1000000)⟩, ⟨14, false, (16361/31250)⟩, ⟨369, true, (181721/1000000)⟩, ⟨36, true, (50401/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 52, [71, 20, 21, 38, 36], ⟨147, true, (34539/250000)⟩⟩, ⟨.polynomial 53, [20, 29, 22, 44, 35], ⟨79, true, (62203/500000)⟩⟩, ⟨.polynomial 54, [21, 59, 0, 64, 35], ⟨78, true, (177861/1000000)⟩⟩, ⟨.polynomial 54, [38, 36, 22, 60, 65], ⟨79, false, (158519/500000)⟩⟩, ⟨.polynomial 12, [42, 61, 66, 7, 37], ⟨478, true, (209797/1000000)⟩⟩, ⟨.polynomial 13, [70, 65, 6, 66, 53], ⟨149, true, (51841/500000)⟩⟩, ⟨.polynomial 41, [7, 63, 17, 34, 39], ⟨189, true, (36659/250000)⟩⟩, ⟨.polynomial 55, [71, 11, 36, 23, 13, 78, 31], ⟨379, true, (211307/1000000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (211307/1000000)⟩, ⟨189, true, (36659/250000)⟩, ⟨149, true, (51841/500000)⟩, ⟨478, true, (209797/1000000)⟩, ⟨79, false, (158519/500000)⟩, ⟨78, true, (177861/1000000)⟩, ⟨79, true, (62203/500000)⟩, ⟨147, true, (34539/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 56, [2, 27, 9, 79, 73, 29, 59], ⟨79, true, (67031/500000)⟩⟩, ⟨.polynomial 15, [76, 6, 73, 22, 47, 78, 63], ⟨467, true, (15559/100000)⟩⟩, ⟨.polynomial 57, [67, 22, 3, 48, 38, 76, 59], ⟨178, true, (147099/1000000)⟩⟩, ⟨.polynomial 58, [13, 3, 5, 30, 81, 49, 45], ⟨49, true, (226019/1000000)⟩⟩, ⟨.polynomial 59, [21, 15, 13, 83, 82, 50, 34], ⟨39, true, (3372/15625)⟩⟩, ⟨.polynomial 60, [80, 2, 76, 12, 79, 30, 47], ⟨468, true, (25177/250000)⟩⟩, ⟨.polynomial 61, [81, 84, 28, 15, 21, 8, 69], ⟨169, true, (51053/500000)⟩⟩, ⟨.polynomial 42, [31, 44, 3, 79, 2, 5, 64], ⟨67, true, (163991/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (163991/1000000)⟩, ⟨169, true, (51053/500000)⟩, ⟨468, true, (25177/250000)⟩, ⟨39, true, (3372/15625)⟩, ⟨49, true, (226019/1000000)⟩, ⟨178, true, (147099/1000000)⟩, ⟨467, true, (15559/100000)⟩, ⟨79, true, (67031/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨67, true, (163991/1000000)⟩, ⟨169, true, (51053/500000)⟩, ⟨468, true, (25177/250000)⟩, ⟨39, true, (3372/15625)⟩, ⟨49, true, (226019/1000000)⟩, ⟨467, true, (15559/100000)⟩, ⟨79, true, (67031/500000)⟩, ⟨379, true, (211307/1000000)⟩, ⟨189, true, (36659/250000)⟩, ⟨149, true, (51841/500000)⟩, ⟨478, true, (209797/1000000)⟩, ⟨79, false, (158519/500000)⟩, ⟨147, true, (34539/250000)⟩, ⟨15, true, (119171/1000000)⟩, ⟨139, true, (145481/1000000)⟩, ⟨14, true, (136627/1000000)⟩, ⟨479, true, (150287/1000000)⟩, ⟨369, true, (181721/1000000)⟩, ⟨36, true, (50401/250000)⟩, ⟨18, true, (71771/500000)⟩, ⟨13, true, (56709/500000)⟩, ⟨134, true, (43709/62500)⟩, ⟨347, false, (114233/250000)⟩, ⟨34, true, (704907/1000000)⟩, ⟨167, true, (8771/62500)⟩, ⟨37, true, (142813/500000)⟩, ⟨469, false, (281401/500000)⟩, ⟨67, false, (237293/1000000)⟩, ⟨679, true, (57641/500000)⟩, ⟨347, true, (326281/1000000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨348, false, (5759397/15687500)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 22, 23, 24, 25, 28, 31, 32, 33, 35, 39, 42, 45, 54, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [21, 49, 15, 45, 20, 2, 38], ⟨168, true, (21343/200000)⟩⟩, ⟨.polynomial 62, [22, 29, 13, 18, 30, 2, 27], ⟨137, true, (123527/500000)⟩⟩, ⟨.polynomial 22, [25, 42, 6, 46, 5, 12, 35], ⟨78, true, (209897/1000000)⟩⟩, ⟨.polynomial 26, [21, 52, 48], ⟨38, true, (96901/250000)⟩⟩, ⟨.polynomial 43, [55, 4, 9], ⟨46, true, (412581/1000000)⟩⟩, ⟨.polynomial 27, [56, 2, 15], ⟨48, true, (256347/500000)⟩⟩, ⟨.polynomial 63, [35, 4, 18], ⟨134, true, (711491/1000000)⟩⟩, ⟨.polynomial 28, [55, 53, 12], ⟨347, true, (34159/100000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (34159/100000)⟩, ⟨134, true, (711491/1000000)⟩, ⟨48, true, (256347/500000)⟩, ⟨46, true, (412581/1000000)⟩, ⟨38, true, (96901/250000)⟩, ⟨78, true, (209897/1000000)⟩, ⟨137, true, (123527/500000)⟩, ⟨168, true, (21343/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 44, [56, 41, 25], ⟨469, false, (553739/1000000)⟩⟩, ⟨.polynomial 29, [1, 16, 25], ⟨349, true, (43949/62500)⟩⟩, ⟨.polynomial 29, [2, 43, 17], ⟨479, false, (275563/1000000)⟩⟩, ⟨.polynomial 30, [23, 16, 35], ⟨146, true, (217041/500000)⟩⟩, ⟨.polynomial 31, [17, 28, 40], ⟨469, true, (421159/1000000)⟩⟩, ⟨.polynomial 45, [8, 4], ⟨69, true, (37851/200000)⟩⟩, ⟨.polynomial 64, [41, 25], ⟨69, false, (343859/1000000)⟩⟩, ⟨.polynomial 65, [28], ⟨13, true, (119171/1000000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (119171/1000000)⟩, ⟨69, false, (343859/1000000)⟩, ⟨69, true, (37851/200000)⟩, ⟨469, true, (421159/1000000)⟩, ⟨146, true, (217041/500000)⟩, ⟨479, false, (275563/1000000)⟩, ⟨349, true, (43949/62500)⟩, ⟨469, false, (553739/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [54, 64, 11, 34, 66, 30, 25], ⟨169, true, (121491/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [55, 9, 68, 42, 55], ⟨37, false, (50121/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,8, true⟩, [56, 10, 69, 43, 14, 54], ⟨78, false, (318203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [57, 11, 70, 44, 3, 54], ⟨137, false, (185947/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,8, true⟩, [58, 12, 71, 45, 57, 54], ⟨378, false, (2191/5000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, false⟩, [59, 13, 72, 46, 24, 54], ⟨379, false, (38667/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [60, 14, 73, 47, 16, 69], ⟨478, true, (219949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,9, false⟩, [61, 15, 74, 48, 27, 13], ⟨479, true, (85333/500000)⟩⟩]
def state20 : List Endpoint := [⟨479, true, (85333/500000)⟩, ⟨478, true, (219949/1000000)⟩, ⟨379, false, (38667/125000)⟩, ⟨378, false, (2191/5000)⟩, ⟨137, false, (185947/500000)⟩, ⟨78, false, (318203/1000000)⟩, ⟨37, false, (50121/125000)⟩, ⟨169, true, (121491/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [61, 69, 73, 42, 30, 31, 64], ⟨679, true, (118919/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 1,9, true⟩, [61, 2, 22, 76, 75, 34, 33], ⟨179, true, (51301/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,7, false⟩, [48, 31, 72, 74, 8, 77], ⟨67, false, (218821/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [49, 32, 73, 75, 20, 25], ⟨136, true, (195093/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,9, true⟩, [50, 33, 74, 76, 18, 35], ⟨369, true, (186127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,9, true⟩, [51, 34, 75, 77, 62, 18], ⟨469, false, (547311/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,7, false⟩, [52, 35, 76, 78, 10, 42], ⟨167, false, (192391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,4, false⟩, [64, 18, 2, 79, 69, 35], ⟨46, false, (132167/250000)⟩⟩]
def state21 : List Endpoint := [⟨46, false, (132167/250000)⟩, ⟨167, false, (192391/1000000)⟩, ⟨469, false, (547311/1000000)⟩, ⟨369, true, (186127/1000000)⟩, ⟨136, true, (195093/1000000)⟩, ⟨67, false, (218821/1000000)⟩, ⟨179, true, (51301/500000)⟩, ⟨679, true, (118919/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [65, 8, 39, 24, 16, 47, 82], ⟨17, true, (54759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 4,1, true⟩, [66, 9, 40, 25, 68, 42], ⟨147, false, (24879/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [13, 75, 79, 80, 18, 1, 53], ⟨16, true, (118787/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 3,1, true⟩, [5, 10, 11, 40, 28, 7, 49], ⟨137, true, (283933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [66, 76, 12, 13, 59, 32, 39], ⟨37, true, (322703/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [67, 77, 13, 14, 52, 56, 87], ⟨17, true, (111123/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,6, false⟩, [68, 78, 14, 15, 33, 87, 24], ⟨67, true, (165723/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [69, 79, 15, 16, 27, 38, 22], ⟨167, true, (9679/62500)⟩⟩]
def state22 : List Endpoint := [⟨167, true, (9679/62500)⟩, ⟨67, true, (165723/1000000)⟩, ⟨17, true, (111123/1000000)⟩, ⟨37, true, (322703/1000000)⟩, ⟨137, true, (283933/1000000)⟩, ⟨16, true, (118787/1000000)⟩, ⟨147, false, (24879/100000)⟩, ⟨17, true, (54759/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨167, true, (9679/62500)⟩, ⟨67, true, (165723/1000000)⟩, ⟨17, true, (111123/1000000)⟩, ⟨37, true, (322703/1000000)⟩, ⟨137, true, (283933/1000000)⟩, ⟨16, true, (118787/1000000)⟩, ⟨147, false, (24879/100000)⟩, ⟨46, false, (132167/250000)⟩, ⟨167, false, (192391/1000000)⟩, ⟨469, false, (547311/1000000)⟩, ⟨136, true, (195093/1000000)⟩, ⟨67, false, (218821/1000000)⟩, ⟨179, true, (51301/500000)⟩, ⟨679, true, (118919/1000000)⟩, ⟨479, true, (85333/500000)⟩, ⟨379, false, (38667/125000)⟩, ⟨137, false, (185947/500000)⟩, ⟨78, false, (318203/1000000)⟩, ⟨37, false, (50121/125000)⟩, ⟨69, false, (343859/1000000)⟩, ⟨347, true, (34159/100000)⟩, ⟨38, true, (96901/250000)⟩, ⟨78, true, (209897/1000000)⟩, ⟨168, true, (21343/200000)⟩, ⟨49, true, (226019/1000000)⟩, ⟨467, true, (15559/100000)⟩, ⟨379, true, (211307/1000000)⟩, ⟨149, true, (51841/500000)⟩, ⟨147, true, (34539/250000)⟩, ⟨139, true, (145481/1000000)⟩, ⟨14, true, (136627/1000000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 32, 36, 37, 39, 44, 45, 47, 49, 52, 54, 55, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [3, 50, 20], ⟨34, true, (757293/1000000)⟩⟩, ⟨.polynomial 34, [39, 4, 51], ⟨347, false, (83971/200000)⟩⟩, ⟨.polynomial 47, [52, 3, 27], ⟨46, true, (414313/1000000)⟩⟩, ⟨.polynomial 48, [23, 7, 31], ⟨134, true, (763679/1000000)⟩⟩, ⟨.polynomial 66, [2, 51, 49], ⟨467, false, (46771/200000)⟩⟩, ⟨.polynomial 0, [25, 31, 19], ⟨349, true, (723563/1000000)⟩⟩, ⟨.polynomial 67, [16, 50, 29], ⟨138, true, (49351/125000)⟩⟩, ⟨.polynomial 68, [35, 32, 7], ⟨146, true, (44861/100000)⟩⟩]
def state23 : List Endpoint := [⟨146, true, (44861/100000)⟩, ⟨138, true, (49351/125000)⟩, ⟨349, true, (723563/1000000)⟩, ⟨467, false, (46771/200000)⟩, ⟨134, true, (763679/1000000)⟩, ⟨46, true, (414313/1000000)⟩, ⟨347, false, (83971/200000)⟩, ⟨34, true, (757293/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [33, 22, 21], ⟨469, true, (17807/40000)⟩⟩, ⟨.polynomial 1, [61, 39, 60, 8, 48], ⟨13, true, (30121/250000)⟩⟩, ⟨.polynomial 50, [0, 32, 31, 12, 28], ⟨18, true, (170489/1000000)⟩⟩, ⟨.polynomial 70, [8, 60, 35, 16, 30], ⟨14, true, (190133/1000000)⟩⟩, ⟨.polynomial 37, [11, 41, 2, 6, 47], ⟨39, true, (225157/1000000)⟩⟩, ⟨.polynomial 5, [12, 58, 16, 60, 11], ⟨36, true, (29903/125000)⟩⟩, ⟨.polynomial 71, [48, 30, 10, 40, 34], ⟨139, false, (214773/500000)⟩⟩, ⟨.polynomial 6, [3, 35, 65, 11, 53], ⟨147, true, (162729/1000000)⟩⟩]
def state24 : List Endpoint := [⟨147, true, (162729/1000000)⟩, ⟨139, false, (214773/500000)⟩, ⟨36, true, (29903/125000)⟩, ⟨39, true, (225157/1000000)⟩, ⟨14, true, (190133/1000000)⟩, ⟨18, true, (170489/1000000)⟩, ⟨13, true, (30121/250000)⟩, ⟨469, true, (17807/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 6, [54, 22, 66, 12, 36], ⟨14, false, (80129/200000)⟩⟩, ⟨.polynomial 7, [16, 44, 5, 11, 52], ⟨49, true, (12327/50000)⟩⟩, ⟨.polynomial 10, [8, 45, 67, 14, 3], ⟨14, true, (24303/125000)⟩⟩, ⟨.polynomial 10, [9, 46, 68, 15, 2], ⟨139, true, (208449/1000000)⟩⟩, ⟨.polynomial 72, [67, 20, 65, 12, 15], ⟨136, true, (23999/100000)⟩⟩, ⟨.polynomial 73, [68, 34, 66, 12, 16], ⟨369, true, (22433/100000)⟩⟩, ⟨.polynomial 53, [25, 34, 24, 48, 38], ⟨79, true, (152169/1000000)⟩⟩, ⟨.polynomial 74, [26, 36, 0, 68, 38], ⟨67, true, (84903/500000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (84903/500000)⟩, ⟨79, true, (152169/1000000)⟩, ⟨369, true, (22433/100000)⟩, ⟨136, true, (23999/100000)⟩, ⟨139, true, (208449/1000000)⟩, ⟨14, true, (24303/125000)⟩, ⟨49, true, (12327/50000)⟩, ⟨14, false, (80129/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 74, [27, 37, 1, 69, 35], ⟨379, true, (120023/500000)⟩⟩, ⟨.polynomial 54, [28, 65, 2, 68, 40], ⟨78, true, (29283/125000)⟩⟩, ⟨.polynomial 75, [46, 26, 71, 10, 21], ⟨137, true, (145461/500000)⟩⟩, ⟨.polynomial 76, [47, 39, 2, 11, 43], ⟨479, true, (199277/1000000)⟩⟩, ⟨.polynomial 77, [48, 41, 73, 0, 43], ⟨467, true, (191229/1000000)⟩⟩, ⟨.polynomial 12, [49, 69, 72, 1, 44], ⟨478, true, (282431/1000000)⟩⟩, ⟨.polynomial 78, [3, 70, 73, 42, 45], ⟨178, true, (180003/1000000)⟩⟩, ⟨.polynomial 79, [15, 44, 2, 43, 39], ⟨479, true, (101283/500000)⟩⟩]
def state26 : List Endpoint := [⟨479, true, (101283/500000)⟩, ⟨178, true, (180003/1000000)⟩, ⟨478, true, (282431/1000000)⟩, ⟨467, true, (191229/1000000)⟩, ⟨479, true, (199277/1000000)⟩, ⟨137, true, (145461/500000)⟩, ⟨78, true, (29283/125000)⟩, ⟨379, true, (120023/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨479, true, (101283/500000)⟩, ⟨178, true, (180003/1000000)⟩, ⟨478, true, (282431/1000000)⟩, ⟨467, true, (191229/1000000)⟩, ⟨78, true, (29283/125000)⟩, ⟨67, true, (84903/500000)⟩, ⟨369, true, (22433/100000)⟩, ⟨136, true, (23999/100000)⟩, ⟨139, true, (208449/1000000)⟩, ⟨14, true, (24303/125000)⟩, ⟨49, true, (12327/50000)⟩, ⟨36, true, (29903/125000)⟩, ⟨39, true, (225157/1000000)⟩, ⟨18, true, (170489/1000000)⟩, ⟨13, true, (30121/250000)⟩, ⟨138, true, (49351/125000)⟩, ⟨349, true, (723563/1000000)⟩, ⟨467, false, (46771/200000)⟩, ⟨134, true, (763679/1000000)⟩, ⟨34, true, (757293/1000000)⟩, ⟨167, true, (9679/62500)⟩, ⟨46, false, (132167/250000)⟩, ⟨167, false, (192391/1000000)⟩, ⟨469, false, (547311/1000000)⟩, ⟨67, false, (218821/1000000)⟩, ⟨179, true, (51301/500000)⟩, ⟨679, true, (118919/1000000)⟩, ⟨379, false, (38667/125000)⟩, ⟨137, false, (185947/500000)⟩, ⟨78, false, (318203/1000000)⟩, ⟨37, false, (50121/125000)⟩, ⟨347, true, (34159/100000)⟩, ⟨489, false, (11022047447/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (35881091/62750000)⟩, ⟨34, false, (13160246841/15750250000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 6, 8, 10, 11, 12, 13, 14, 18, 19, 21, 22, 25, 26, 27, 28, 31, 32, 39, 40, 41, 43, 44, 45, 47, 48, 49, 50, 52, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [16, 41, 8, 42, 34], ⟨149, true, (11511/100000)⟩⟩, ⟨.polynomial 80, [9, 27, 7, 26, 28], ⟨169, true, (154541/1000000)⟩⟩, ⟨.polynomial 81, [25, 32, 28, 21, 2, 13, 5], ⟨39, false, (211629/500000)⟩⟩, ⟨.polynomial 81, [6, 15, 29, 22, 3, 14, 33], ⟨469, true, (452833/1000000)⟩⟩, ⟨.polynomial 81, [7, 16, 30, 23, 4, 15, 27], ⟨37, true, (41469/125000)⟩⟩, ⟨.polynomial 82, [6, 24, 48, 14, 20, 55, 42], ⟨137, true, (37729/125000)⟩⟩, ⟨.polynomial 82, [7, 25, 49, 15, 21, 56, 34], ⟨48, true, (152783/250000)⟩⟩, ⟨.polynomial 55, [52, 17, 33, 26, 13, 57, 28], ⟨379, true, (126589/500000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (126589/500000)⟩, ⟨48, true, (152783/250000)⟩, ⟨137, true, (37729/125000)⟩, ⟨37, true, (41469/125000)⟩, ⟨469, true, (452833/1000000)⟩, ⟨39, false, (211629/500000)⟩, ⟨169, true, (154541/1000000)⟩, ⟨149, true, (11511/100000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [53, 18, 34, 27, 14, 58, 35], ⟨46, true, (108173/250000)⟩⟩, ⟨.polynomial 83, [56, 58, 5, 23, 15, 18, 44], ⟨16, true, (64471/500000)⟩⟩, ⟨.polynomial 84, [41, 59, 10, 24, 2, 19, 45], ⟨17, true, (127221/1000000)⟩⟩, ⟨.polynomial 85, [5, 59, 12, 22, 54, 1, 35], ⟨138, true, (489469/1000000)⟩⟩, ⟨.polynomial 86, [37, 23, 4, 2, 20, 17, 40], ⟨69, true, (124479/500000)⟩⟩, ⟨.polynomial 87, [56, 0, 53, 24, 5, 61, 37], ⟨389, true, (263349/500000)⟩⟩, ⟨.polynomial 88, [46, 38, 54, 5, 14, 62, 1], ⟨478, false, (47223/125000)⟩⟩, ⟨.polynomial 56, [14, 10, 23, 65, 31, 4, 51], ⟨79, true, (170709/1000000)⟩⟩]
def state28 : List Endpoint := [⟨79, true, (170709/1000000)⟩, ⟨478, false, (47223/125000)⟩, ⟨389, true, (263349/500000)⟩, ⟨69, true, (124479/500000)⟩, ⟨138, true, (489469/1000000)⟩, ⟨17, true, (127221/1000000)⟩, ⟨16, true, (64471/500000)⟩, ⟨46, true, (108173/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [63, 20, 61, 9, 47, 64, 54], ⟨467, true, (193053/1000000)⟩⟩, ⟨.polynomial 15, [34, 55, 64, 21, 62, 10, 48], ⟨68, false, (80651/500000)⟩⟩, ⟨.polynomial 89, [19, 30, 61, 67, 6, 2, 46], ⟨89, true, (100857/250000)⟩⟩, ⟨.polynomial 90, [9, 65, 67, 37, 32, 66, 58], ⟨168, true, (118327/1000000)⟩⟩, ⟨.polynomial 91, [60, 39, 1, 51, 4, 66, 55], ⟨78, true, (54103/200000)⟩⟩, ⟨.polynomial 92, [0, 29, 61, 35, 5, 9, 49], ⟨89, true, (406433/1000000)⟩⟩, ⟨.polynomial 93, [72, 66, 1, 69, 15, 67, 7], ⟨36, true, (239931/1000000)⟩⟩, ⟨.polynomial 94, [63, 0, 1, 68, 7, 67, 52], ⟨369, true, (119401/500000)⟩⟩]
def state29 : List Endpoint := [⟨369, true, (119401/500000)⟩, ⟨36, true, (239931/1000000)⟩, ⟨89, true, (406433/1000000)⟩, ⟨78, true, (54103/200000)⟩, ⟨168, true, (118327/1000000)⟩, ⟨89, true, (100857/250000)⟩, ⟨68, false, (80651/500000)⟩, ⟨467, true, (193053/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [33, 16, 23, 19, 73, 55, 52], ⟨49, true, (160233/500000)⟩⟩, ⟨.polynomial 95, [52, 58, 68, 24, 65, 43, 11], ⟨147, false, (12321/50000)⟩⟩, ⟨.polynomial 59, [40, 26, 34, 76, 75, 57, 0], ⟨39, true, (306629/1000000)⟩⟩, ⟨.polynomial 59, [41, 27, 35, 77, 76, 58, 24], ⟨147, true, (89259/500000)⟩⟩, ⟨.polynomial 96, [47, 48, 59, 18, 78, 35, 58], ⟨146, true, (114499/250000)⟩⟩, ⟨.polynomial 97, [31, 27, 69, 0, 29, 9, 61], ⟨167, true, (157487/1000000)⟩⟩, ⟨.polynomial 98, [7, 55, 6, 19, 3, 0, 58], ⟨69, true, (55547/200000)⟩⟩, ⟨.polynomial 60, [78, 32, 75, 3, 77, 1, 59], ⟨468, true, (64519/500000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (64519/500000)⟩, ⟨69, true, (55547/200000)⟩, ⟨167, true, (157487/1000000)⟩, ⟨146, true, (114499/250000)⟩, ⟨147, true, (89259/500000)⟩, ⟨39, true, (306629/1000000)⟩, ⟨147, false, (12321/50000)⟩, ⟨49, true, (160233/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨468, true, (64519/500000)⟩, ⟨69, true, (55547/200000)⟩, ⟨39, true, (306629/1000000)⟩, ⟨49, true, (160233/500000)⟩, ⟨369, true, (119401/500000)⟩, ⟨68, false, (80651/500000)⟩, ⟨467, true, (193053/1000000)⟩, ⟨478, false, (47223/125000)⟩, ⟨17, true, (127221/1000000)⟩, ⟨169, true, (154541/1000000)⟩, ⟨149, true, (11511/100000)⟩, ⟨478, true, (282431/1000000)⟩, ⟨139, true, (208449/1000000)⟩, ⟨14, true, (24303/125000)⟩, ⟨13, true, (30121/250000)⟩, ⟨34, true, (757293/1000000)⟩, ⟨167, false, (192391/1000000)⟩, ⟨469, false, (547311/1000000)⟩, ⟨67, false, (218821/1000000)⟩, ⟨679, true, (118919/1000000)⟩, ⟨137, false, (185947/500000)⟩, ⟨37, false, (50121/125000)⟩, ⟨347, true, (34159/100000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (3262110413/3937562500)⟩, ⟨789, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 5, 7, 8, 14, 15, 17, 21, 30, 31, 34, 40, 41, 46, 51, 54, 55, 56, 58, 60, 62, 63, 65, 67, 72, 76, 77, 78, 80, 81, 82] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 42, [24, 18, 3, 27, 2, 6, 19], ⟨34, false, (194009/250000)⟩⟩, ⟨.polynomial 42, [16, 20, 4, 28, 3, 7, 19], ⟨349, true, (818273/1000000)⟩⟩, ⟨.polynomial 42, [17, 21, 5, 29, 4, 8, 26], ⟨67, true, (21613/100000)⟩⟩, ⟨.polynomial 42, [27, 21, 18, 22, 5, 9, 30], ⟨49, false, (21527/62500)⟩⟩, ⟨.polynomial 42, [28, 22, 19, 23, 7, 31, 10], ⟨39, false, (159087/500000)⟩⟩, ⟨.polynomial 99, [1, 21, 15, 2, 35, 11, 24], ⟨14, false, (3941/20000)⟩⟩, ⟨.polynomial 99, [2, 22, 16, 3, 36, 12, 19], ⟨679, false, (60263/500000)⟩⟩, ⟨.polynomial 99, [3, 23, 20, 26, 37, 13, 4], ⟨149, false, (23311/200000)⟩⟩]
def state31 : List Endpoint := [⟨149, false, (23311/200000)⟩, ⟨679, false, (60263/500000)⟩, ⟨14, false, (3941/20000)⟩, ⟨39, false, (159087/500000)⟩, ⟨49, false, (21527/62500)⟩, ⟨67, true, (21613/100000)⟩, ⟨349, true, (818273/1000000)⟩, ⟨34, false, (194009/250000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 99, [21, 27, 18, 5, 38, 14, 24], ⟨49, true, (42851/125000)⟩⟩, ⟨.polynomial 21, [7, 38, 0, 35, 11, 9, 8], ⟨689, true, (190129/1000000)⟩⟩, ⟨.polynomial 100, [24, 0, 22, 39, 40, 36, 5], ⟨168, true, (40027/250000)⟩⟩, ⟨.polynomial 101, [41, 11, 2, 0, 3, 16, 5], ⟨689, true, (24403/100000)⟩⟩, ⟨.polynomial 102, [33, 29, 27, 31, 43, 16, 34], ⟨69, false, (62759/200000)⟩⟩, ⟨.polynomial 102, [28, 32, 35, 14, 44, 17, 30], ⟨37, true, (189231/500000)⟩⟩, ⟨.polynomial 102, [29, 33, 36, 15, 45, 18, 35], ⟨469, true, (516591/1000000)⟩⟩, ⟨.polynomial 103, [35, 2, 29, 34, 23, 19, 1], ⟨169, false, (95109/500000)⟩⟩]
def state32 : List Endpoint := [⟨169, false, (95109/500000)⟩, ⟨469, true, (516591/1000000)⟩, ⟨37, true, (189231/500000)⟩, ⟨69, false, (62759/200000)⟩, ⟨689, true, (24403/100000)⟩, ⟨168, true, (40027/250000)⟩, ⟨689, true, (190129/1000000)⟩, ⟨49, true, (42851/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 104, [24, 1, 47, 25, 10, 9, 3], ⟨147, true, (44889/250000)⟩⟩, ⟨.polynomial 105, [39, 5, 28, 21, 45, 36, 34], ⟨378, true, (295741/1000000)⟩⟩, ⟨.polynomial 106, [25, 2, 41, 11, 1, 6, 3], ⟨178, false, (14373/62500)⟩⟩, ⟨.polynomial 22, [34, 44, 10, 1, 21, 30, 43], ⟨78, true, (155959/500000)⟩⟩, ⟨.polynomial 107, [16, 1, 30, 0, 50, 31, 45], ⟨14, false, (91599/500000)⟩⟩]
def state33 : List Endpoint := [⟨14, false, (91599/500000)⟩, ⟨78, true, (155959/500000)⟩, ⟨178, false, (14373/62500)⟩, ⟨378, true, (295741/1000000)⟩, ⟨147, true, (44889/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  exact false_of_endpoints (index := areaIndex (0,4,1))
    (l := 34) (u := 0) (low := (24303/125000)) (high := (91599/500000))
    hstate33 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rppmmmmp
