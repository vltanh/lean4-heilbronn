module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmm

/-! The scalar contradiction of the BC/FS route Rppmmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmmpm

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

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,7,8) false, Bracket.fact (1,8,7) true, Bracket.fact (4,2,7) false, Bracket.fact (8,0,7) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((342583278581/6902500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4606319700791/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((8181201766673/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((142564611/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht4 (by rfl)
  let tb13 := (Bracket.fact (5,6,2) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb13
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht13⟩
    have hl := p.domain.triangle_checked (t := (0,3,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
          [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb14 := (Bracket.fact (8,0,7) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,2,7) false) := by
    apply Bracket.fact_intro (4,2,7) false
    change sarea (W 4) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 4 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (4,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (4,2,7) true) :: tb14
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,2,7) true hp,ht14⟩
    have hl := p.domain.triangle_checked (t := (2,3,4)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 4 true
          [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb15 := (Bracket.fact (4,2,7) false) :: tb14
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
  have hf16 : SFact.Holds W (Bracket.fact (2,7,8) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,7,8⟩) ht16
      (by decide : Plucker.infer ⟨2,0,4,7,8⟩ tb16 = some (Bracket.fact (2,7,8) false))
  let tb17 := (Bracket.fact (2,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨137, false, (1534490538149/2510000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (65463839/125500000)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (4394817/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((4394817/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2600931593/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2600931593/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (8618742594109/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((8618742594109/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (1534490538149/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1534490538149/2510000000000))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (65463839/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((65463839/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((26224608419/31500500000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (215608054259/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-215608054259/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (26747/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-26747/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (1,[35, 347]), (-1,[37, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(1,[24, 347]), (-1,[34, 247]), (-1,[47, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 5 1 7
def clause : Clause := [[(-1,[135, 47]), (1,[157, 34]), (-1,[137, 45]), (-1,[357, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (1,[147, 35]), (-1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,2,1,6,9⟩
def clause : Clause := [[(-1,[125, 569]), (-1,[256, 159]), (1,[259, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 5 6 9
def clause : Clause := [[(1,[56, 479]), (-1,[569, 47]), (-1,[69, 457]), (-1,[59, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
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
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C33.terms (by simpa [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C34.terms (by
      have h := p.upper_area.2
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 63, 40], ⟨46, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [14, 64, 38], ⟨56, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [7, 39, 37], ⟨156, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [71, 62, 69, 68, 18], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [68, 62, 66, 64, 18], ⟨57, true, (26061/200000)⟩⟩, ⟨.polynomial 5, [70, 41, 67, 47, 18], ⟨347, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [70, 45, 67, 48, 20], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 7, [48, 40, 1, 42, 10], ⟨346, true, (61377/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (61377/500000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨347, true, (2259/20000)⟩, ⟨57, true, (26061/200000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨156, false, (138099/200000)⟩, ⟨56, false, (138099/200000)⟩, ⟨46, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [46, 41, 44, 43, 11], ⟨356, true, (2993/25000)⟩⟩, ⟨.polynomial 9, [74, 55, 67, 61, 24], ⟨347, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [74, 31, 5, 1, 8], ⟨357, true, (3627/31250)⟩⟩, ⟨.polynomial 11, [77, 36, 66, 59, 18], ⟨14, true, (55977/500000)⟩⟩, ⟨.polynomial 12, [8, 34, 67, 50, 14], ⟨15, true, (21669/200000)⟩⟩, ⟨.polynomial 13, [39, 81, 47, 80, 3, 79, 19], ⟨27, true, (7037/62500)⟩⟩, ⟨.polynomial 14, [52, 72, 48, 74, 3, 2, 28], ⟨157, true, (72893/500000)⟩⟩, ⟨.polynomial 15, [6, 73, 36, 80, 48, 75, 14], ⟨357, true, (69351/500000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (69351/500000)⟩, ⟨157, true, (72893/500000)⟩, ⟨27, true, (7037/62500)⟩, ⟨15, true, (21669/200000)⟩, ⟨14, true, (55977/500000)⟩, ⟨357, true, (3627/31250)⟩, ⟨347, true, (131143/1000000)⟩, ⟨356, true, (2993/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 62, 49, 64, 50, 63, 27], ⟨167, true, (63899/500000)⟩⟩, ⟨.polynomial 17, [5, 1, 74, 59, 75, 55, 30], ⟨147, true, (104457/1000000)⟩⟩, ⟨.polynomial 18, [75, 11, 36, 82, 74, 2, 23], ⟨78, true, (25217/250000)⟩⟩, ⟨.polynomial 19, [79, 53, 48, 15, 77, 57, 25], ⟨57, true, (68017/500000)⟩⟩, ⟨.polynomial 20, [61, 41, 2, 11, 54, 50, 17], ⟨347, true, (3729/25000)⟩⟩, ⟨.polynomial 21, [63, 4, 52, 54, 62, 42, 26], ⟨467, true, (104749/1000000)⟩⟩, ⟨.polynomial 22, [63, 75, 10, 54, 18, 46, 36], ⟨168, true, (20211/200000)⟩⟩, ⟨.polynomial 23, [37, 81, 2], ⟨37, false, (59717/100000)⟩⟩]
def state2 : List Endpoint := [⟨37, false, (59717/100000)⟩, ⟨168, true, (20211/200000)⟩, ⟨467, true, (104749/1000000)⟩, ⟨347, true, (3729/25000)⟩, ⟨57, true, (68017/500000)⟩, ⟨78, true, (25217/250000)⟩, ⟨147, true, (104457/1000000)⟩, ⟨167, true, (63899/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [37, 87, 15], ⟨56, false, (26551/40000)⟩⟩, ⟨.polynomial 25, [83, 6, 48], ⟨48, true, (71717/250000)⟩⟩, ⟨.polynomial 26, [6, 80, 47], ⟨56, true, (161017/500000)⟩⟩, ⟨.polynomial 27, [78, 74, 19], ⟨234, true, (154377/500000)⟩⟩, ⟨.polynomial 28, [63, 61, 11], ⟨137, true, (156899/500000)⟩⟩, ⟨.polynomial 29, [64, 61, 6], ⟨138, true, (57411/200000)⟩⟩, ⟨.polynomial 30, [12, 53, 48], ⟨148, true, (290457/1000000)⟩⟩, ⟨.polynomial 31, [16, 52, 14], ⟨156, true, (45823/125000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (45823/125000)⟩, ⟨148, true, (290457/1000000)⟩, ⟨138, true, (57411/200000)⟩, ⟨137, true, (156899/500000)⟩, ⟨234, true, (154377/500000)⟩, ⟨56, true, (161017/500000)⟩, ⟨48, true, (71717/250000)⟩, ⟨56, false, (26551/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [4], ⟨123, true, (154377/500000)⟩⟩, ⟨.polynomial 33, [20], ⟨13, true, (21669/200000)⟩⟩, ⟨.polynomial 34, [72], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 2,3, true⟩, [50, 81, 93, 21, 51, 46], ⟨237, false, (108099/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [50, 15, 94, 98, 23, 74, 67], ⟨157, true, (44569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 21, 17, 99, 11, 76, 65], ⟨478, true, (61839/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [14, 71, 92, 101, 103, 17], ⟨346, true, (131309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [15, 72, 93, 102, 103, 23], ⟨356, true, (1621/12500)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (1621/12500)⟩, ⟨346, true, (131309/1000000)⟩, ⟨478, true, (61839/500000)⟩, ⟨157, true, (44569/250000)⟩, ⟨237, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (21669/200000)⟩, ⟨123, true, (154377/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨356, true, (1621/12500)⟩, ⟨346, true, (131309/1000000)⟩, ⟨478, true, (61839/500000)⟩, ⟨157, true, (44569/250000)⟩, ⟨237, false, (108099/200000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (21669/200000)⟩, ⟨123, true, (154377/500000)⟩, ⟨156, true, (45823/125000)⟩, ⟨148, true, (290457/1000000)⟩, ⟨138, true, (57411/200000)⟩, ⟨137, true, (156899/500000)⟩, ⟨56, true, (161017/500000)⟩, ⟨48, true, (71717/250000)⟩, ⟨56, false, (26551/40000)⟩, ⟨37, false, (59717/100000)⟩, ⟨467, true, (104749/1000000)⟩, ⟨57, true, (68017/500000)⟩, ⟨147, true, (104457/1000000)⟩, ⟨357, true, (69351/500000)⟩, ⟨15, true, (21669/200000)⟩, ⟨14, true, (55977/500000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 22, 24, 27, 28, 33, 40, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 65, 67, 68, 69, 71, 72, 73, 75, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98, 100, 103, 104, 105, 106, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 48, 64, 69, 13, 51, 2], ⟨468, true, (127969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [34, 48, 64, 70, 67, 12, 38], ⟨167, true, (5147/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [16, 42, 66, 19, 73, 55, 3], ⟨347, true, (41007/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [17, 43, 67, 20, 16, 47, 2], ⟨478, true, (3979/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [36, 5, 62, 66, 76, 10, 25], ⟨16, true, (97833/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [9, 53, 59, 67, 65, 58, 50], ⟨456, true, (22213/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [33, 14, 55, 6, 41, 74, 27], ⟨46, false, (3703/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [34, 15, 56, 7, 35, 53], ⟨146, false, (64071/100000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (64071/100000)⟩, ⟨46, false, (3703/6250)⟩, ⟨456, true, (22213/200000)⟩, ⟨16, true, (97833/1000000)⟩, ⟨478, true, (3979/31250)⟩, ⟨347, true, (41007/200000)⟩, ⟨167, true, (5147/40000)⟩, ⟨468, true, (127969/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [35, 16, 57, 8, 35], ⟨156, false, (130763/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [36, 12, 20, 28, 43, 29], ⟨57, false, (406849/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [37, 13, 21, 29, 37], ⟨137, false, (559517/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [0, 9, 59, 60, 45, 31, 1], ⟨56, false, (317369/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [1, 10, 60, 61, 19, 73], ⟨236, true, (97693/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [2, 11, 61, 62, 65, 10], ⟨346, true, (18679/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [3, 12, 62, 63, 65, 23, 10], ⟨468, true, (65763/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 13, 31, 33, 58, 56, 54], ⟨579, true, (30831/250000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (30831/250000)⟩, ⟨468, true, (65763/500000)⟩, ⟨346, true, (18679/125000)⟩, ⟨236, true, (97693/1000000)⟩, ⟨56, false, (317369/500000)⟩, ⟨137, false, (559517/1000000)⟩, ⟨57, false, (406849/1000000)⟩, ⟨156, false, (130763/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 14, 56, 19, 69, 68, 2], ⟨347, true, (211723/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [8, 15, 57, 20, 39, 27, 64], ⟨378, true, (125513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 16, 58, 21, 62, 27, 3], ⟨478, true, (131591/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [43, 56, 57, 22, 31, 14, 82], ⟨67, true, (119341/1000000)⟩⟩, ⟨.polynomial 35, [55, 87, 3], ⟨37, false, (534607/1000000)⟩⟩, ⟨.polynomial 36, [90, 1, 69], ⟨37, true, (305341/1000000)⟩⟩, ⟨.polynomial 37, [9, 76, 70], ⟨237, true, (283693/1000000)⟩⟩, ⟨.polynomial 38, [72, 71, 21], ⟨137, true, (12587/40000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (12587/40000)⟩, ⟨237, true, (283693/1000000)⟩, ⟨37, true, (305341/1000000)⟩, ⟨37, false, (534607/1000000)⟩, ⟨67, true, (119341/1000000)⟩, ⟨478, true, (131591/1000000)⟩, ⟨378, true, (125513/1000000)⟩, ⟨347, true, (211723/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨137, true, (12587/40000)⟩, ⟨237, true, (283693/1000000)⟩, ⟨37, true, (305341/1000000)⟩, ⟨37, false, (534607/1000000)⟩, ⟨67, true, (119341/1000000)⟩, ⟨478, true, (131591/1000000)⟩, ⟨378, true, (125513/1000000)⟩, ⟨347, true, (211723/1000000)⟩, ⟨579, true, (30831/250000)⟩, ⟨468, true, (65763/500000)⟩, ⟨56, false, (317369/500000)⟩, ⟨137, false, (559517/1000000)⟩, ⟨46, false, (3703/6250)⟩, ⟨456, true, (22213/200000)⟩, ⟨157, true, (44569/250000)⟩, ⟨345, false, (153/500)⟩, ⟨123, true, (154377/500000)⟩, ⟨138, true, (57411/200000)⟩, ⟨147, true, (104457/1000000)⟩, ⟨357, true, (69351/500000)⟩, ⟨15, true, (21669/200000)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 17, 18, 27, 29, 31, 34, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 89, 91, 92, 93, 94, 95, 96, 97] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [18, 5, 35], ⟨148, true, (41131/125000)⟩⟩, ⟨.polynomial 40, [37, 9, 35], ⟨569, true, (77331/250000)⟩⟩, ⟨.polynomial 41, [65, 46, 63, 9, 5], ⟨346, true, (157559/1000000)⟩⟩, ⟨.polynomial 42, [65, 47, 64, 22, 6], ⟨356, true, (18107/125000)⟩⟩, ⟨.polynomial 43, [20, 48, 5, 49, 15], ⟨236, true, (98473/1000000)⟩⟩, ⟨.polynomial 44, [69, 51, 25, 21, 33], ⟨13, true, (29427/250000)⟩⟩, ⟨.polynomial 12, [0, 43, 64, 52, 30], ⟨15, true, (109921/1000000)⟩⟩, ⟨.polynomial 15, [3, 66, 43, 70, 51, 67, 19], ⟨357, true, (39223/250000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (39223/250000)⟩, ⟨15, true, (109921/1000000)⟩, ⟨13, true, (29427/250000)⟩, ⟨236, true, (98473/1000000)⟩, ⟨356, true, (18107/125000)⟩, ⟨346, true, (157559/1000000)⟩, ⟨569, true, (77331/250000)⟩, ⟨148, true, (41131/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [53, 61, 52, 63, 8, 62, 39], ⟨167, true, (5313/40000)⟩⟩, ⟨.polynomial 19, [69, 9, 50, 3, 68, 55, 36], ⟨57, true, (143809/1000000)⟩⟩, ⟨.polynomial 45, [66, 55, 23, 26, 64, 56, 37], ⟨256, true, (130531/1000000)⟩⟩, ⟨.polynomial 46, [57, 70, 4, 18, 5, 52, 43], ⟨147, true, (56339/500000)⟩⟩, ⟨.polynomial 47, [11, 4, 29, 53, 59, 26, 39], ⟨578, true, (108273/1000000)⟩⟩, ⟨.polynomial 48, [76, 49, 62, 17, 73, 57, 45], ⟨467, true, (43/400)⟩⟩, ⟨.polynomial 22, [62, 71, 35, 57, 8, 23, 47], ⟨168, true, (107747/1000000)⟩⟩, ⟨.polynomial 49, [78, 50, 36, 21, 9, 20, 42], ⟨78, true, (5367/50000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (5367/50000)⟩, ⟨168, true, (107747/1000000)⟩, ⟨467, true, (43/400)⟩, ⟨578, true, (108273/1000000)⟩, ⟨147, true, (56339/500000)⟩, ⟨256, true, (130531/1000000)⟩, ⟨57, true, (143809/1000000)⟩, ⟨167, true, (5313/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 25, [75, 0, 21], ⟨48, true, (331931/1000000)⟩⟩, ⟨.polynomial 26, [7, 21, 53], ⟨56, true, (7123/20000)⟩⟩, ⟨.polynomial 27, [13, 72, 15], ⟨234, true, (43629/125000)⟩⟩, ⟨.polynomial 50, [14, 69, 63], ⟨237, true, (284473/1000000)⟩⟩, ⟨.polynomial 28, [65, 64, 11], ⟨137, true, (12753/40000)⟩⟩, ⟨.polynomial 29, [66, 64, 6], ⟨138, true, (293747/1000000)⟩⟩, ⟨.polynomial 30, [10, 27, 57], ⟨148, true, (337269/1000000)⟩⟩, ⟨.polynomial 31, [37, 59, 14], ⟨156, true, (404101/1000000)⟩⟩]
def state10 : List Endpoint := [⟨156, true, (404101/1000000)⟩, ⟨148, true, (337269/1000000)⟩, ⟨138, true, (293747/1000000)⟩, ⟨137, true, (12753/40000)⟩, ⟨237, true, (284473/1000000)⟩, ⟨234, true, (43629/125000)⟩, ⟨56, true, (7123/20000)⟩, ⟨48, true, (331931/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [5], ⟨123, true, (43629/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [58, 32, 84, 27, 19, 52], ⟨137, false, (528587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [59, 33, 85, 28, 19, 72, 68], ⟨157, true, (8979/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 19, 17, 29, 10, 74, 67], ⟨478, true, (16971/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [31, 72, 32, 89, 90, 20], ⟨356, true, (7401/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [32, 73, 33, 90, 89, 78, 70], ⟨456, true, (111581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [33, 74, 34, 91, 13, 77, 2], ⟨468, true, (35501/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [41, 67, 35, 21, 94, 80, 28], ⟨347, true, (26851/125000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (26851/125000)⟩, ⟨468, true, (35501/250000)⟩, ⟨456, true, (111581/1000000)⟩, ⟨356, true, (7401/50000)⟩, ⟨478, true, (16971/125000)⟩, ⟨157, true, (8979/50000)⟩, ⟨137, false, (528587/1000000)⟩, ⟨123, true, (43629/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [42, 68, 36, 22, 15, 72, 1], ⟨478, true, (13911/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [63, 4, 22, 28, 97, 27, 26], ⟨16, true, (12437/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [60, 10, 79, 5, 67, 94, 55], ⟨46, false, (22903/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [61, 11, 80, 6, 62, 77], ⟨146, false, (62237/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [62, 12, 81, 7, 62], ⟨156, false, (25419/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [63, 10, 16, 29, 69, 30], ⟨57, false, (190551/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [12, 29, 82, 83, 70, 31, 0], ⟨56, false, (76973/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 30, 83, 84, 14, 19], ⟨236, true, (111459/1000000)⟩⟩]
def state12 : List Endpoint := [⟨236, true, (111459/1000000)⟩, ⟨56, false, (76973/125000)⟩, ⟨57, false, (190551/500000)⟩, ⟨156, false, (25419/40000)⟩, ⟨146, false, (62237/100000)⟩, ⟨46, false, (22903/40000)⟩, ⟨16, true, (12437/125000)⟩, ⟨478, true, (13911/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨236, true, (111459/1000000)⟩, ⟨56, false, (76973/125000)⟩, ⟨156, false, (25419/40000)⟩, ⟨146, false, (62237/100000)⟩, ⟨46, false, (22903/40000)⟩, ⟨16, true, (12437/125000)⟩, ⟨478, true, (13911/100000)⟩, ⟨347, true, (26851/125000)⟩, ⟨456, true, (111581/1000000)⟩, ⟨157, true, (8979/50000)⟩, ⟨137, false, (528587/1000000)⟩, ⟨123, true, (43629/125000)⟩, ⟨148, true, (337269/1000000)⟩, ⟨138, true, (293747/1000000)⟩, ⟨137, true, (12753/40000)⟩, ⟨56, true, (7123/20000)⟩, ⟨467, true, (43/400)⟩, ⟨578, true, (108273/1000000)⟩, ⟨147, true, (56339/500000)⟩, ⟨167, true, (5313/40000)⟩, ⟨357, true, (39223/250000)⟩, ⟨15, true, (109921/1000000)⟩, ⟨13, true, (29427/250000)⟩, ⟨569, true, (77331/250000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 17, 18, 19, 22, 26, 27, 28, 31, 32, 33, 34, 38, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 19, 48, 49, 52, 7], ⟨346, true, (19987/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 20, 49, 50, 52, 13, 7], ⟨468, true, (144089/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [5, 21, 18, 20, 53, 15, 49], ⟨378, true, (63837/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 22, 19, 21, 46, 44, 26], ⟨579, true, (33041/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 23, 44, 13, 57, 56, 3], ⟨347, true, (217279/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 24, 45, 14, 49, 17, 3], ⟨478, true, (28637/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 45, 23, 15, 21, 11, 67], ⟨67, true, (123491/1000000)⟩⟩, ⟨.polynomial 35, [44, 70, 2], ⟨37, false, (529051/1000000)⟩⟩]
def state13 : List Endpoint := [⟨37, false, (529051/1000000)⟩, ⟨67, true, (123491/1000000)⟩, ⟨478, true, (28637/200000)⟩, ⟨347, true, (217279/1000000)⟩, ⟨579, true, (33041/250000)⟩, ⟨378, true, (63837/500000)⟩, ⟨468, true, (144089/1000000)⟩, ⟨346, true, (19987/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [8, 62, 56], ⟨237, true, (297459/1000000)⟩⟩, ⟨.polynomial 39, [27, 3, 48], ⟨148, true, (348863/1000000)⟩⟩, ⟨.polynomial 40, [50, 6, 48], ⟨569, true, (79541/250000)⟩⟩, ⟨.polynomial 51, [77, 60, 33, 10, 42], ⟨36, true, (95109/1000000)⟩⟩, ⟨.polynomial 41, [78, 60, 0, 7, 4], ⟨346, true, (5033/31250)⟩⟩, ⟨.polynomial 42, [78, 61, 1, 33, 5], ⟨356, true, (751/5000)⟩⟩, ⟨.polynomial 43, [25, 62, 5, 63, 24], ⟨236, true, (7109/62500)⟩⟩, ⟨.polynomial 44, [82, 65, 36, 26, 47], ⟨13, true, (123611/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (123611/1000000)⟩, ⟨236, true, (7109/62500)⟩, ⟨356, true, (751/5000)⟩, ⟨346, true, (5033/31250)⟩, ⟨36, true, (95109/1000000)⟩, ⟨569, true, (79541/250000)⟩, ⟨148, true, (348863/1000000)⟩, ⟨237, true, (297459/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [0, 57, 78, 66, 44], ⟨15, true, (346/3125)⟩⟩, ⟨.polynomial 15, [3, 80, 57, 83, 65, 81, 21], ⟨357, true, (32643/200000)⟩⟩, ⟨.polynomial 16, [67, 75, 66, 77, 32, 76, 53], ⟨167, true, (133409/1000000)⟩⟩, ⟨.polynomial 19, [83, 33, 64, 3, 82, 69, 50], ⟨57, true, (36299/250000)⟩⟩, ⟨.polynomial 45, [80, 69, 28, 31, 78, 70, 51], ⟨256, true, (849/6250)⟩⟩, ⟨.polynomial 46, [71, 84, 4, 16, 5, 66, 57], ⟨147, true, (114199/1000000)⟩⟩, ⟨.polynomial 47, [12, 4, 35, 67, 73, 31, 53], ⟨578, true, (23037/200000)⟩⟩, ⟨.polynomial 48, [89, 63, 76, 16, 87, 71, 59], ⟨467, true, (21617/200000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (21617/200000)⟩, ⟨578, true, (23037/200000)⟩, ⟨147, true, (114199/1000000)⟩, ⟨256, true, (849/6250)⟩, ⟨57, true, (36299/250000)⟩, ⟨167, true, (133409/1000000)⟩, ⟨357, true, (32643/200000)⟩, ⟨15, true, (346/3125)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [76, 85, 49, 71, 8, 22, 61], ⟨168, true, (55261/500000)⟩⟩, ⟨.polynomial 49, [91, 64, 50, 22, 9, 19, 56], ⟨78, true, (110137/1000000)⟩⟩, ⟨.polynomial 52, [14, 19, 74], ⟨37, true, (779/2500)⟩⟩, ⟨.polynomial 25, [90, 1, 21], ⟨48, true, (173161/500000)⟩⟩, ⟨.polynomial 26, [8, 21, 68], ⟨56, true, (361687/1000000)⟩⟩, ⟨.polynomial 27, [14, 87, 16], ⟨234, true, (1839/5000)⟩⟩, ⟨.polynomial 50, [15, 84, 78], ⟨237, true, (9367/31250)⟩⟩, ⟨.polynomial 28, [80, 79, 12], ⟨137, true, (319409/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (319409/1000000)⟩, ⟨237, true, (9367/31250)⟩, ⟨234, true, (1839/5000)⟩, ⟨56, true, (361687/1000000)⟩, ⟨48, true, (173161/500000)⟩, ⟨37, true, (779/2500)⟩, ⟨78, true, (110137/1000000)⟩, ⟨168, true, (55261/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 29, [81, 79, 7], ⟨138, true, (148261/500000)⟩⟩, ⟨.polynomial 30, [11, 27, 72], ⟨148, true, (21899/62500)⟩⟩, ⟨.polynomial 31, [43, 74, 15], ⟨156, true, (405989/1000000)⟩⟩, ⟨.polynomial 53, [24, 36], ⟨59, true, (15831/125000)⟩⟩, ⟨.polynomial 32, [6], ⟨123, true, (1839/5000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [74, 32, 100, 10, 21, 68], ⟨137, false, (520477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [75, 33, 101, 11, 21, 88, 84], ⟨157, true, (36019/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [31, 87, 32, 27, 104, 21], ⟨356, true, (151337/1000000)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (151337/1000000)⟩, ⟨157, true, (36019/200000)⟩, ⟨137, false, (520477/1000000)⟩, ⟨123, true, (1839/5000)⟩, ⟨59, true, (15831/125000)⟩, ⟨156, true, (405989/1000000)⟩, ⟨148, true, (21899/62500)⟩, ⟨138, true, (148261/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨356, true, (151337/1000000)⟩, ⟨157, true, (36019/200000)⟩, ⟨137, false, (520477/1000000)⟩, ⟨123, true, (1839/5000)⟩, ⟨59, true, (15831/125000)⟩, ⟨156, true, (405989/1000000)⟩, ⟨148, true, (21899/62500)⟩, ⟨138, true, (148261/500000)⟩, ⟨137, true, (319409/1000000)⟩, ⟨237, true, (9367/31250)⟩, ⟨56, true, (361687/1000000)⟩, ⟨48, true, (173161/500000)⟩, ⟨467, true, (21617/200000)⟩, ⟨578, true, (23037/200000)⟩, ⟨147, true, (114199/1000000)⟩, ⟨256, true, (849/6250)⟩, ⟨57, true, (36299/250000)⟩, ⟨167, true, (133409/1000000)⟩, ⟨357, true, (32643/200000)⟩, ⟨15, true, (346/3125)⟩, ⟨13, true, (123611/1000000)⟩, ⟨236, true, (7109/62500)⟩, ⟨346, true, (5033/31250)⟩, ⟨36, true, (95109/1000000)⟩, ⟨569, true, (79541/250000)⟩, ⟨37, false, (529051/1000000)⟩, ⟨67, true, (123491/1000000)⟩, ⟨478, true, (28637/200000)⟩, ⟨56, false, (76973/125000)⟩, ⟨46, false, (22903/40000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 32, 33, 34, 41, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [25, 54, 26, 23, 70, 59, 51], ⟨456, true, (7001/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 55, 27, 24, 12, 58, 28], ⟨468, true, (18319/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [31, 14, 28, 71, 6, 51, 26], ⟨579, true, (135923/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [31, 49, 29, 19, 74, 62, 25], ⟨347, true, (218519/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [32, 50, 30, 20, 15, 54, 2], ⟨478, true, (28777/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [45, 5, 20, 26, 77, 25, 24], ⟨16, true, (50599/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [42, 11, 61, 6, 49, 76, 37], ⟨46, false, (22759/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [43, 12, 62, 7, 43], ⟨156, false, (316079/500000)⟩⟩]
def state18 : List Endpoint := [⟨156, false, (316079/500000)⟩, ⟨46, false, (22759/40000)⟩, ⟨16, true, (50599/500000)⟩, ⟨478, true, (28777/200000)⟩, ⟨347, true, (218519/1000000)⟩, ⟨579, true, (135923/1000000)⟩, ⟨468, true, (18319/125000)⟩, ⟨456, true, (7001/62500)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [44, 9, 16, 26, 50, 27], ⟨57, false, (373253/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [11, 26, 63, 64, 51, 28, 0], ⟨56, false, (610177/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 27, 64, 65, 13, 19], ⟨236, true, (59639/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [13, 28, 65, 66, 69, 7], ⟨346, true, (3261/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [14, 29, 66, 67, 68, 30], ⟨356, true, (153169/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [15, 30, 67, 68, 70, 19, 8], ⟨468, true, (74041/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 31, 60, 15, 73, 72, 2], ⟨347, true, (218699/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 32, 61, 16, 65, 21, 1], ⟨478, true, (146557/1000000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (146557/1000000)⟩, ⟨347, true, (218699/1000000)⟩, ⟨468, true, (74041/500000)⟩, ⟨356, true, (153169/1000000)⟩, ⟨346, true, (3261/20000)⟩, ⟨236, true, (59639/500000)⟩, ⟨56, false, (610177/1000000)⟩, ⟨57, false, (373253/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [49, 61, 29, 17, 26, 10, 83], ⟨67, true, (124407/1000000)⟩⟩, ⟨.polynomial 35, [60, 86, 2], ⟨37, false, (527631/1000000)⟩⟩, ⟨.polynomial 37, [7, 78, 72], ⟨237, true, (152639/500000)⟩⟩, ⟨.polynomial 2, [55, 6, 74], ⟨156, false, (315163/500000)⟩⟩, ⟨.polynomial 39, [34, 4, 65], ⟨148, true, (88439/250000)⟩⟩, ⟨.polynomial 40, [67, 18, 65], ⟨569, true, (321923/1000000)⟩⟩, ⟨.polynomial 51, [93, 77, 42, 10, 59], ⟨36, true, (96631/1000000)⟩⟩, ⟨.polynomial 43, [26, 77, 4, 78, 25], ⟨236, true, (120267/1000000)⟩⟩]
def state20 : List Endpoint := [⟨236, true, (120267/1000000)⟩, ⟨36, true, (96631/1000000)⟩, ⟨569, true, (321923/1000000)⟩, ⟨148, true, (88439/250000)⟩, ⟨156, false, (315163/500000)⟩, ⟨237, true, (152639/500000)⟩, ⟨37, false, (527631/1000000)⟩, ⟨67, true, (124407/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨236, true, (120267/1000000)⟩, ⟨36, true, (96631/1000000)⟩, ⟨569, true, (321923/1000000)⟩, ⟨148, true, (88439/250000)⟩, ⟨156, false, (315163/500000)⟩, ⟨37, false, (527631/1000000)⟩, ⟨67, true, (124407/1000000)⟩, ⟨478, true, (146557/1000000)⟩, ⟨347, true, (218699/1000000)⟩, ⟨468, true, (74041/500000)⟩, ⟨356, true, (153169/1000000)⟩, ⟨56, false, (610177/1000000)⟩, ⟨46, false, (22759/40000)⟩, ⟨456, true, (7001/62500)⟩, ⟨157, true, (36019/200000)⟩, ⟨137, false, (520477/1000000)⟩, ⟨123, true, (1839/5000)⟩, ⟨138, true, (148261/500000)⟩, ⟨137, true, (319409/1000000)⟩, ⟨15, true, (346/3125)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 17, 23, 25, 26, 27, 31, 32, 43, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 7, [48, 44, 8, 45, 15], ⟨346, true, (163083/1000000)⟩⟩, ⟨.polynomial 44, [63, 47, 20, 17, 29], ⟨13, true, (63221/500000)⟩⟩, ⟨.polynomial 12, [0, 39, 60, 48, 26], ⟨15, true, (1736/15625)⟩⟩, ⟨.polynomial 15, [13, 62, 39, 64, 47, 63, 15], ⟨357, true, (164733/1000000)⟩⟩, ⟨.polynomial 16, [49, 57, 48, 59, 22, 58, 35], ⟨167, true, (33373/250000)⟩⟩, ⟨.polynomial 19, [65, 23, 46, 3, 64, 51, 32], ⟨57, true, (145603/1000000)⟩⟩, ⟨.polynomial 45, [62, 51, 19, 22, 60, 52, 33], ⟨256, true, (34603/250000)⟩⟩, ⟨.polynomial 46, [53, 66, 4, 15, 5, 48, 39], ⟨147, true, (57387/500000)⟩⟩]
def state21 : List Endpoint := [⟨147, true, (57387/500000)⟩, ⟨256, true, (34603/250000)⟩, ⟨57, true, (145603/1000000)⟩, ⟨167, true, (33373/250000)⟩, ⟨357, true, (164733/1000000)⟩, ⟨15, true, (1736/15625)⟩, ⟨13, true, (63221/500000)⟩, ⟨346, true, (163083/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 47, [11, 4, 25, 49, 55, 22, 35], ⟨578, true, (58529/500000)⟩⟩, ⟨.polynomial 48, [70, 45, 58, 15, 69, 53, 41], ⟨467, true, (54107/500000)⟩⟩, ⟨.polynomial 22, [58, 67, 31, 53, 8, 19, 43], ⟨168, true, (111609/1000000)⟩⟩, ⟨.polynomial 52, [12, 17, 55], ⟨37, true, (157019/500000)⟩⟩, ⟨.polynomial 26, [6, 18, 48], ⟨56, true, (36301/100000)⟩⟩, ⟨.polynomial 27, [13, 67, 12], ⟨234, true, (7527/20000)⟩⟩, ⟨.polynomial 50, [14, 64, 58], ⟨237, true, (306267/1000000)⟩⟩, ⟨.polynomial 28, [60, 59, 10], ⟨137, true, (79873/250000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (79873/250000)⟩, ⟨237, true, (306267/1000000)⟩, ⟨234, true, (7527/20000)⟩, ⟨56, true, (36301/100000)⟩, ⟨37, true, (157019/500000)⟩, ⟨168, true, (111609/1000000)⟩, ⟨467, true, (54107/500000)⟩, ⟨578, true, (58529/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 29, [61, 59, 5], ⟨138, true, (297609/1000000)⟩⟩, ⟨.polynomial 30, [9, 24, 52], ⟨148, true, (354331/1000000)⟩⟩, ⟨.polynomial 31, [32, 54, 13], ⟨156, true, (406587/1000000)⟩⟩, ⟨.polynomial 53, [21, 30], ⟨59, true, (129909/1000000)⟩⟩, ⟨.polynomial 32, [6], ⟨123, true, (7527/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [54, 29, 80, 9, 19, 48], ⟨137, false, (16189/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [55, 30, 81, 10, 19, 68, 64], ⟨157, true, (18033/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 67, 29, 24, 83, 72, 64], ⟨456, true, (2803/25000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (2803/25000)⟩, ⟨157, true, (18033/100000)⟩, ⟨137, false, (16189/31250)⟩, ⟨123, true, (7527/20000)⟩, ⟨59, true, (129909/1000000)⟩, ⟨156, true, (406587/1000000)⟩, ⟨148, true, (354331/1000000)⟩, ⟨138, true, (297609/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [36, 14, 30, 83, 4, 63, 26], ⟨579, true, (137437/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [36, 61, 31, 19, 86, 74, 24], ⟨347, true, (219901/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [56, 36, 19, 26, 88, 24, 23], ⟨16, true, (51019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [53, 8, 72, 37, 60, 87, 48], ⟨46, false, (566987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [54, 5, 12, 24, 60, 25], ⟨57, false, (92847/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 24, 73, 74, 61, 26, 0], ⟨56, false, (152131/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 25, 74, 75, 9, 15], ⟨236, true, (122543/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 26, 75, 76, 79, 5], ⟨346, true, (164063/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (164063/1000000)⟩, ⟨236, true, (122543/1000000)⟩, ⟨56, false, (152131/250000)⟩, ⟨57, false, (92847/250000)⟩, ⟨46, false, (566987/1000000)⟩, ⟨16, true, (51019/500000)⟩, ⟨347, true, (219901/1000000)⟩, ⟨579, true, (137437/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 27, 76, 77, 78, 28], ⟨356, true, (154159/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 28, 77, 78, 80, 15, 40], ⟨468, true, (18691/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [38, 29, 70, 11, 74, 16, 0], ⟨478, true, (147729/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 70, 26, 12, 22, 8, 92], ⟨67, true, (124693/1000000)⟩⟩, ⟨.polynomial 35, [69, 95, 10], ⟨37, false, (526429/1000000)⟩⟩, ⟨.polynomial 37, [6, 87, 81], ⟨237, true, (308543/1000000)⟩⟩, ⟨.polynomial 2, [64, 5, 83], ⟨156, false, (78667/125000)⟩⟩, ⟨.polynomial 39, [31, 4, 74], ⟨148, true, (355503/1000000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (355503/1000000)⟩, ⟨156, false, (78667/125000)⟩, ⟨237, true, (308543/1000000)⟩, ⟨37, false, (526429/1000000)⟩, ⟨67, true, (124693/1000000)⟩, ⟨478, true, (147729/1000000)⟩, ⟨468, true, (18691/125000)⟩, ⟨356, true, (154159/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨148, true, (355503/1000000)⟩, ⟨156, false, (78667/125000)⟩, ⟨237, true, (308543/1000000)⟩, ⟨37, false, (526429/1000000)⟩, ⟨67, true, (124693/1000000)⟩, ⟨478, true, (147729/1000000)⟩, ⟨468, true, (18691/125000)⟩, ⟨356, true, (154159/1000000)⟩, ⟨346, true, (164063/1000000)⟩, ⟨56, false, (152131/250000)⟩, ⟨46, false, (566987/1000000)⟩, ⟨347, true, (219901/1000000)⟩, ⟨579, true, (137437/1000000)⟩, ⟨456, true, (2803/25000)⟩, ⟨157, true, (18033/100000)⟩, ⟨137, false, (16189/31250)⟩, ⟨123, true, (7527/20000)⟩, ⟨138, true, (297609/1000000)⟩, ⟨137, true, (79873/250000)⟩, ⟨15, true, (1736/15625)⟩, ⟨13, true, (63221/500000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 18, 19, 23, 24, 37, 38, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 40, [37, 12, 35], ⟨569, true, (323437/1000000)⟩⟩, ⟨.polynomial 51, [63, 47, 21, 9, 29], ⟨36, true, (12163/125000)⟩⟩, ⟨.polynomial 43, [18, 47, 4, 48, 17], ⟨236, true, (15369/125000)⟩⟩, ⟨.polynomial 44, [66, 50, 22, 19, 32], ⟨13, true, (15969/125000)⟩⟩, ⟨.polynomial 12, [0, 42, 63, 51, 29], ⟨15, true, (111281/1000000)⟩⟩, ⟨.polynomial 15, [12, 65, 42, 67, 50, 66, 15], ⟨357, true, (165473/1000000)⟩⟩, ⟨.polynomial 16, [52, 60, 51, 62, 24, 61, 38], ⟨167, true, (133503/1000000)⟩⟩, ⟨.polynomial 19, [68, 25, 49, 3, 67, 54, 35], ⟨57, true, (145757/1000000)⟩⟩]
def state26 : List Endpoint := [⟨57, true, (145757/1000000)⟩, ⟨167, true, (133503/1000000)⟩, ⟨357, true, (165473/1000000)⟩, ⟨15, true, (111281/1000000)⟩, ⟨13, true, (15969/125000)⟩, ⟨236, true, (15369/125000)⟩, ⟨36, true, (12163/125000)⟩, ⟨569, true, (323437/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [65, 54, 21, 24, 63, 55, 36], ⟨256, true, (139549/1000000)⟩⟩, ⟨.polynomial 46, [56, 69, 4, 20, 5, 51, 42], ⟨147, true, (11511/100000)⟩⟩, ⟨.polynomial 47, [10, 4, 27, 52, 58, 24, 38], ⟨578, true, (58913/500000)⟩⟩, ⟨.polynomial 48, [73, 48, 61, 15, 72, 56, 44], ⟨467, true, (54127/500000)⟩⟩, ⟨.polynomial 22, [61, 70, 34, 56, 8, 18, 46], ⟨168, true, (112061/1000000)⟩⟩, ⟨.polynomial 52, [11, 17, 58], ⟨37, true, (314997/1000000)⟩⟩, ⟨.polynomial 26, [6, 18, 51], ⟨56, true, (7269/20000)⟩⟩, ⟨.polynomial 27, [12, 70, 23], ⟨234, true, (76003/200000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (76003/200000)⟩, ⟨56, true, (7269/20000)⟩, ⟨37, true, (314997/1000000)⟩, ⟨168, true, (112061/1000000)⟩, ⟨467, true, (54127/500000)⟩, ⟨578, true, (58913/500000)⟩, ⟨147, true, (11511/100000)⟩, ⟨256, true, (139549/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 50, [13, 67, 61], ⟨237, true, (38619/125000)⟩⟩, ⟨.polynomial 28, [63, 62, 10], ⟨137, true, (319503/1000000)⟩⟩, ⟨.polynomial 29, [64, 62, 5], ⟨138, true, (298061/1000000)⟩⟩, ⟨.polynomial 30, [9, 24, 55], ⟨148, true, (355839/1000000)⟩⟩, ⟨.polynomial 31, [34, 57, 13], ⟨156, true, (406833/1000000)⟩⟩, ⟨.polynomial 53, [20, 30], ⟨59, true, (65521/500000)⟩⟩, ⟨.polynomial 32, [6], ⟨123, true, (76003/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [57, 34, 83, 9, 19, 51], ⟨137, false, (129067/250000)⟩⟩]
def state28 : List Endpoint := [⟨137, false, (129067/250000)⟩, ⟨123, true, (76003/200000)⟩, ⟨59, true, (65521/500000)⟩, ⟨156, true, (406833/1000000)⟩, ⟨148, true, (355839/1000000)⟩, ⟨138, true, (298061/1000000)⟩, ⟨137, true, (319503/1000000)⟩, ⟨237, true, (38619/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [58, 35, 84, 10, 19, 71, 67], ⟨157, true, (36087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 70, 29, 23, 86, 75, 67], ⟨456, true, (5609/50000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [36, 14, 30, 86, 4, 66, 25], ⟨579, true, (6903/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [36, 64, 31, 19, 89, 77, 35], ⟨347, true, (27551/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [59, 35, 19, 25, 91, 24, 23], ⟨16, true, (4097/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [56, 8, 75, 36, 63, 90, 51], ⟨46, false, (70739/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [57, 5, 12, 24, 63, 25], ⟨57, false, (37051/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 24, 76, 77, 64, 26, 0], ⟨56, false, (60741/100000)⟩⟩]
def state29 : List Endpoint := [⟨56, false, (60741/100000)⟩, ⟨57, false, (37051/100000)⟩, ⟨46, false, (70739/125000)⟩, ⟨16, true, (4097/40000)⟩, ⟨347, true, (27551/125000)⟩, ⟨579, true, (6903/50000)⟩, ⟨456, true, (5609/50000)⟩, ⟨157, true, (36087/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 25, 77, 78, 9, 15], ⟨236, true, (124109/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 26, 78, 79, 82, 5], ⟨346, true, (2059/12500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 27, 79, 80, 81, 28], ⟨356, true, (19353/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 28, 80, 81, 83, 15, 40], ⟨468, true, (75103/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [37, 29, 73, 11, 77, 16, 0], ⟨478, true, (74121/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 73, 26, 12, 22, 8, 95], ⟨67, true, (62403/500000)⟩⟩, ⟨.polynomial 35, [72, 98, 10], ⟨37, false, (262961/500000)⟩⟩, ⟨.polynomial 37, [6, 90, 84], ⟨237, true, (310109/1000000)⟩⟩]
def state30 : List Endpoint := [⟨237, true, (310109/1000000)⟩, ⟨37, false, (262961/500000)⟩, ⟨67, true, (62403/500000)⟩, ⟨478, true, (74121/500000)⟩, ⟨468, true, (75103/500000)⟩, ⟨356, true, (19353/125000)⟩, ⟨346, true, (2059/12500)⟩, ⟨236, true, (124109/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨237, true, (310109/1000000)⟩, ⟨37, false, (262961/500000)⟩, ⟨67, true, (62403/500000)⟩, ⟨478, true, (74121/500000)⟩, ⟨468, true, (75103/500000)⟩, ⟨356, true, (19353/125000)⟩, ⟨346, true, (2059/12500)⟩, ⟨56, false, (60741/100000)⟩, ⟨46, false, (70739/125000)⟩, ⟨347, true, (27551/125000)⟩, ⟨579, true, (6903/50000)⟩, ⟨456, true, (5609/50000)⟩, ⟨157, true, (36087/200000)⟩, ⟨137, false, (129067/250000)⟩, ⟨123, true, (76003/200000)⟩, ⟨138, true, (298061/1000000)⟩, ⟨137, true, (319503/1000000)⟩, ⟨147, true, (11511/100000)⟩, ⟨15, true, (111281/1000000)⟩, ⟨13, true, (15969/125000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 21, 22, 30, 35, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 2, [26, 5, 45], ⟨156, false, (628671/1000000)⟩⟩, ⟨.polynomial 39, [18, 4, 36], ⟨148, true, (5568/15625)⟩⟩, ⟨.polynomial 40, [38, 12, 36], ⟨569, true, (16203/50000)⟩⟩, ⟨.polynomial 51, [64, 48, 22, 9, 30], ⟨36, true, (19529/200000)⟩⟩, ⟨.polynomial 43, [18, 48, 4, 49, 17], ⟨236, true, (62159/500000)⟩⟩, ⟨.polynomial 44, [67, 51, 23, 19, 33], ⟨13, true, (64161/500000)⟩⟩, ⟨.polynomial 12, [0, 43, 64, 52, 30], ⟨15, true, (55679/500000)⟩⟩, ⟨.polynomial 15, [12, 66, 43, 68, 51, 67, 15], ⟨357, true, (20737/125000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (20737/125000)⟩, ⟨15, true, (55679/500000)⟩, ⟨13, true, (64161/500000)⟩, ⟨236, true, (62159/500000)⟩, ⟨36, true, (19529/200000)⟩, ⟨569, true, (16203/50000)⟩, ⟨148, true, (5568/15625)⟩, ⟨156, false, (628671/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 16, [53, 61, 52, 63, 24, 62, 39], ⟨167, true, (26701/200000)⟩⟩, ⟨.polynomial 19, [69, 25, 50, 3, 68, 55, 36], ⟨57, true, (7291/50000)⟩⟩, ⟨.polynomial 45, [66, 55, 21, 24, 64, 56, 37], ⟨256, true, (35011/250000)⟩⟩, ⟨.polynomial 46, [57, 70, 4, 20, 5, 52, 43], ⟨147, true, (57627/500000)⟩⟩, ⟨.polynomial 47, [10, 4, 27, 53, 59, 24, 39], ⟨578, true, (59109/500000)⟩⟩, ⟨.polynomial 48, [74, 49, 62, 15, 73, 57, 45], ⟨467, true, (10827/100000)⟩⟩, ⟨.polynomial 22, [62, 71, 35, 57, 8, 18, 47], ⟨168, true, (56133/500000)⟩⟩, ⟨.polynomial 52, [11, 17, 59], ⟨37, true, (315451/1000000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (315451/1000000)⟩, ⟨168, true, (56133/500000)⟩, ⟨467, true, (10827/100000)⟩, ⟨578, true, (59109/500000)⟩, ⟨147, true, (57627/500000)⟩, ⟨256, true, (35011/250000)⟩, ⟨57, true, (7291/50000)⟩, ⟨167, true, (26701/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 26, [6, 18, 52], ⟨56, true, (181813/500000)⟩⟩, ⟨.polynomial 27, [12, 71, 23], ⟨234, true, (191019/500000)⟩⟩, ⟨.polynomial 50, [13, 68, 62], ⟨237, true, (155159/500000)⟩⟩, ⟨.polynomial 28, [64, 63, 10], ⟨137, true, (63901/200000)⟩⟩, ⟨.polynomial 29, [65, 63, 5], ⟨138, true, (149133/500000)⟩⟩, ⟨.polynomial 30, [9, 24, 56], ⟨148, true, (22281/62500)⟩⟩, ⟨.polynomial 31, [34, 58, 13], ⟨156, true, (20347/50000)⟩⟩, ⟨.polynomial 53, [20, 30], ⟨59, true, (2057/15625)⟩⟩]
def state33 : List Endpoint := [⟨59, true, (2057/15625)⟩, ⟨156, true, (20347/50000)⟩, ⟨148, true, (22281/62500)⟩, ⟨138, true, (149133/500000)⟩, ⟨137, true, (63901/200000)⟩, ⟨237, true, (155159/500000)⟩, ⟨234, true, (191019/500000)⟩, ⟨56, true, (181813/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [6], ⟨123, true, (191019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [58, 34, 84, 9, 19, 52], ⟨137, false, (64439/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [59, 35, 85, 10, 19, 72, 68], ⟨157, true, (180481/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 71, 29, 23, 87, 76, 68], ⟨456, true, (22441/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [36, 14, 30, 87, 4, 67, 25], ⟨579, true, (27673/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [36, 65, 31, 19, 90, 78, 35], ⟨347, true, (220747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [60, 35, 19, 25, 92, 24, 23], ⟨16, true, (513/5000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [57, 8, 76, 36, 64, 91, 52], ⟨46, false, (565191/1000000)⟩⟩]
def state34 : List Endpoint := [⟨46, false, (565191/1000000)⟩, ⟨16, true, (513/5000)⟩, ⟨347, true, (220747/1000000)⟩, ⟨579, true, (27673/200000)⟩, ⟨456, true, (22441/200000)⟩, ⟨157, true, (180481/1000000)⟩, ⟨137, false, (64439/125000)⟩, ⟨123, true, (191019/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨46, false, (565191/1000000)⟩, ⟨16, true, (513/5000)⟩, ⟨347, true, (220747/1000000)⟩, ⟨579, true, (27673/200000)⟩, ⟨456, true, (22441/200000)⟩, ⟨157, true, (180481/1000000)⟩, ⟨137, false, (64439/125000)⟩, ⟨123, true, (191019/500000)⟩, ⟨148, true, (22281/62500)⟩, ⟨138, true, (149133/500000)⟩, ⟨137, true, (63901/200000)⟩, ⟨237, true, (155159/500000)⟩, ⟨56, true, (181813/500000)⟩, ⟨578, true, (59109/500000)⟩, ⟨147, true, (57627/500000)⟩, ⟨167, true, (26701/200000)⟩, ⟨357, true, (20737/125000)⟩, ⟨15, true, (55679/500000)⟩, ⟨13, true, (64161/500000)⟩, ⟨156, false, (628671/1000000)⟩, ⟨478, true, (74121/500000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 19, 20, 23, 24, 25, 26, 31, 35, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [27, 5, 10, 16, 32, 17], ⟨57, false, (370017/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 16, 45, 46, 33, 18, 0], ⟨56, false, (606913/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 17, 46, 47, 9, 13], ⟨236, true, (124903/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 18, 47, 48, 51, 5], ⟨346, true, (165023/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 19, 48, 49, 50, 20], ⟨356, true, (155127/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 20, 49, 50, 52, 13, 25], ⟨468, true, (150501/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [25, 21, 42, 11, 46, 14, 0], ⟨478, true, (74243/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [31, 42, 20, 12, 19, 8, 63], ⟨67, true, (15607/125000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (15607/125000)⟩, ⟨478, true, (74243/500000)⟩, ⟨468, true, (150501/1000000)⟩, ⟨356, true, (155127/1000000)⟩, ⟨346, true, (165023/1000000)⟩, ⟨236, true, (124903/1000000)⟩, ⟨56, false, (606913/1000000)⟩, ⟨57, false, (370017/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [41, 66, 10], ⟨37, false, (525583/1000000)⟩⟩, ⟨.polynomial 37, [6, 59, 53], ⟨237, true, (310903/1000000)⟩⟩, ⟨.polynomial 2, [37, 5, 55], ⟨156, false, (39273/62500)⟩⟩, ⟨.polynomial 39, [25, 4, 46], ⟨148, true, (17837/50000)⟩⟩, ⟨.polynomial 54, [17, 48, 27], ⟨156, true, (203493/500000)⟩⟩, ⟨.polynomial 40, [49, 16, 47], ⟨569, true, (64873/200000)⟩⟩, ⟨.polynomial 51, [74, 59, 32, 10, 42], ⟨36, true, (24449/250000)⟩⟩, ⟨.polynomial 43, [22, 59, 5, 60, 21], ⟨236, true, (7813/62500)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (7813/62500)⟩, ⟨36, true, (24449/250000)⟩, ⟨569, true, (64873/200000)⟩, ⟨156, true, (203493/500000)⟩, ⟨148, true, (17837/50000)⟩, ⟨156, false, (39273/62500)⟩, ⟨237, true, (310903/1000000)⟩, ⟨37, false, (525583/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [77, 62, 33, 23, 45], ⟨13, true, (32157/250000)⟩⟩, ⟨.polynomial 12, [0, 54, 74, 63, 42], ⟨15, true, (557/5000)⟩⟩, ⟨.polynomial 15, [13, 76, 54, 78, 62, 77, 18], ⟨357, true, (83079/500000)⟩⟩, ⟨.polynomial 19, [78, 29, 60, 2, 77, 65, 47], ⟨57, true, (145853/1000000)⟩⟩, ⟨.polynomial 45, [75, 65, 24, 27, 73, 66, 48], ⟨256, true, (70157/500000)⟩⟩, ⟨.polynomial 46, [67, 79, 3, 23, 4, 62, 53], ⟨147, true, (5767/50000)⟩⟩, ⟨.polynomial 47, [10, 3, 31, 63, 69, 27, 50], ⟨578, true, (14803/125000)⟩⟩, ⟨.polynomial 48, [83, 59, 72, 15, 82, 67, 55], ⟨467, true, (108277/1000000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (108277/1000000)⟩, ⟨578, true, (14803/125000)⟩, ⟨147, true, (5767/50000)⟩, ⟨256, true, (70157/500000)⟩, ⟨57, true, (145853/1000000)⟩, ⟨357, true, (83079/500000)⟩, ⟨15, true, (557/5000)⟩, ⟨13, true, (32157/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 22, [72, 80, 46, 67, 7, 18, 57], ⟨168, true, (56183/500000)⟩⟩, ⟨.polynomial 52, [10, 17, 69], ⟨37, true, (78913/250000)⟩⟩, ⟨.polynomial 26, [6, 18, 62], ⟨56, true, (363709/1000000)⟩⟩, ⟨.polynomial 27, [11, 80, 23], ⟨234, true, (383031/1000000)⟩⟩, ⟨.polynomial 50, [12, 78, 72], ⟨237, true, (9719/31250)⟩⟩, ⟨.polynomial 29, [74, 72, 4], ⟨138, true, (149183/500000)⟩⟩, ⟨.polynomial 30, [8, 23, 65], ⟨148, true, (178413/500000)⟩⟩, ⟨.polynomial 53, [17, 29], ⟨59, true, (131929/1000000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (131929/1000000)⟩, ⟨148, true, (178413/500000)⟩, ⟨138, true, (149183/500000)⟩, ⟨237, true, (9719/31250)⟩, ⟨234, true, (383031/1000000)⟩, ⟨56, true, (363709/1000000)⟩, ⟨37, true, (78913/250000)⟩, ⟨168, true, (56183/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 32, [4], ⟨123, true, (383031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [66, 35, 91, 7, 16, 61], ⟨137, false, (257513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [67, 36, 92, 8, 16, 80, 76], ⟨157, true, (90253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [26, 79, 27, 20, 94, 84, 76], ⟨456, true, (5611/50000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [36, 12, 28, 94, 4, 75, 22], ⟨579, true, (4329/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [35, 73, 29, 17, 97, 86, 33], ⟨347, true, (110451/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 33, 17, 22, 99, 21, 20], ⟨16, true, (102693/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [66, 26, 84, 34, 72, 98, 61], ⟨46, false, (282431/500000)⟩⟩]
def state39 : List Endpoint := [⟨46, false, (282431/500000)⟩, ⟨16, true, (102693/1000000)⟩, ⟨347, true, (110451/500000)⟩, ⟨579, true, (4329/31250)⟩, ⟨456, true, (5611/50000)⟩, ⟨157, true, (90253/500000)⟩, ⟨137, false, (257513/500000)⟩, ⟨123, true, (383031/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨46, false, (282431/500000)⟩, ⟨16, true, (102693/1000000)⟩, ⟨347, true, (110451/500000)⟩, ⟨579, true, (4329/31250)⟩, ⟨456, true, (5611/50000)⟩, ⟨157, true, (90253/500000)⟩, ⟨137, false, (257513/500000)⟩, ⟨123, true, (383031/1000000)⟩, ⟨148, true, (178413/500000)⟩, ⟨138, true, (149183/500000)⟩, ⟨237, true, (9719/31250)⟩, ⟨56, true, (363709/1000000)⟩, ⟨578, true, (14803/125000)⟩, ⟨147, true, (5767/50000)⟩, ⟨357, true, (83079/500000)⟩, ⟨15, true, (557/5000)⟩, ⟨13, true, (32157/250000)⟩, ⟨156, false, (39273/62500)⟩, ⟨478, true, (74243/500000)⟩, ⟨137, true, (63901/200000)⟩, ⟨167, true, (26701/200000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 17, 18, 21, 22, 23, 29, 33, 50, 55, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [27, 5, 19, 14, 32, 15], ⟨57, false, (369713/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 21, 45, 46, 33, 16, 0], ⟨56, false, (151649/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 22, 46, 47, 9, 12], ⟨236, true, (31331/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 23, 47, 48, 51, 5], ⟨346, true, (82603/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 24, 48, 49, 50, 18], ⟨356, true, (155321/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 25, 49, 50, 52, 13, 23], ⟨468, true, (150659/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [23, 26, 42, 11, 46, 14, 0], ⟨478, true, (14861/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [31, 42, 19, 12, 18, 8, 63], ⟨67, true, (124881/1000000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (124881/1000000)⟩, ⟨478, true, (14861/100000)⟩, ⟨468, true, (150659/1000000)⟩, ⟨356, true, (155321/1000000)⟩, ⟨346, true, (82603/500000)⟩, ⟨236, true, (31331/250000)⟩, ⟨56, false, (151649/250000)⟩, ⟨57, false, (369713/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [41, 66, 10], ⟨37, false, (131357/250000)⟩⟩, ⟨.polynomial 37, [6, 59, 53], ⟨237, true, (77831/250000)⟩⟩, ⟨.polynomial 2, [37, 5, 55], ⟨156, false, (314087/500000)⟩⟩, ⟨.polynomial 39, [24, 4, 46], ⟨148, true, (7139/20000)⟩⟩, ⟨.polynomial 54, [17, 48, 32], ⟨156, true, (407011/1000000)⟩⟩, ⟨.polynomial 40, [49, 16, 47], ⟨569, true, (20283/62500)⟩⟩, ⟨.polynomial 51, [74, 59, 30, 10, 42], ⟨36, true, (97881/1000000)⟩⟩, ⟨.polynomial 43, [22, 59, 5, 60, 21], ⟨236, true, (62691/500000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (62691/500000)⟩, ⟨36, true, (97881/1000000)⟩, ⟨569, true, (20283/62500)⟩, ⟨156, true, (407011/1000000)⟩, ⟨148, true, (7139/20000)⟩, ⟨156, false, (314087/500000)⟩, ⟨237, true, (77831/250000)⟩, ⟨37, false, (131357/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 44, [77, 62, 31, 23, 45], ⟨13, true, (6439/50000)⟩⟩, ⟨.polynomial 12, [0, 54, 74, 63, 42], ⟨15, true, (5571/50000)⟩⟩, ⟨.polynomial 15, [13, 76, 54, 78, 62, 77, 18], ⟨357, true, (83143/500000)⟩⟩, ⟨.polynomial 19, [78, 38, 60, 2, 77, 65, 47], ⟨57, true, (145869/1000000)⟩⟩, ⟨.polynomial 45, [75, 65, 24, 27, 73, 66, 48], ⟨256, true, (4389/31250)⟩⟩, ⟨.polynomial 46, [67, 79, 3, 23, 4, 62, 53], ⟨147, true, (115381/1000000)⟩⟩, ⟨.polynomial 47, [10, 3, 31, 63, 69, 27, 50], ⟨578, true, (11853/100000)⟩⟩, ⟨.polynomial 48, [83, 59, 72, 15, 82, 67, 55], ⟨467, true, (108281/1000000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (108281/1000000)⟩, ⟨578, true, (11853/100000)⟩, ⟨147, true, (115381/1000000)⟩, ⟨256, true, (4389/31250)⟩, ⟨57, true, (145869/1000000)⟩, ⟨357, true, (83143/500000)⟩, ⟨15, true, (5571/50000)⟩, ⟨13, true, (6439/50000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [72, 80, 46, 67, 7, 18, 57], ⟨168, true, (112417/1000000)⟩⟩, ⟨.polynomial 52, [10, 17, 69], ⟨37, true, (157881/500000)⟩⟩, ⟨.polynomial 26, [6, 18, 62], ⟨56, true, (291/800)⟩⟩, ⟨.polynomial 27, [11, 80, 23], ⟨234, true, (95897/250000)⟩⟩, ⟨.polynomial 50, [12, 78, 72], ⟨237, true, (155691/500000)⟩⟩, ⟨.polynomial 29, [74, 72, 4], ⟨138, true, (298417/1000000)⟩⟩, ⟨.polynomial 30, [8, 23, 65], ⟨148, true, (356991/1000000)⟩⟩, ⟨.polynomial 53, [17, 29], ⟨59, true, (2064/15625)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (2064/15625)⟩, ⟨148, true, (356991/1000000)⟩, ⟨138, true, (298417/1000000)⟩, ⟨237, true, (155691/500000)⟩, ⟨234, true, (95897/250000)⟩, ⟨56, true, (291/800)⟩, ⟨37, true, (157881/500000)⟩, ⟨168, true, (112417/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [4], ⟨123, true, (95897/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [66, 35, 91, 7, 16, 61], ⟨137, false, (1287/2500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [67, 36, 92, 8, 16, 80, 76], ⟨157, true, (90259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [26, 79, 27, 20, 94, 84, 76], ⟨456, true, (28057/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [36, 12, 28, 94, 4, 75, 22], ⟨579, true, (138613/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [35, 73, 29, 17, 97, 86, 33], ⟨347, true, (110499/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [69, 33, 17, 22, 99, 21, 20], ⟨16, true, (5137/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [66, 26, 84, 34, 72, 98, 61], ⟨46, false, (564651/1000000)⟩⟩]
def state44 : List Endpoint := [⟨46, false, (564651/1000000)⟩, ⟨16, true, (5137/50000)⟩, ⟨347, true, (110499/500000)⟩, ⟨579, true, (138613/1000000)⟩, ⟨456, true, (28057/250000)⟩, ⟨157, true, (90259/500000)⟩, ⟨137, false, (1287/2500)⟩, ⟨123, true, (95897/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨46, false, (564651/1000000)⟩, ⟨16, true, (5137/50000)⟩, ⟨347, true, (110499/500000)⟩, ⟨579, true, (138613/1000000)⟩, ⟨456, true, (28057/250000)⟩, ⟨157, true, (90259/500000)⟩, ⟨137, false, (1287/2500)⟩, ⟨123, true, (95897/250000)⟩, ⟨148, true, (356991/1000000)⟩, ⟨138, true, (298417/1000000)⟩, ⟨237, true, (155691/500000)⟩, ⟨56, true, (291/800)⟩, ⟨578, true, (11853/100000)⟩, ⟨147, true, (115381/1000000)⟩, ⟨357, true, (83143/500000)⟩, ⟨15, true, (5571/50000)⟩, ⟨13, true, (6439/50000)⟩, ⟨156, true, (407011/1000000)⟩, ⟨156, false, (314087/500000)⟩, ⟨478, true, (14861/100000)⟩, ⟨356, true, (155321/1000000)⟩, ⟨137, true, (63901/200000)⟩, ⟨167, true, (26701/200000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨159, false, (4394817/12550000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 17, 18, 21, 22, 23, 27, 29, 33, 35, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 5,9, true⟩, [29, 17, 47, 20, 28, 25], ⟨569, false, (601713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [30, 6, 22, 15, 35, 16], ⟨57, false, (73913/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 24, 48, 49, 36, 17, 0], ⟨56, false, (606447/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 25, 49, 50, 10, 13], ⟨236, true, (31387/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 26, 50, 51, 54, 6], ⟨346, true, (10331/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 27, 51, 52, 53, 19], ⟨356, true, (38853/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 28, 52, 53, 55, 14, 25], ⟨468, true, (9421/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [25, 29, 45, 12, 49, 15, 0], ⟨478, true, (74337/500000)⟩⟩]
def state45 : List Endpoint := [⟨478, true, (74337/500000)⟩, ⟨468, true, (9421/62500)⟩, ⟨356, true, (38853/250000)⟩, ⟨346, true, (10331/62500)⟩, ⟨236, true, (31387/250000)⟩, ⟨56, false, (606447/1000000)⟩, ⟨57, false, (73913/200000)⟩, ⟨569, false, (601713/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [34, 45, 20, 13, 19, 9, 66], ⟨67, true, (62447/500000)⟩⟩, ⟨.polynomial 35, [44, 69, 11], ⟨37, false, (131333/250000)⟩⟩, ⟨.polynomial 37, [6, 62, 56], ⟨237, true, (77887/250000)⟩⟩, ⟨.polynomial 2, [40, 5, 58], ⟨156, false, (628083/1000000)⟩⟩, ⟨.polynomial 39, [25, 4, 49], ⟨148, true, (71411/200000)⟩⟩, ⟨.polynomial 54, [18, 51, 35], ⟨156, true, (407023/1000000)⟩⟩, ⟨.polynomial 40, [52, 17, 50], ⟨569, true, (324613/1000000)⟩⟩, ⟨.polynomial 51, [77, 62, 31, 10, 45], ⟨36, true, (48961/500000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (48961/500000)⟩, ⟨569, true, (324613/1000000)⟩, ⟨156, true, (407023/1000000)⟩, ⟨148, true, (71411/200000)⟩, ⟨156, false, (628083/1000000)⟩, ⟨237, true, (77887/250000)⟩, ⟨37, false, (131333/250000)⟩, ⟨67, true, (62447/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 43, [23, 62, 5, 63, 22], ⟨236, true, (62789/500000)⟩⟩, ⟨.polynomial 44, [80, 65, 32, 24, 48], ⟨13, true, (4027/31250)⟩⟩, ⟨.polynomial 12, [0, 57, 77, 66, 45], ⟨15, true, (13929/125000)⟩⟩, ⟨.polynomial 55, [26, 58, 72, 67, 50], ⟨139, true, (120377/1000000)⟩⟩, ⟨.polynomial 15, [14, 80, 58, 82, 66, 81, 20], ⟨357, true, (41591/250000)⟩⟩, ⟨.polynomial 19, [82, 42, 64, 3, 81, 69, 51], ⟨57, true, (72939/500000)⟩⟩, ⟨.polynomial 45, [79, 69, 26, 29, 77, 70, 52], ⟨256, true, (70261/500000)⟩⟩, ⟨.polynomial 46, [71, 83, 4, 25, 5, 66, 57], ⟨147, true, (23081/200000)⟩⟩]
def state47 : List Endpoint := [⟨147, true, (23081/200000)⟩, ⟨256, true, (70261/500000)⟩, ⟨57, true, (72939/500000)⟩, ⟨357, true, (41591/250000)⟩, ⟨139, true, (120377/1000000)⟩, ⟨15, true, (13929/125000)⟩, ⟨13, true, (4027/31250)⟩, ⟨236, true, (62789/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 47, [11, 3, 33, 67, 73, 29, 54], ⟨578, true, (29647/250000)⟩⟩, ⟨.polynomial 48, [87, 63, 76, 16, 86, 71, 59], ⟨467, true, (108283/1000000)⟩⟩, ⟨.polynomial 52, [10, 17, 72], ⟨37, true, (39477/125000)⟩⟩, ⟨.polynomial 56, [11, 85, 72], ⟨38, true, (141961/500000)⟩⟩, ⟨.polynomial 26, [6, 19, 66], ⟨56, true, (90943/250000)⟩⟩, ⟨.polynomial 27, [12, 84, 24], ⟨234, true, (191937/500000)⟩⟩, ⟨.polynomial 50, [13, 82, 76], ⟨237, true, (155789/500000)⟩⟩, ⟨.polynomial 30, [7, 23, 68], ⟨148, true, (357079/1000000)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (357079/1000000)⟩, ⟨237, true, (155789/500000)⟩, ⟨234, true, (191937/500000)⟩, ⟨56, true, (90943/250000)⟩, ⟨38, true, (141961/500000)⟩, ⟨37, true, (39477/125000)⟩, ⟨467, true, (108283/1000000)⟩, ⟨578, true, (29647/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [17, 29], ⟨59, true, (66089/500000)⟩⟩, ⟨.polynomial 57, [4, 32], ⟨69, true, (74903/500000)⟩⟩, ⟨.polynomial 32, [4], ⟨123, true, (191937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [70, 37, 95, 8, 17, 65], ⟨137, false, (514663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [71, 38, 96, 9, 17, 84, 80], ⟨157, true, (7221/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 16, 15, 10, 96, 17, 76], ⟨179, true, (24389/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 84, 29, 22, 99, 89, 81], ⟨456, true, (14029/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [39, 13, 30, 99, 11, 88, 84], ⟨378, true, (129613/1000000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (129613/1000000)⟩, ⟨456, true, (14029/125000)⟩, ⟨179, true, (24389/250000)⟩, ⟨157, true, (7221/40000)⟩, ⟨137, false, (514663/1000000)⟩, ⟨123, true, (191937/500000)⟩, ⟨69, true, (74903/500000)⟩, ⟨59, true, (66089/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨378, true, (129613/1000000)⟩, ⟨456, true, (14029/125000)⟩, ⟨179, true, (24389/250000)⟩, ⟨157, true, (7221/40000)⟩, ⟨137, false, (514663/1000000)⟩, ⟨123, true, (191937/500000)⟩, ⟨69, true, (74903/500000)⟩, ⟨59, true, (66089/500000)⟩, ⟨148, true, (357079/1000000)⟩, ⟨237, true, (155789/500000)⟩, ⟨56, true, (90943/250000)⟩, ⟨467, true, (108283/1000000)⟩, ⟨578, true, (29647/250000)⟩, ⟨256, true, (70261/500000)⟩, ⟨57, true, (72939/500000)⟩, ⟨357, true, (41591/250000)⟩, ⟨15, true, (13929/125000)⟩, ⟨13, true, (4027/31250)⟩, ⟨236, true, (62789/500000)⟩, ⟨569, true, (324613/1000000)⟩, ⟨156, true, (407023/1000000)⟩, ⟨156, false, (628083/1000000)⟩, ⟨67, true, (62447/500000)⟩, ⟨478, true, (74337/500000)⟩, ⟨356, true, (38853/250000)⟩, ⟨346, true, (10331/62500)⟩, ⟨56, false, (606447/1000000)⟩, ⟨46, false, (564651/1000000)⟩, ⟨137, true, (63901/200000)⟩, ⟨167, true, (26701/200000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨158, false, (2600931593/3150050000)⟩, ⟨139, false, (8618742594109/12550000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨125, true, (215608054259/627500000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 17, 18, 19, 21, 22, 23, 25, 26, 28, 31, 32, 34, 35, 37, 40, 61, 62, 63, 64, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [27, 11, 22, 65, 7, 46, 19], ⟨579, true, (6933/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [27, 44, 23, 15, 68, 57, 26], ⟨347, true, (55261/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [40, 26, 15, 20, 70, 19, 18], ⟨16, true, (51383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,4, false⟩, [37, 23, 55, 27, 43, 69, 34], ⟨46, false, (564553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,1, true⟩, [38, 24, 56, 28, 39, 53], ⟨146, false, (307489/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [39, 8, 33, 20, 44, 21], ⟨57, false, (14779/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [10, 35, 57, 58, 45, 22, 0], ⟨56, false, (606357/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 36, 58, 59, 12, 16], ⟨236, true, (31417/250000)⟩⟩]
def state50 : List Endpoint := [⟨236, true, (31417/250000)⟩, ⟨56, false, (606357/1000000)⟩, ⟨57, false, (14779/40000)⟩, ⟨146, false, (307489/500000)⟩, ⟨46, false, (564553/1000000)⟩, ⟨16, true, (51383/500000)⟩, ⟨347, true, (55261/250000)⟩, ⟨579, true, (6933/50000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 37, 59, 60, 63, 6], ⟨346, true, (165349/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 38, 60, 61, 62, 24], ⟨356, true, (38867/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [14, 39, 61, 62, 64, 18, 33], ⟨468, true, (150779/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [32, 40, 54, 14, 58, 19, 0], ⟨478, true, (148709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [44, 54, 24, 15, 22, 9, 75], ⟨67, true, (1249/10000)⟩⟩, ⟨.polynomial 58, [78, 0, 24], ⟨46, true, (326183/1000000)⟩⟩, ⟨.polynomial 37, [6, 71, 65], ⟨237, true, (77917/250000)⟩⟩, ⟨.polynomial 2, [49, 5, 67], ⟨156, false, (628027/1000000)⟩⟩]
def state51 : List Endpoint := [⟨156, false, (628027/1000000)⟩, ⟨237, true, (77917/250000)⟩, ⟨46, true, (326183/1000000)⟩, ⟨67, true, (1249/10000)⟩, ⟨478, true, (148709/1000000)⟩, ⟨468, true, (150779/1000000)⟩, ⟨356, true, (38867/250000)⟩, ⟨346, true, (165349/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 54, [19, 59, 45], ⟨156, true, (40703/100000)⟩⟩, ⟨.polynomial 40, [60, 16, 58], ⟨569, true, (16233/50000)⟩⟩, ⟨.polynomial 51, [85, 70, 35, 9, 53], ⟨36, true, (48973/500000)⟩⟩, ⟨.polynomial 43, [24, 70, 4, 71, 23], ⟨236, true, (31421/250000)⟩⟩, ⟨.polynomial 59, [79, 2, 33, 64, 4], ⟨259, true, (6201/31250)⟩⟩, ⟨.polynomial 44, [89, 74, 37, 26, 57], ⟨13, true, (32227/250000)⟩⟩, ⟨.polynomial 12, [0, 66, 86, 75, 55], ⟨15, true, (55719/500000)⟩⟩, ⟨.polynomial 60, [28, 6, 82, 75, 57], ⟨126, true, (107361/500000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (107361/500000)⟩, ⟨15, true, (55719/500000)⟩, ⟨13, true, (32227/250000)⟩, ⟨259, true, (6201/31250)⟩, ⟨236, true, (31421/250000)⟩, ⟨36, true, (48973/500000)⟩, ⟨569, true, (16233/50000)⟩, ⟨156, true, (40703/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨126, true, (107361/500000)⟩, ⟨15, true, (55719/500000)⟩, ⟨13, true, (32227/250000)⟩, ⟨259, true, (6201/31250)⟩, ⟨236, true, (31421/250000)⟩, ⟨36, true, (48973/500000)⟩, ⟨569, true, (16233/50000)⟩, ⟨156, true, (40703/100000)⟩, ⟨46, true, (326183/1000000)⟩, ⟨67, true, (1249/10000)⟩, ⟨478, true, (148709/1000000)⟩, ⟨356, true, (38867/250000)⟩, ⟨346, true, (165349/1000000)⟩, ⟨56, false, (606357/1000000)⟩, ⟨146, false, (307489/500000)⟩, ⟨46, false, (564553/1000000)⟩, ⟨347, true, (55261/250000)⟩, ⟨378, true, (129613/1000000)⟩, ⟨456, true, (14029/125000)⟩, ⟨179, true, (24389/250000)⟩, ⟨123, true, (191937/500000)⟩, ⟨69, true, (74903/500000)⟩, ⟨59, true, (66089/500000)⟩, ⟨467, true, (108283/1000000)⟩, ⟨137, true, (63901/200000)⟩, ⟨167, true, (26701/200000)⟩, ⟨345, false, (153/500)⟩, ⟨14, true, (55977/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (26224608419/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (26747/50000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 17, 19, 20, 22, 24, 25, 26, 29, 30, 31, 35, 52, 53, 54, 55, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 55, [20, 37, 48, 44, 30], ⟨139, true, (120409/1000000)⟩⟩, ⟨.polynomial 15, [12, 55, 37, 57, 43, 56, 16], ⟨357, true, (83201/500000)⟩⟩, ⟨.polynomial 19, [57, 26, 42, 4, 56, 46, 31], ⟨57, true, (72941/500000)⟩⟩, ⟨.polynomial 45, [54, 46, 21, 23, 52, 47, 32], ⟨256, true, (140561/1000000)⟩⟩, ⟨.polynomial 61, [0, 3, 10, 24, 7, 47, 32], ⟨269, true, (91277/500000)⟩⟩, ⟨.polynomial 46, [49, 59, 6, 21, 7, 45, 37], ⟨147, true, (115417/1000000)⟩⟩, ⟨.polynomial 62, [12, 60, 27, 46, 28, 29, 19], ⟨479, true, (771/8000)⟩⟩, ⟨.polynomial 49, [63, 42, 34, 24, 9, 17, 36], ⟨78, true, (56031/500000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (56031/500000)⟩, ⟨479, true, (771/8000)⟩, ⟨147, true, (115417/1000000)⟩, ⟨269, true, (91277/500000)⟩, ⟨256, true, (140561/1000000)⟩, ⟨57, true, (72941/500000)⟩, ⟨357, true, (83201/500000)⟩, ⟨139, true, (120409/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [58, 42, 8, 1, 57, 27, 22], ⟨279, true, (64649/500000)⟩⟩, ⟨.polynomial 52, [14, 18, 51], ⟨37, true, (157923/500000)⟩⟩, ⟨.polynomial 56, [15, 62, 51], ⟨38, true, (141973/500000)⟩⟩, ⟨.polynomial 25, [65, 3, 21], ⟨48, true, (353771/1000000)⟩⟩, ⟨.polynomial 27, [16, 61, 24], ⟨234, true, (384033/1000000)⟩⟩, ⟨.polynomial 50, [17, 60, 55], ⟨237, true, (77921/250000)⟩⟩, ⟨.polynomial 30, [8, 24, 49], ⟨148, true, (178563/500000)⟩⟩, ⟨.polynomial 32, [2], ⟨123, true, (384033/1000000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (384033/1000000)⟩, ⟨148, true, (178563/500000)⟩, ⟨237, true, (77921/250000)⟩, ⟨234, true, (384033/1000000)⟩, ⟨48, true, (353771/1000000)⟩, ⟨38, true, (141973/500000)⟩, ⟨37, true, (157923/500000)⟩, ⟨279, true, (64649/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [49, 32, 70, 6, 18, 45], ⟨137, false, (128649/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [30, 53, 26, 14, 73, 63, 29], ⟨347, true, (13817/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [47, 12, 42, 0, 2, 68], ⟨127, true, (245569/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 44, 61, 62, 3, 5], ⟨236, true, (31433/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 45, 62, 63, 64, 18], ⟨356, true, (31099/200000)⟩⟩]
def state55 : List Endpoint := [⟨356, true, (31099/200000)⟩, ⟨236, true, (31433/250000)⟩, ⟨127, true, (245569/1000000)⟩, ⟨347, true, (13817/62500)⟩, ⟨137, false, (128649/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-353771/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-384033/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor5 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-178563/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-31433/250000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-16233/50000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-40703/100000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-77921/250000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-13817/62500),[])]
def factor12 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-31099/200000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-83201/500000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-91277/500000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-64649/500000),[])]
def factor19 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-115417/1000000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-326183/1000000),[])]
def factor21 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-245569/1000000),[])]
def factor25 : Polynomial := [(1,[5]),(-1,[3])]
def factor26 : Polynomial := [(1,[2]),(-1,[4])]
def factor27 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation29
def factor29 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (1038361/1000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-40628611/251000000),[1, 13]), ((220/251),[5, 12]), ((40628611/251000000),[1, 5]), ((-1038361/1000000),[5]), ((1038361/1000000),[13]), ((-1038361/1000000),[3, 12])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-141973/500000),[])]
def factor32 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-63901/200000),[])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor41 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (353771/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((353771/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (384033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((384033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (178563/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((178563/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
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
  · have he := hb (⟨236, true, (31433/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((31433/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (16233/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((16233/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (40703/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((40703/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (77921/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((77921/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (13817/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((13817/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (31099/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((31099/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (83201/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((83201/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (91277/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((91277/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (64649/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((64649/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (115417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((115417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (326183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((326183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (245569/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((245569/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation29.terms (by simpa [CoordinateRelation29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (1023/2500) (3049/10000) (3049/10000) (1038361/1000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (1023/2500) (5275891581/31500500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨245, true, (5275891581/31500500000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨124, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨38, true, (141973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((141973/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (63901/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((63901/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := p.simple_cap_costs.2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((125047/1000000),(571247/1000000)), ((24803/200000),(208921/500000)), ((89043/125000),(54227/62500)), ((89043/125000),(54227/62500)), ((89043/125000),(54227/62500)), ((89043/125000),(874953/1000000)), ((40129/100000),(69231/100000)), ((84529/500000),(109421/250000)), ((93461/200000),(345973/500000)), ((115287/250000),(136939/200000)), ((174629/200000),1), ((166663/1000000),(51289/100000)), ((24803/200000),(59817/125000)), ((858917/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(109587/250000)), ((140413/250000),(220/251)), ((355343/500000),(220/251)), ((154927/250000),(220/251)), ((26747/50000),(220/251)), ((8067/31250),(91949/125000)), ((31/251),(4697/8000)), ((113017/500000),(147117/200000)), ((370523/1000000),(156699/200000)), ((729523/1000000),1), ((31/251),(519369/1000000)), ((31/251),(521797/1000000)), ((28263/40000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,11,false,(130681/250000)⟩, ⟨2,1,false,(109587/250000)⟩, ⟨2,2,true,(140413/250000)⟩, ⟨3,10,true,(729523/1000000)⟩, ⟨4,4,true,(154927/250000)⟩, ⟨5,11,false,(519369/1000000)⟩, ⟨6,13,true,(28263/40000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(109587/250000)), ((140413/250000),(220/251)), ((355343/500000),(220/251)), ((154927/250000),(220/251)), ((26747/50000),(220/251)), ((52811/200000),(727571/1000000)), ((166977/1000000),(257881/500000)), ((113017/500000),(734673/1000000)), ((413929/1000000),(156699/200000)), ((729523/1000000),1), ((31/251),(519369/1000000)), ((31/251),(486757/1000000)), ((28263/40000),1)]
def cutGroup1 : List Cut := [⟨7,7,true,(166977/1000000)⟩, ⟨8,7,false,(284419/500000)⟩, ⟨8,12,false,(486757/1000000)⟩, ⟨9,7,false,(257881/500000)⟩, ⟨10,9,true,(413929/1000000)⟩, ⟨11,8,false,(734673/1000000)⟩, ⟨12,6,true,(52811/200000)⟩, ⟨13,6,false,(727571/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(109587/250000)), ((140413/250000),(220/251)), ((355343/500000),(220/251)), ((154927/250000),(220/251)), ((26747/50000),(220/251)), ((306059/1000000),(721/1000)), ((166977/1000000),(466357/1000000)), ((252803/1000000),(710093/1000000)), ((413929/1000000),(348129/500000)), ((729523/1000000),1), ((31/251),(519369/1000000)), ((31/251),(486757/1000000)), ((28263/40000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(726147/1000000)⟩, ⟨15,6,false,(721/1000)⟩, ⟨16,8,false,(710093/1000000)⟩, ⟨17,6,true,(306059/1000000)⟩, ⟨18,8,true,(252803/1000000)⟩, ⟨19,9,false,(380539/500000)⟩, ⟨20,7,false,(466357/1000000)⟩, ⟨21,9,false,(348129/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(109587/250000)), ((154927/250000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((396587/1000000),(721/1000)), ((166977/1000000),(449247/1000000)), ((9549/31250),(710093/1000000)), ((103497/250000),(348129/500000)), ((729523/1000000),1), ((31/251),(519369/1000000)), ((31/251),(486757/1000000)), ((28263/40000),1)]
def cutGroup3 : List Cut := [⟨22,7,false,(232689/500000)⟩, ⟨23,6,true,(396587/1000000)⟩, ⟨24,8,true,(9549/31250)⟩, ⟨25,5,true,(355343/500000)⟩, ⟨26,2,true,(154927/250000)⟩, ⟨27,7,false,(449247/1000000)⟩, ⟨27,9,true,(103497/250000)⟩, ⟨28,4,true,(355343/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(31657/55000)), ((31/251),(109587/250000)), ((355343/500000),(869249/1000000)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((396587/1000000),(721/1000)), ((168599/1000000),(449247/1000000)), ((9549/31250),(710093/1000000)), ((103497/250000),(348129/500000)), ((871327/1000000),1), ((165223/1000000),(519369/1000000)), ((31/251),(486757/1000000)), ((857557/1000000),1)]
def cutGroup4 : List Cut := [⟨29,2,true,(355343/500000)⟩, ⟨30,13,true,(724637/1000000)⟩, ⟨31,11,true,(165223/1000000)⟩, ⟨3,2,false,(869249/1000000)⟩, ⟨3,10,true,(871327/1000000)⟩, ⟨32,13,true,(401843/500000)⟩, ⟨6,13,true,(857557/1000000)⟩, ⟨7,7,true,(168599/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(31657/55000)), ((31/251),(210797/500000)), ((355343/500000),(869249/1000000)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((355343/500000),(220/251)), ((396587/1000000),(697139/1000000)), ((168599/1000000),(449247/1000000)), ((58/125),(69911/100000)), ((90033/200000),(692953/1000000)), ((871327/1000000),1), ((165223/1000000),(519369/1000000)), ((31/251),(485997/1000000)), ((857557/1000000),1)]
def cutGroup5 : List Cut := [⟨8,12,false,(485997/1000000)⟩, ⟨10,1,false,(210797/500000)⟩, ⟨10,9,true,(8359/20000)⟩, ⟨33,8,true,(58/125)⟩, ⟨33,9,true,(90033/200000)⟩, ⟨13,6,false,(697139/1000000)⟩, ⟨14,8,false,(69911/100000)⟩, ⟨21,9,false,(692953/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124707/1000000),(31657/55000)), ((123903/1000000),(210797/500000)), ((355343/500000),(869249/1000000)), ((355343/500000),(875293/1000000)), ((355343/500000),(869249/1000000)), ((355343/500000),(875293/1000000)), ((398209/1000000),(697139/1000000)), ((168599/1000000),(222971/500000)), ((58/125),(69911/100000)), ((90033/200000),(692953/1000000)), ((871327/1000000),1), ((165223/1000000),(519369/1000000)), ((123903/1000000),(485997/1000000)), ((857557/1000000),1)]
def cutGroup6 : List Cut := [⟨23,6,true,(398209/1000000)⟩, ⟨26,4,false,(869249/1000000)⟩, ⟨34,0,true,(124707/1000000)⟩, ⟨35,3,false,(875293/1000000)⟩, ⟨36,5,false,(875293/1000000)⟩, ⟨37,12,true,(123903/1000000)⟩, ⟨38,1,true,(123903/1000000)⟩, ⟨27,7,false,(222971/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62387/500000),(114409/200000)), ((61957/500000),(210797/500000)), ((355343/500000),(869249/1000000)), ((89043/125000),(869249/1000000)), ((355343/500000),(869249/1000000)), ((355343/500000),(875293/1000000)), ((398209/1000000),(697139/1000000)), ((168599/1000000),(222971/500000)), ((58/125),(69911/100000)), ((225607/500000),(692953/1000000)), ((871327/1000000),1), ((166663/1000000),(257739/500000)), ((123903/1000000),(485997/1000000)), ((857557/1000000),1)]
def cutGroup7 : List Cut := [⟨28,3,false,(869249/1000000)⟩, ⟨39,0,false,(114409/200000)⟩, ⟨40,9,true,(225607/500000)⟩, ⟨41,0,true,(62387/500000)⟩, ⟨42,1,true,(61957/500000)⟩, ⟨31,11,true,(166663/1000000)⟩, ⟨0,3,true,(89043/125000)⟩, ⟨1,11,false,(257739/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((62387/500000),(114409/200000)), ((61957/500000),(210797/500000)), ((355343/500000),(54227/62500)), ((89043/125000),(869249/1000000)), ((355343/500000),(869249/1000000)), ((355343/500000),(109403/125000)), ((398209/1000000),(697139/1000000)), ((84529/500000),(222971/500000)), ((58/125),(69911/100000)), ((225607/500000),(692953/1000000)), ((174629/200000),1), ((166663/1000000),(51289/100000)), ((61957/500000),(59817/125000)), ((858917/1000000),1)]
def cutGroup8 : List Cut := [⟨43,12,true,(61957/500000)⟩, ⟨3,2,false,(54227/62500)⟩, ⟨3,10,true,(174629/200000)⟩, ⟨5,11,false,(51289/100000)⟩, ⟨6,5,false,(109403/125000)⟩, ⟨6,13,true,(858917/1000000)⟩, ⟨7,7,true,(84529/500000)⟩, ⟨8,12,false,(59817/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62387/500000),(114409/200000)), ((61957/500000),(208921/500000)), ((355343/500000),(54227/62500)), ((89043/125000),(869249/1000000)), ((355343/500000),(869249/1000000)), ((89043/125000),(109403/125000)), ((40129/100000),(69231/100000)), ((84529/500000),(222971/500000)), ((93461/200000),(345973/500000)), ((115287/250000),(136939/200000)), ((174629/200000),1), ((166663/1000000),(51289/100000)), ((61957/500000),(59817/125000)), ((858917/1000000),1)]
def cutGroup9 : List Cut := [⟨10,1,false,(208921/500000)⟩, ⟨33,8,true,(93461/200000)⟩, ⟨33,9,true,(115287/250000)⟩, ⟨13,6,false,(69231/100000)⟩, ⟨14,8,false,(345973/500000)⟩, ⟨21,9,false,(136939/200000)⟩, ⟨23,6,true,(40129/100000)⟩, ⟨25,5,true,(89043/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((125047/1000000),(114409/200000)), ((24803/200000),(208921/500000)), ((355343/500000),(54227/62500)), ((89043/125000),(54227/62500)), ((89043/125000),(54227/62500)), ((89043/125000),(874953/1000000)), ((40129/100000),(69231/100000)), ((84529/500000),(109421/250000)), ((93461/200000),(345973/500000)), ((115287/250000),(136939/200000)), ((174629/200000),1), ((166663/1000000),(51289/100000)), ((24803/200000),(59817/125000)), ((858917/1000000),1)]
def cutGroup10 : List Cut := [⟨26,4,false,(54227/62500)⟩, ⟨34,0,true,(125047/1000000)⟩, ⟨36,5,false,(874953/1000000)⟩, ⟨37,12,true,(24803/200000)⟩, ⟨38,1,true,(24803/200000)⟩, ⟨27,7,false,(109421/250000)⟩, ⟨28,3,false,(54227/62500)⟩, ⟨28,4,true,(89043/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨39,0,false,(571247/1000000)⟩, ⟨29,2,true,(89043/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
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
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_bounds p hbox hs hstate55


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-171421163767/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-26400581949/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((16565696423/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-37564702511/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((22199094653/250000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2807865539/50000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7122552309/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1083473413/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-18832434861/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-29785178539/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11062643441/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-12127485817/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((1946155241/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((77129949291/125000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨158, false, (47569143587/62500000000)⟩, ⟨378, false, (32263467763/100000000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨137, false, (59150997771/125000000000)⟩, ⟨357, false, (400327/1000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨124, false, (174809017237/200000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨46, false, (12147585987/20000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (367097568487/1000000000000)⟩, ⟨157, true, (1204052237/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (89043/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (73591191/500000000)⟩, ⟨134, true, (89043/125000)⟩, ⟨345, true, (8273/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (101806781983/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (13111670793/62500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (24639628013/200000000000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (141097/1000000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨27, true, (2002333077/20000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (47569143587/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((47569143587/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (32263467763/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((32263467763/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (9225965609/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((9225965609/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (59150997771/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((59150997771/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (400327/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((400327/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (54227/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((54227/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (108717241197/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((108717241197/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (235473198691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((235473198691/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (81138710987/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((81138710987/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (174809017237/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((174809017237/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (40324119059/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((40324119059/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) false (12147585987/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
              [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((12147585987/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54227/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54227/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (10355001379/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10355001379/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (367097568487/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-367097568487/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (1204052237/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-1204052237/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16282758803/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16282758803/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (89043/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-89043/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (73591191/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-73591191/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (89043/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-89043/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (8273/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-8273/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (101806781983/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-101806781983/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (89043/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-89043/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (13111670793/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-13111670793/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (24639628013/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-24639628013/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (141097/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-141097/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (2144998621/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2144998621/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (89043/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-89043/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (2002333077/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-2002333077/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 5 1 7
def clause : Clause := [[(-1,[135, 47]), (1,[157, 34]), (-1,[137, 45]), (-1,[357, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (-1,[367, 45]), (1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 0 1 6 8
def clause : Clause := [[(-1,[16, 348]), (1,[168, 34]), (-1,[68, 134]), (-1,[18, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 4 5 1 6 7
def clause : Clause := [[(1,[156, 347]), (-1,[167, 345]), (-1,[567, 134]), (-1,[157, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (1,[147, 35]), (-1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 1 7 8
def clause : Clause := [[(-1,[17, 358]), (-1,[178, 35]), (1,[78, 135]), (-1,[18, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 2 4 7
def clause : Clause := [[(-1,[24, 137]), (-1,[247, 13]), (-1,[47, 123]), (1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 8 3 5 1 7
def clause : Clause := [[(1,[135, 478]), (-1,[157, 348]), (-1,[137, 458]), (-1,[357, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (7,5,4,8,3) false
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
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(1,[34, 147]), (-1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(1,[37, 147]), (-1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (-1,[47]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    signed_clause hs C76.terms (by
      have h := p.upper_area.2
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [59, 51, 41], ⟨24, true, (71529/250000)⟩⟩, ⟨.polynomial 1, [6, 34, 32], ⟨156, false, (21301/31250)⟩⟩, ⟨.polynomial 2, [5, 33, 31], ⟨167, false, (35901/125000)⟩⟩, ⟨.polynomial 3, [64, 55, 63, 61, 17], ⟨13, true, (28139/250000)⟩⟩, ⟨.polynomial 4, [61, 55, 59, 57, 17], ⟨57, true, (34441/250000)⟩⟩, ⟨.polynomial 5, [62, 40, 59, 43, 18], ⟨358, true, (124551/1000000)⟩⟩, ⟨.polynomial 6, [51, 35, 50, 37, 9], ⟨236, true, (96061/1000000)⟩⟩, ⟨.polynomial 7, [44, 36, 43, 38, 10], ⟨346, true, (168923/1000000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (168923/1000000)⟩, ⟨236, true, (96061/1000000)⟩, ⟨358, true, (124551/1000000)⟩, ⟨57, true, (34441/250000)⟩, ⟨13, true, (28139/250000)⟩, ⟨167, false, (35901/125000)⟩, ⟨156, false, (21301/31250)⟩, ⟨24, true, (71529/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [42, 37, 40, 39, 11], ⟨356, true, (79137/500000)⟩⟩, ⟨.polynomial 9, [69, 31, 56, 52, 16], ⟨14, true, (31807/200000)⟩⟩, ⟨.polynomial 10, [6, 29, 57, 44, 12], ⟨15, true, (32481/250000)⟩⟩, ⟨.polynomial 11, [54, 30, 51, 38, 19], ⟨149, true, (12249/125000)⟩⟩, ⟨.polynomial 12, [67, 30, 7, 41, 16], ⟨67, true, (48409/500000)⟩⟩, ⟨.polynomial 13, [43, 31, 42, 34, 10], ⟨357, true, (70123/500000)⟩⟩, ⟨.polynomial 14, [48, 65, 44, 67, 0, 4, 27], ⟨157, true, (10293/62500)⟩⟩, ⟨.polynomial 15, [6, 66, 33, 73, 44, 68, 26], ⟨357, true, (39193/250000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (39193/250000)⟩, ⟨157, true, (10293/62500)⟩, ⟨357, true, (70123/500000)⟩, ⟨67, true, (48409/500000)⟩, ⟨149, true, (12249/125000)⟩, ⟨15, true, (32481/250000)⟩, ⟨14, true, (31807/200000)⟩, ⟨356, true, (79137/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [47, 57, 45, 59, 46, 58, 26], ⟨167, true, (78151/500000)⟩⟩, ⟨.polynomial 17, [67, 52, 63, 54, 65, 9, 30], ⟨168, true, (115533/1000000)⟩⟩, ⟨.polynomial 18, [1, 56, 36, 55, 3, 10, 16], ⟨347, true, (42089/250000)⟩⟩, ⟨.polynomial 19, [9, 3, 68, 57, 70, 53, 31], ⟨147, true, (119279/1000000)⟩⟩, ⟨.polynomial 20, [69, 14, 36, 77, 68, 4, 25], ⟨78, true, (22393/200000)⟩⟩, ⟨.polynomial 21, [20, 51, 62, 17, 72, 66, 27], ⟨27, true, (126249/1000000)⟩⟩, ⟨.polynomial 22, [75, 52, 48, 18, 73, 56, 28], ⟨57, true, (35813/250000)⟩⟩, ⟨.polynomial 23, [8, 58, 53, 48, 7, 46, 28], ⟨478, true, (9797/100000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (9797/100000)⟩, ⟨57, true, (35813/250000)⟩, ⟨27, true, (126249/1000000)⟩, ⟨78, true, (22393/200000)⟩, ⟨147, true, (119279/1000000)⟩, ⟨347, true, (42089/250000)⟩, ⟨168, true, (115533/1000000)⟩, ⟨167, true, (78151/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 7, 51, 53, 61, 42, 29], ⟨467, true, (114163/1000000)⟩⟩, ⟨.polynomial 25, [3, 76, 66], ⟨24, true, (312249/1000000)⟩⟩, ⟨.polynomial 26, [39, 77, 7], ⟨37, false, (113409/200000)⟩⟩, ⟨.polynomial 27, [39, 83, 18], ⟨56, false, (308179/500000)⟩⟩, ⟨.polynomial 28, [84, 15, 57], ⟨37, true, (141409/500000)⟩⟩, ⟨.polynomial 29, [80, 8, 5], ⟨48, true, (60587/200000)⟩⟩, ⟨.polynomial 30, [7, 17, 48], ⟨56, true, (33307/100000)⟩⟩, ⟨.polynomial 31, [24, 73, 23], ⟨234, true, (11187/31250)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (11187/31250)⟩, ⟨56, true, (33307/100000)⟩, ⟨48, true, (60587/200000)⟩, ⟨37, true, (141409/500000)⟩, ⟨56, false, (308179/500000)⟩, ⟨37, false, (113409/200000)⟩, ⟨24, true, (312249/1000000)⟩, ⟨467, true, (114163/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [25, 71, 61], ⟨237, true, (282061/1000000)⟩⟩, ⟨.polynomial 33, [38, 24, 64], ⟨156, false, (308179/500000)⟩⟩, ⟨.polynomial 34, [65, 63, 17], ⟨137, true, (171151/500000)⟩⟩, ⟨.polynomial 35, [66, 63, 17], ⟨138, true, (301533/1000000)⟩⟩, ⟨.polynomial 36, [16, 12, 52], ⟨148, true, (310249/1000000)⟩⟩, ⟨.polynomial 37, [22, 55, 20], ⟨156, true, (41399/100000)⟩⟩, ⟨.polynomial 37, [4, 56, 21], ⟨157, false, (22941/62500)⟩⟩, ⟨.polynomial 38, [23, 40], ⟨578, true, (107329/1000000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (107329/1000000)⟩, ⟨157, false, (22941/62500)⟩, ⟨156, true, (41399/100000)⟩, ⟨148, true, (310249/1000000)⟩, ⟨138, true, (301533/1000000)⟩, ⟨137, true, (171151/500000)⟩, ⟨156, false, (308179/500000)⟩, ⟨237, true, (282061/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (107329/1000000)⟩, ⟨157, false, (22941/62500)⟩, ⟨156, true, (41399/100000)⟩, ⟨148, true, (310249/1000000)⟩, ⟨138, true, (301533/1000000)⟩, ⟨137, true, (171151/500000)⟩, ⟨237, true, (282061/1000000)⟩, ⟨234, true, (11187/31250)⟩, ⟨56, true, (33307/100000)⟩, ⟨48, true, (60587/200000)⟩, ⟨37, true, (141409/500000)⟩, ⟨56, false, (308179/500000)⟩, ⟨37, false, (113409/200000)⟩, ⟨24, true, (312249/1000000)⟩, ⟨467, true, (114163/1000000)⟩, ⟨57, true, (35813/250000)⟩, ⟨147, true, (119279/1000000)⟩, ⟨347, true, (42089/250000)⟩, ⟨167, true, (78151/500000)⟩, ⟨357, true, (39193/250000)⟩, ⟨67, true, (48409/500000)⟩, ⟨149, true, (12249/125000)⟩, ⟨15, true, (32481/250000)⟩, ⟨14, true, (31807/200000)⟩, ⟨356, true, (79137/500000)⟩, ⟨346, true, (168923/1000000)⟩, ⟨236, true, (96061/1000000)⟩, ⟨358, true, (124551/1000000)⟩, ⟨167, false, (35901/125000)⟩, ⟨158, false, (47569143587/62500000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨137, false, (59150997771/125000000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨124, false, (174809017237/200000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (367097568487/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (89043/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89043/125000)⟩, ⟨345, true, (8273/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 37, 40, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 71, 74, 75, 77, 78, 79, 81, 82, 83, 86, 87, 91, 93, 96, 97, 98, 100, 101] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [7], ⟨123, true, (11187/31250)⟩⟩, ⟨.polynomial 40, [23], ⟨13, true, (32481/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [41, 19, 65, 12, 24, 55, 51], ⟨157, true, (6107/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [41, 22, 18, 13, 12, 57, 50], ⟨478, true, (130933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [16, 55, 24, 69, 13, 58, 0], ⟨468, true, (33413/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [16, 48, 25, 20, 72, 61, 30], ⟨347, true, (112803/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [17, 49, 26, 21, 15, 53, 1], ⟨478, true, (33531/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 32, 66, 33, 75, 5, 30], ⟨16, true, (54077/500000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (54077/500000)⟩, ⟨478, true, (33531/250000)⟩, ⟨347, true, (112803/500000)⟩, ⟨468, true, (33413/250000)⟩, ⟨478, true, (130933/1000000)⟩, ⟨157, true, (6107/31250)⟩, ⟨13, true, (32481/250000)⟩, ⟨123, true, (11187/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [41, 24, 13, 2, 77, 21, 76], ⟨27, true, (179289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,4, false⟩, [42, 25, 14, 3, 48, 32], ⟨47, false, (30779/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [43, 26, 15, 4, 43], ⟨147, false, (30183/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 13, 63, 35, 77, 9], ⟨36, true, (20011/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [44, 9, 17, 31, 50, 34], ⟨57, false, (345083/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [45, 10, 18, 32, 45], ⟨357, false, (164953/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [45, 32, 65, 66, 53, 37, 4], ⟨46, false, (20797/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [46, 33, 66, 67, 53, 37, 2], ⟨56, false, (113777/200000)⟩⟩]
def state6 : List Endpoint := [⟨56, false, (113777/200000)⟩, ⟨46, false, (20797/40000)⟩, ⟨357, false, (164953/500000)⟩, ⟨57, false, (345083/1000000)⟩, ⟨36, true, (20011/200000)⟩, ⟨147, false, (30183/100000)⟩, ⟨47, false, (30779/125000)⟩, ⟨27, true, (179289/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [47, 34, 67, 68, 15, 22], ⟨236, true, (31447/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [48, 35, 68, 69, 72, 11], ⟨346, true, (11521/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [49, 36, 69, 70, 71, 37], ⟨356, true, (21351/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [50, 37, 70, 71, 52, 8], ⟨146, false, (587197/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [51, 38, 71, 72, 74, 23, 13], ⟨468, true, (71889/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [52, 39, 72, 73, 53, 22], ⟨156, false, (598737/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [53, 40, 73, 74, 49, 67, 22], ⟨568, true, (16407/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 41, 37, 39, 69, 67, 65], ⟨579, true, (65391/500000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (65391/500000)⟩, ⟨568, true, (16407/100000)⟩, ⟨156, false, (598737/1000000)⟩, ⟨468, true, (71889/500000)⟩, ⟨146, false, (587197/1000000)⟩, ⟨356, true, (21351/125000)⟩, ⟨346, true, (11521/62500)⟩, ⟨236, true, (31447/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 42, 67, 21, 80, 79, 6], ⟨347, true, (47883/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [3, 43, 68, 22, 52, 29, 75], ⟨378, true, (133627/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 44, 69, 23, 73, 29, 5], ⟨478, true, (71659/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [5, 45, 70, 24, 72, 4], ⟨578, true, (110571/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [57, 69, 0, 25, 36, 20, 89], ⟨67, true, (24907/200000)⟩⟩, ⟨.polynomial 0, [20, 92, 87], ⟨24, true, (365289/1000000)⟩⟩, ⟨.polynomial 41, [69, 93, 5], ⟨37, false, (247993/500000)⟩⟩, ⟨.polynomial 42, [19, 2, 82], ⟨37, true, (31759/100000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (31759/100000)⟩, ⟨37, false, (247993/500000)⟩, ⟨24, true, (365289/1000000)⟩, ⟨67, true, (24907/200000)⟩, ⟨578, true, (110571/1000000)⟩, ⟨478, true, (71659/500000)⟩, ⟨378, true, (133627/1000000)⟩, ⟨347, true, (47883/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (31759/100000)⟩, ⟨37, false, (247993/500000)⟩, ⟨24, true, (365289/1000000)⟩, ⟨478, true, (71659/500000)⟩, ⟨378, true, (133627/1000000)⟩, ⟨347, true, (47883/200000)⟩, ⟨579, true, (65391/500000)⟩, ⟨356, true, (21351/125000)⟩, ⟨236, true, (31447/250000)⟩, ⟨56, false, (113777/200000)⟩, ⟨46, false, (20797/40000)⟩, ⟨357, false, (164953/500000)⟩, ⟨157, true, (6107/31250)⟩, ⟨13, true, (32481/250000)⟩, ⟨123, true, (11187/31250)⟩, ⟨138, true, (301533/1000000)⟩, ⟨137, true, (171151/500000)⟩, ⟨467, true, (114163/1000000)⟩, ⟨147, true, (119279/1000000)⟩, ⟨167, true, (78151/500000)⟩, ⟨149, true, (12249/125000)⟩, ⟨14, true, (31807/200000)⟩, ⟨167, false, (35901/125000)⟩, ⟨158, false, (47569143587/62500000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨137, false, (59150997771/125000000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨124, false, (174809017237/200000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (89043/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89043/125000)⟩, ⟨345, true, (8273/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 5, 6, 7, 8, 13, 15, 16, 17, 18, 29, 30, 31, 36, 37, 46, 48, 50, 53, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [8, 49, 43], ⟨237, true, (77947/250000)⟩⟩, ⟨.polynomial 44, [28, 6, 17], ⟨147, false, (288021/1000000)⟩⟩, ⟨.polynomial 45, [20, 5, 37], ⟨148, true, (355597/1000000)⟩⟩, ⟨.polynomial 46, [15, 39, 22], ⟨156, true, (222363/500000)⟩⟩, ⟨.polynomial 47, [40, 10, 38], ⟨569, true, (158391/500000)⟩⟩, ⟨.polynomial 4, [62, 60, 5, 61, 38], ⟨57, true, (72879/500000)⟩⟩, ⟨.polynomial 48, [63, 50, 19, 13, 32], ⟨36, true, (25483/250000)⟩⟩, ⟨.polynomial 6, [21, 50, 6, 51, 32], ⟨236, true, (13163/100000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (13163/100000)⟩, ⟨36, true, (25483/250000)⟩, ⟨57, true, (72879/500000)⟩, ⟨569, true, (158391/500000)⟩, ⟨156, true, (222363/500000)⟩, ⟨148, true, (355597/1000000)⟩, ⟨147, false, (288021/1000000)⟩, ⟨237, true, (77947/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [55, 51, 13, 52, 33], ⟨346, true, (3741/20000)⟩⟩, ⟨.polynomial 49, [42, 7, 64, 56, 14], ⟨14, false, (5759/8000)⟩⟩, ⟨.polynomial 50, [69, 57, 31, 24, 40], ⟨13, true, (14093/100000)⟩⟩, ⟨.polynomial 9, [70, 31, 65, 63, 39], ⟨14, true, (8001/50000)⟩⟩, ⟨.polynomial 9, [71, 32, 66, 64, 2], ⟨129, true, (52343/500000)⟩⟩, ⟨.polynomial 10, [2, 50, 67, 58, 37], ⟨15, true, (134393/1000000)⟩⟩, ⟨.polynomial 11, [66, 51, 1, 55, 43], ⟨149, true, (49227/500000)⟩⟩, ⟨.polynomial 51, [59, 51, 58, 11, 37], ⟨356, true, (174119/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (174119/1000000)⟩, ⟨149, true, (49227/500000)⟩, ⟨15, true, (134393/1000000)⟩, ⟨129, true, (52343/500000)⟩, ⟨14, true, (8001/50000)⟩, ⟨13, true, (14093/100000)⟩, ⟨14, false, (5759/8000)⟩, ⟨346, true, (3741/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [17, 14, 71, 32, 21], ⟨17, false, (92743/200000)⟩⟩, ⟨.polynomial 12, [17, 53, 11, 60, 28], ⟨67, true, (130617/1000000)⟩⟩, ⟨.polynomial 15, [2, 73, 54, 76, 61, 74, 28], ⟨357, true, (23247/125000)⟩⟩, ⟨.polynomial 16, [63, 69, 62, 71, 35, 70, 50], ⟨167, true, (82713/500000)⟩⟩, ⟨.polynomial 21, [22, 36, 70, 9, 75, 34, 47], ⟨27, true, (98557/500000)⟩⟩, ⟨.polynomial 22, [77, 37, 61, 10, 76, 66, 48], ⟨57, true, (6351/40000)⟩⟩, ⟨.polynomial 53, [73, 38, 39, 36, 72, 66, 49], ⟨267, true, (18707/200000)⟩⟩, ⟨.polynomial 54, [68, 78, 9, 28, 12, 63, 55], ⟨147, true, (25709/200000)⟩⟩]
def state11 : List Endpoint := [⟨147, true, (25709/200000)⟩, ⟨267, true, (18707/200000)⟩, ⟨57, true, (6351/40000)⟩, ⟨27, true, (98557/500000)⟩, ⟨167, true, (82713/500000)⟩, ⟨357, true, (23247/125000)⟩, ⟨67, true, (130617/1000000)⟩, ⟨17, false, (92743/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 55, [21, 5, 39, 64, 70, 36, 51], ⟨578, true, (16147/125000)⟩⟩, ⟨.polynomial 24, [73, 5, 66, 68, 72, 61, 51], ⟨467, true, (23111/200000)⟩⟩, ⟨.polynomial 56, [84, 61, 14, 30, 15, 29, 53], ⟨78, true, (3813/31250)⟩⟩, ⟨.polynomial 25, [6, 82, 77], ⟨24, true, (191557/500000)⟩⟩, ⟨.polynomial 28, [21, 10, 71], ⟨37, true, (325549/1000000)⟩⟩, ⟨.polynomial 57, [22, 82, 71], ⟨38, true, (71983/250000)⟩⟩, ⟨.polynomial 58, [85, 13, 28], ⟨14, false, (41171/62500)⟩⟩, ⟨.polynomial 29, [86, 4, 34], ⟨48, true, (179167/500000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (179167/500000)⟩, ⟨14, false, (41171/62500)⟩, ⟨38, true, (71983/250000)⟩, ⟨37, true, (325549/1000000)⟩, ⟨24, true, (191557/500000)⟩, ⟨78, true, (3813/31250)⟩, ⟨467, true, (23111/200000)⟩, ⟨578, true, (16147/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [10, 14, 68], ⟨56, true, (47799/125000)⟩⟩, ⟨.polynomial 31, [25, 84, 24], ⟨234, true, (2573/6250)⟩⟩, ⟨.polynomial 32, [26, 11, 77], ⟨237, true, (63633/200000)⟩⟩, ⟨.polynomial 59, [16, 51, 47], ⟨135, true, (361851/500000)⟩⟩, ⟨.polynomial 34, [80, 79, 16], ⟨137, true, (175713/500000)⟩⟩, ⟨.polynomial 36, [13, 40, 72], ⟨148, true, (364863/1000000)⟩⟩, ⟨.polynomial 37, [50, 74, 18], ⟨156, true, (9077/20000)⟩⟩, ⟨.polynomial 60, [34, 48], ⟨59, true, (140621/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (140621/1000000)⟩, ⟨156, true, (9077/20000)⟩, ⟨148, true, (364863/1000000)⟩, ⟨137, true, (175713/500000)⟩, ⟨135, true, (361851/500000)⟩, ⟨237, true, (63633/200000)⟩, ⟨234, true, (2573/6250)⟩, ⟨56, true, (47799/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (140621/1000000)⟩, ⟨156, true, (9077/20000)⟩, ⟨148, true, (364863/1000000)⟩, ⟨137, true, (175713/500000)⟩, ⟨135, true, (361851/500000)⟩, ⟨237, true, (63633/200000)⟩, ⟨234, true, (2573/6250)⟩, ⟨56, true, (47799/125000)⟩, ⟨48, true, (179167/500000)⟩, ⟨14, false, (41171/62500)⟩, ⟨38, true, (71983/250000)⟩, ⟨37, true, (325549/1000000)⟩, ⟨24, true, (191557/500000)⟩, ⟨467, true, (23111/200000)⟩, ⟨578, true, (16147/125000)⟩, ⟨147, true, (25709/200000)⟩, ⟨267, true, (18707/200000)⟩, ⟨57, true, (6351/40000)⟩, ⟨167, true, (82713/500000)⟩, ⟨357, true, (23247/125000)⟩, ⟨67, true, (130617/1000000)⟩, ⟨356, true, (174119/1000000)⟩, ⟨149, true, (49227/500000)⟩, ⟨15, true, (134393/1000000)⟩, ⟨14, true, (8001/50000)⟩, ⟨13, true, (14093/100000)⟩, ⟨346, true, (3741/20000)⟩, ⟨236, true, (13163/100000)⟩, ⟨36, true, (25483/250000)⟩, ⟨569, true, (158391/500000)⟩, ⟨37, false, (247993/500000)⟩, ⟨347, true, (47883/200000)⟩, ⟨56, false, (113777/200000)⟩, ⟨46, false, (20797/40000)⟩, ⟨158, false, (47569143587/62500000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨137, false, (59150997771/125000000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (89043/125000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 31, 32, 33, 35, 41, 45, 49, 50, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 39, [6], ⟨123, true, (2573/6250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [44, 32, 64, 12, 24, 5, 52], ⟨157, true, (99039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [44, 21, 19, 13, 10, 57, 51], ⟨478, true, (74937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [33, 56, 23, 31, 11, 58, 0], ⟨468, true, (154439/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [37, 17, 24, 67, 14, 59, 56], ⟨378, true, (34081/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [38, 18, 25, 68, 5, 53, 34], ⟨579, true, (35903/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [38, 52, 26, 23, 72, 63, 32], ⟨347, true, (239443/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [39, 53, 27, 24, 15, 56, 3], ⟨478, true, (153523/1000000)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (153523/1000000)⟩, ⟨347, true, (239443/1000000)⟩, ⟨579, true, (35903/250000)⟩, ⟨378, true, (34081/250000)⟩, ⟨468, true, (154439/1000000)⟩, ⟨478, true, (74937/500000)⟩, ⟨157, true, (99039/500000)⟩, ⟨123, true, (2573/6250)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [49, 34, 67, 35, 75, 33, 32], ⟨16, true, (56791/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [47, 24, 12, 2, 77, 21, 76], ⟨27, true, (210223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [47, 11, 64, 31, 75, 35], ⟨36, true, (104637/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [48, 9, 14, 30, 54, 75, 35], ⟨47, false, (211493/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [49, 10, 15, 31, 54, 35], ⟨57, false, (18839/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [50, 11, 16, 32, 50], ⟨357, false, (19883/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [51, 12, 17, 33, 51], ⟨157, false, (33023/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [51, 33, 68, 69, 58, 39, 3], ⟨46, false, (64113/125000)⟩⟩]
def state15 : List Endpoint := [⟨46, false, (64113/125000)⟩, ⟨157, false, (33023/100000)⟩, ⟨357, false, (19883/62500)⟩, ⟨57, false, (18839/62500)⟩, ⟨47, false, (211493/1000000)⟩, ⟨36, true, (104637/1000000)⟩, ⟨27, true, (210223/1000000)⟩, ⟨16, true, (56791/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [52, 34, 69, 70, 58, 39, 3], ⟨56, false, (279713/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [53, 35, 70, 71, 16, 22], ⟨236, true, (143437/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [54, 36, 71, 72, 74, 11], ⟨346, true, (37411/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [55, 37, 72, 73, 23, 38], ⟨356, true, (178779/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [56, 38, 73, 74, 75, 22, 12], ⟨468, true, (39581/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [57, 39, 74, 75, 58, 6], ⟨156, false, (1183/2000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 40, 68, 20, 45, 5], ⟨57, false, (293883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 41, 69, 21, 80, 79, 4], ⟨347, true, (241869/1000000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (241869/1000000)⟩, ⟨57, false, (293883/1000000)⟩, ⟨156, false, (1183/2000)⟩, ⟨468, true, (39581/250000)⟩, ⟨356, true, (178779/1000000)⟩, ⟨346, true, (37411/200000)⟩, ⟨236, true, (143437/1000000)⟩, ⟨56, false, (279713/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 42, 70, 22, 73, 26, 3], ⟨478, true, (157619/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 70, 39, 23, 32, 16, 86], ⟨67, true, (65927/500000)⟩⟩, ⟨.polynomial 0, [16, 89, 84], ⟨24, true, (396223/1000000)⟩⟩, ⟨.polynomial 41, [70, 90, 3], ⟨37, false, (123383/250000)⟩⟩, ⟨.polynomial 42, [17, 2, 81], ⟨37, true, (329491/1000000)⟩⟩, ⟨.polynomial 43, [11, 45, 82], ⟨237, true, (82493/250000)⟩⟩, ⟨.polynomial 44, [6, 33, 45], ⟨134, true, (9023/12500)⟩⟩, ⟨.polynomial 44, [69, 7, 34], ⟨147, false, (276443/1000000)⟩⟩]
def state17 : List Endpoint := [⟨147, false, (276443/1000000)⟩, ⟨134, true, (9023/12500)⟩, ⟨237, true, (82493/250000)⟩, ⟨37, true, (329491/1000000)⟩, ⟨37, false, (123383/250000)⟩, ⟨24, true, (396223/1000000)⟩, ⟨67, true, (65927/500000)⟩, ⟨478, true, (157619/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨147, false, (276443/1000000)⟩, ⟨134, true, (9023/12500)⟩, ⟨237, true, (82493/250000)⟩, ⟨37, true, (329491/1000000)⟩, ⟨37, false, (123383/250000)⟩, ⟨24, true, (396223/1000000)⟩, ⟨478, true, (157619/1000000)⟩, ⟨347, true, (241869/1000000)⟩, ⟨57, false, (293883/1000000)⟩, ⟨356, true, (178779/1000000)⟩, ⟨56, false, (279713/500000)⟩, ⟨46, false, (64113/125000)⟩, ⟨357, false, (19883/62500)⟩, ⟨579, true, (35903/250000)⟩, ⟨378, true, (34081/250000)⟩, ⟨157, true, (99039/500000)⟩, ⟨123, true, (2573/6250)⟩, ⟨137, true, (175713/500000)⟩, ⟨14, false, (41171/62500)⟩, ⟨467, true, (23111/200000)⟩, ⟨57, true, (6351/40000)⟩, ⟨357, true, (23247/125000)⟩, ⟨149, true, (49227/500000)⟩, ⟨15, true, (134393/1000000)⟩, ⟨13, true, (14093/100000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨137, false, (59150997771/125000000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 18, 26, 27, 30, 31, 35, 41, 45, 49, 51, 54, 55, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 61, [21, 17, 15], ⟨135, true, (18387/25000)⟩⟩, ⟨.polynomial 47, [37, 14, 35], ⟨569, true, (82403/250000)⟩⟩, ⟨.polynomial 48, [56, 46, 26, 11, 29], ⟨36, true, (52697/500000)⟩⟩, ⟨.polynomial 6, [19, 46, 5, 47, 29], ⟨236, true, (145757/1000000)⟩⟩, ⟨.polynomial 7, [5, 47, 11, 48, 30], ⟨346, true, (94699/500000)⟩⟩, ⟨.polynomial 8, [4, 48, 26, 49, 31], ⟨356, true, (90547/500000)⟩⟩, ⟨.polynomial 62, [62, 5, 29, 22, 36], ⟨13, true, (152487/1000000)⟩⟩, ⟨.polynomial 9, [63, 29, 58, 56, 36], ⟨14, true, (10007/62500)⟩⟩]
def state18 : List Endpoint := [⟨14, true, (10007/62500)⟩, ⟨13, true, (152487/1000000)⟩, ⟨356, true, (90547/500000)⟩, ⟨346, true, (94699/500000)⟩, ⟨236, true, (145757/1000000)⟩, ⟨36, true, (52697/500000)⟩, ⟨569, true, (82403/250000)⟩, ⟨135, true, (18387/25000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [64, 30, 59, 57, 26], ⟨129, true, (28617/250000)⟩⟩, ⟨.polynomial 10, [2, 46, 60, 8, 34], ⟨15, true, (69929/500000)⟩⟩, ⟨.polynomial 63, [26, 47, 1, 9, 40], ⟨139, true, (30189/200000)⟩⟩, ⟨.polynomial 64, [12, 48, 0, 52, 38], ⟨149, true, (50017/500000)⟩⟩, ⟨.polynomial 52, [16, 12, 64, 29, 19], ⟨17, false, (85791/200000)⟩⟩, ⟨.polynomial 12, [16, 49, 33, 56, 25], ⟨67, true, (142737/1000000)⟩⟩, ⟨.polynomial 15, [8, 66, 50, 69, 57, 67, 25], ⟨357, true, (189787/1000000)⟩⟩, ⟨.polynomial 16, [59, 62, 58, 64, 32, 63, 46], ⟨167, true, (83371/500000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (83371/500000)⟩, ⟨357, true, (189787/1000000)⟩, ⟨67, true, (142737/1000000)⟩, ⟨17, false, (85791/200000)⟩, ⟨149, true, (50017/500000)⟩, ⟨139, true, (30189/200000)⟩, ⟨15, true, (69929/500000)⟩, ⟨129, true, (28617/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 21, [21, 33, 63, 9, 68, 32, 44], ⟨27, true, (220423/1000000)⟩⟩, ⟨.polynomial 22, [70, 34, 57, 10, 69, 16, 45], ⟨57, true, (32857/200000)⟩⟩, ⟨.polynomial 53, [66, 35, 37, 34, 65, 62, 46], ⟨267, true, (51109/500000)⟩⟩, ⟨.polynomial 54, [18, 71, 9, 26, 12, 59, 51], ⟨147, true, (134167/1000000)⟩⟩, ⟨.polynomial 24, [66, 4, 61, 63, 21, 56, 47], ⟨467, true, (116773/1000000)⟩⟩, ⟨.polynomial 56, [76, 56, 13, 35, 14, 27, 49], ⟨78, true, (126939/1000000)⟩⟩, ⟨.polynomial 25, [5, 74, 69], ⟨24, true, (406423/1000000)⟩⟩, ⟨.polynomial 28, [20, 9, 66], ⟨37, true, (341131/1000000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (341131/1000000)⟩, ⟨24, true, (406423/1000000)⟩, ⟨78, true, (126939/1000000)⟩, ⟨467, true, (116773/1000000)⟩, ⟨147, true, (134167/1000000)⟩, ⟨267, true, (51109/500000)⟩, ⟨57, true, (32857/200000)⟩, ⟨27, true, (220423/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [21, 74, 66], ⟨38, true, (145697/500000)⟩⟩, ⟨.polynomial 58, [77, 12, 25], ⟨14, false, (306199/500000)⟩⟩, ⟨.polynomial 29, [78, 4, 32], ⟨48, true, (188779/500000)⟩⟩, ⟨.polynomial 31, [23, 75, 22], ⟨234, true, (85631/200000)⟩⟩, ⟨.polynomial 32, [24, 9, 71], ⟨237, true, (13639/40000)⟩⟩, ⟨.polynomial 65, [36, 46, 9], ⟨134, true, (363731/500000)⟩⟩, ⟨.polynomial 59, [15, 47, 45], ⟨135, true, (739291/1000000)⟩⟩, ⟨.polynomial 34, [75, 74, 15], ⟨137, true, (176371/500000)⟩⟩]
def state21 : List Endpoint := [⟨137, true, (176371/500000)⟩, ⟨135, true, (739291/1000000)⟩, ⟨134, true, (363731/500000)⟩, ⟨237, true, (13639/40000)⟩, ⟨234, true, (85631/200000)⟩, ⟨48, true, (188779/500000)⟩, ⟨14, false, (306199/500000)⟩, ⟨38, true, (145697/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [12, 38, 67], ⟨148, true, (192393/500000)⟩⟩, ⟨.polynomial 37, [48, 69, 17], ⟨156, true, (22891/50000)⟩⟩, ⟨.polynomial 60, [32, 44], ⟨59, true, (37341/250000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (85631/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [69, 43, 88, 12, 26, 5, 77], ⟨157, true, (50359/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [41, 80, 23, 34, 10, 82, 43], ⟨468, true, (8021/50000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [49, 17, 24, 90, 13, 83, 80], ⟨378, true, (17271/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [50, 18, 25, 91, 4, 77, 37], ⟨579, true, (29747/200000)⟩⟩]
def state22 : List Endpoint := [⟨579, true, (29747/200000)⟩, ⟨378, true, (17271/125000)⟩, ⟨468, true, (8021/50000)⟩, ⟨157, true, (50359/250000)⟩, ⟨123, true, (85631/200000)⟩, ⟨59, true, (37341/250000)⟩, ⟨156, true, (22891/50000)⟩, ⟨148, true, (192393/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨579, true, (29747/200000)⟩, ⟨378, true, (17271/125000)⟩, ⟨468, true, (8021/50000)⟩, ⟨157, true, (50359/250000)⟩, ⟨123, true, (85631/200000)⟩, ⟨156, true, (22891/50000)⟩, ⟨148, true, (192393/500000)⟩, ⟨137, true, (176371/500000)⟩, ⟨135, true, (739291/1000000)⟩, ⟨134, true, (363731/500000)⟩, ⟨237, true, (13639/40000)⟩, ⟨48, true, (188779/500000)⟩, ⟨14, false, (306199/500000)⟩, ⟨24, true, (406423/1000000)⟩, ⟨467, true, (116773/1000000)⟩, ⟨147, true, (134167/1000000)⟩, ⟨267, true, (51109/500000)⟩, ⟨57, true, (32857/200000)⟩, ⟨167, true, (83371/500000)⟩, ⟨357, true, (189787/1000000)⟩, ⟨67, true, (142737/1000000)⟩, ⟨149, true, (50017/500000)⟩, ⟨15, true, (69929/500000)⟩, ⟨14, true, (10007/62500)⟩, ⟨13, true, (152487/1000000)⟩, ⟨356, true, (90547/500000)⟩, ⟨346, true, (94699/500000)⟩, ⟨57, false, (293883/1000000)⟩, ⟨56, false, (279713/500000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨137, false, (59150997771/125000000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 17, 19, 20, 21, 22, 24, 25, 26, 28, 30, 32, 33, 34, 35, 48, 50, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [28, 40, 20, 17, 59, 50, 26], ⟨347, true, (121241/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [29, 41, 21, 18, 12, 44, 3], ⟨478, true, (20013/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [33, 7, 50, 27, 60, 26], ⟨36, true, (54091/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [34, 6, 10, 22, 40, 60, 26], ⟨47, false, (41123/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [35, 7, 11, 23, 35], ⟨357, false, (156727/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [36, 8, 12, 24, 36], ⟨157, false, (325103/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [36, 24, 53, 54, 43, 29, 2], ⟨46, false, (511731/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [37, 25, 54, 55, 43, 29, 34], ⟨56, false, (55687/100000)⟩⟩]
def state23 : List Endpoint := [⟨56, false, (55687/100000)⟩, ⟨46, false, (511731/1000000)⟩, ⟨157, false, (325103/1000000)⟩, ⟨357, false, (156727/500000)⟩, ⟨47, false, (41123/200000)⟩, ⟨36, true, (54091/500000)⟩, ⟨478, true, (20013/125000)⟩, ⟨347, true, (121241/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [38, 26, 55, 56, 12, 18], ⟨236, true, (151157/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [39, 27, 56, 57, 18, 8], ⟨346, true, (190623/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [40, 28, 57, 58, 18, 29], ⟨356, true, (2853/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [41, 29, 58, 59, 60, 17, 9], ⟨468, true, (40883/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [42, 30, 59, 60, 43, 6], ⟨156, false, (147623/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 31, 53, 16, 35, 5], ⟨57, false, (289891/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 32, 54, 17, 64, 23, 4], ⟨347, true, (49193/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 33, 55, 18, 58, 21, 3], ⟨478, true, (32603/200000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (32603/200000)⟩, ⟨347, true, (49193/200000)⟩, ⟨57, false, (289891/1000000)⟩, ⟨156, false, (147623/250000)⟩, ⟨468, true, (40883/250000)⟩, ⟨356, true, (2853/15625)⟩, ⟨346, true, (190623/1000000)⟩, ⟨236, true, (151157/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 41, [53, 72, 1], ⟨37, false, (122359/250000)⟩⟩, ⟨.polynomial 42, [14, 37, 64], ⟨37, true, (343919/1000000)⟩⟩, ⟨.polynomial 43, [9, 34, 65], ⟨237, true, (2771/8000)⟩⟩, ⟨.polynomial 44, [4, 26, 34], ⟨134, true, (366437/500000)⟩⟩, ⟨.polynomial 44, [52, 5, 27], ⟨147, false, (271031/1000000)⟩⟩, ⟨.polynomial 61, [40, 28, 24], ⟨135, true, (148793/200000)⟩⟩, ⟨.polynomial 47, [62, 22, 60], ⟨569, true, (66947/200000)⟩⟩, ⟨.polynomial 48, [81, 71, 47, 12, 54], ⟨36, true, (21689/200000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (21689/200000)⟩, ⟨569, true, (66947/200000)⟩, ⟨135, true, (148793/200000)⟩, ⟨147, false, (271031/1000000)⟩, ⟨134, true, (366437/500000)⟩, ⟨237, true, (2771/8000)⟩, ⟨37, true, (343919/1000000)⟩, ⟨37, false, (122359/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [28, 71, 5, 72, 54], ⟨236, true, (152219/1000000)⟩⟩, ⟨.polynomial 7, [5, 72, 10, 73, 55], ⟨346, true, (48093/250000)⟩⟩, ⟨.polynomial 8, [4, 73, 45, 74, 56], ⟨356, true, (183511/1000000)⟩⟩, ⟨.polynomial 62, [87, 5, 49, 31, 61], ⟨13, true, (4971/31250)⟩⟩, ⟨.polynomial 9, [88, 49, 83, 81, 61], ⟨14, true, (20053/125000)⟩⟩, ⟨.polynomial 9, [89, 50, 84, 82, 41], ⟨129, true, (123369/1000000)⟩⟩, ⟨.polynomial 10, [2, 71, 85, 8, 59], ⟨15, true, (142231/1000000)⟩⟩, ⟨.polynomial 63, [35, 72, 1, 9, 65], ⟨139, true, (10137/62500)⟩⟩]
def state26 : List Endpoint := [⟨139, true, (10137/62500)⟩, ⟨15, true, (142231/1000000)⟩, ⟨129, true, (123369/1000000)⟩, ⟨14, true, (20053/125000)⟩, ⟨13, true, (4971/31250)⟩, ⟨356, true, (183511/1000000)⟩, ⟨346, true, (48093/250000)⟩, ⟨236, true, (152219/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨139, true, (10137/62500)⟩, ⟨15, true, (142231/1000000)⟩, ⟨14, true, (20053/125000)⟩, ⟨13, true, (4971/31250)⟩, ⟨356, true, (183511/1000000)⟩, ⟨346, true, (48093/250000)⟩, ⟨236, true, (152219/1000000)⟩, ⟨36, true, (21689/200000)⟩, ⟨569, true, (66947/200000)⟩, ⟨135, true, (148793/200000)⟩, ⟨147, false, (271031/1000000)⟩, ⟨134, true, (366437/500000)⟩, ⟨37, true, (343919/1000000)⟩, ⟨37, false, (122359/250000)⟩, ⟨478, true, (32603/200000)⟩, ⟨347, true, (49193/200000)⟩, ⟨57, false, (289891/1000000)⟩, ⟨56, false, (55687/100000)⟩, ⟨46, false, (511731/1000000)⟩, ⟨357, false, (156727/500000)⟩, ⟨378, true, (17271/125000)⟩, ⟨157, true, (50359/250000)⟩, ⟨123, true, (85631/200000)⟩, ⟨137, true, (176371/500000)⟩, ⟨24, true, (406423/1000000)⟩, ⟨467, true, (116773/1000000)⟩, ⟨57, true, (32857/200000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨35, true, (89043/125000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 24, 25, 27, 33, 35, 36, 39, 45, 46, 49, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 64, [11, 38, 0, 42, 28], ⟨149, true, (51453/500000)⟩⟩, ⟨.polynomial 52, [14, 11, 54, 24, 16], ⟨17, false, (202971/500000)⟩⟩, ⟨.polynomial 12, [14, 39, 28, 46, 21], ⟨67, true, (150781/1000000)⟩⟩, ⟨.polynomial 15, [7, 56, 40, 59, 47, 57, 21], ⟨357, true, (190661/1000000)⟩⟩, ⟨.polynomial 16, [49, 52, 48, 54, 27, 53, 36], ⟨167, true, (166931/1000000)⟩⟩, ⟨.polynomial 21, [29, 28, 53, 8, 58, 27, 34], ⟨27, true, (1821/8000)⟩⟩, ⟨.polynomial 22, [60, 29, 47, 9, 59, 15, 35], ⟨57, true, (41539/250000)⟩⟩, ⟨.polynomial 53, [56, 30, 32, 29, 55, 52, 36], ⟨267, true, (105147/1000000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (105147/1000000)⟩, ⟨57, true, (41539/250000)⟩, ⟨27, true, (1821/8000)⟩, ⟨167, true, (166931/1000000)⟩, ⟨357, true, (190661/1000000)⟩, ⟨67, true, (150781/1000000)⟩, ⟨17, false, (202971/500000)⟩, ⟨149, true, (51453/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [17, 61, 9, 23, 11, 49, 41], ⟨147, true, (34279/250000)⟩⟩, ⟨.polynomial 24, [56, 4, 51, 53, 20, 46, 37], ⟨467, true, (23597/200000)⟩⟩, ⟨.polynomial 56, [66, 46, 12, 30, 13, 24, 39], ⟨78, true, (32377/250000)⟩⟩, ⟨.polynomial 25, [5, 64, 59], ⟨24, true, (3309/8000)⟩⟩, ⟨.polynomial 28, [19, 9, 56], ⟨37, true, (176113/500000)⟩⟩, ⟨.polynomial 58, [66, 11, 23], ⟨14, false, (583973/1000000)⟩⟩, ⟨.polynomial 29, [67, 3, 28], ⟨48, true, (385523/1000000)⟩⟩, ⟨.polynomial 31, [21, 64, 20], ⟨234, true, (437591/1000000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (437591/1000000)⟩, ⟨48, true, (385523/1000000)⟩, ⟨14, false, (583973/1000000)⟩, ⟨37, true, (176113/500000)⟩, ⟨24, true, (3309/8000)⟩, ⟨78, true, (32377/250000)⟩, ⟨467, true, (23597/200000)⟩, ⟨147, true, (34279/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [22, 8, 60], ⟨237, true, (175183/500000)⟩⟩, ⟨.polynomial 65, [32, 40, 8], ⟨134, true, (735823/1000000)⟩⟩, ⟨.polynomial 59, [14, 41, 39], ⟨135, true, (744839/1000000)⟩⟩, ⟨.polynomial 34, [64, 63, 14], ⟨137, true, (352931/1000000)⟩⟩, ⟨.polynomial 36, [11, 34, 56], ⟨148, true, (393131/1000000)⟩⟩, ⟨.polynomial 37, [42, 58, 16], ⟨156, true, (461367/1000000)⟩⟩, ⟨.polynomial 60, [30, 39], ⟨59, true, (76261/500000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (437591/1000000)⟩⟩]
def state29 : List Endpoint := [⟨123, true, (437591/1000000)⟩, ⟨59, true, (76261/500000)⟩, ⟨156, true, (461367/1000000)⟩, ⟨148, true, (393131/1000000)⟩, ⟨137, true, (352931/1000000)⟩, ⟨135, true, (744839/1000000)⟩, ⟨134, true, (735823/1000000)⟩, ⟨237, true, (175183/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [58, 39, 77, 11, 27, 53], ⟨137, false, (116657/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [59, 40, 78, 12, 26, 6, 67], ⟨157, true, (202811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [39, 70, 23, 33, 11, 72, 40], ⟨468, true, (2564/15625)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [45, 17, 24, 80, 4, 66, 35], ⟨579, true, (30131/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [45, 65, 25, 21, 13, 68, 1], ⟨478, true, (81533/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [57, 7, 74, 33, 84, 32], ⟨36, true, (109999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [58, 4, 10, 26, 64, 84, 32], ⟨47, false, (204333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [59, 5, 11, 27, 59], ⟨357, false, (31189/100000)⟩⟩]
def state30 : List Endpoint := [⟨357, false, (31189/100000)⟩, ⟨47, false, (204333/1000000)⟩, ⟨36, true, (109999/1000000)⟩, ⟨478, true, (81533/500000)⟩, ⟨579, true, (30131/200000)⟩, ⟨468, true, (2564/15625)⟩, ⟨157, true, (202811/1000000)⟩, ⟨137, false, (116657/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [60, 6, 12, 28, 60], ⟨157, false, (8101/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [8, 28, 77, 78, 67, 35, 2], ⟨46, false, (126737/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [9, 29, 78, 79, 67, 35, 50], ⟨56, false, (551219/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [10, 30, 79, 80, 11, 18], ⟨236, true, (157041/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 31, 80, 81, 18, 51], ⟨346, true, (24459/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [12, 32, 81, 82, 18, 33], ⟨356, true, (186447/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 33, 82, 83, 84, 17, 9], ⟨468, true, (166781/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [14, 34, 83, 84, 67, 6], ⟨156, false, (146593/250000)⟩⟩]
def state31 : List Endpoint := [⟨156, false, (146593/250000)⟩, ⟨468, true, (166781/1000000)⟩, ⟨356, true, (186447/1000000)⟩, ⟨346, true, (24459/125000)⟩, ⟨236, true, (157041/1000000)⟩, ⟨56, false, (551219/1000000)⟩, ⟨46, false, (126737/250000)⟩, ⟨157, false, (8101/25000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨156, false, (146593/250000)⟩, ⟨468, true, (166781/1000000)⟩, ⟨356, true, (186447/1000000)⟩, ⟨346, true, (24459/125000)⟩, ⟨236, true, (157041/1000000)⟩, ⟨56, false, (551219/1000000)⟩, ⟨46, false, (126737/250000)⟩, ⟨357, false, (31189/100000)⟩, ⟨36, true, (109999/1000000)⟩, ⟨579, true, (30131/200000)⟩, ⟨157, true, (202811/1000000)⟩, ⟨137, false, (116657/250000)⟩, ⟨123, true, (437591/1000000)⟩, ⟨148, true, (393131/1000000)⟩, ⟨137, true, (352931/1000000)⟩, ⟨134, true, (735823/1000000)⟩, ⟨14, false, (583973/1000000)⟩, ⟨37, true, (176113/500000)⟩, ⟨24, true, (3309/8000)⟩, ⟨467, true, (23597/200000)⟩, ⟨147, true, (34279/250000)⟩, ⟨267, true, (105147/1000000)⟩, ⟨57, true, (41539/250000)⟩, ⟨167, true, (166931/1000000)⟩, ⟨357, true, (190661/1000000)⟩, ⟨67, true, (150781/1000000)⟩, ⟨149, true, (51453/500000)⟩, ⟨15, true, (142231/1000000)⟩, ⟨13, true, (4971/31250)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨35, true, (89043/125000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 15, 16, 19, 20, 22, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 39, 41, 43, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 23, 39, 10, 27, 5], ⟨57, false, (284313/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 24, 40, 11, 50, 16, 4], ⟨347, true, (62493/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 25, 41, 12, 44, 15, 3], ⟨478, true, (4153/25000)⟩⟩, ⟨.polynomial 41, [20, 58, 1], ⟨34, true, (347599/500000)⟩⟩, ⟨.polynomial 41, [40, 59, 2], ⟨37, false, (485429/1000000)⟩⟩, ⟨.polynomial 42, [13, 30, 51], ⟨37, true, (17689/50000)⟩⟩, ⟨.polynomial 43, [10, 27, 52], ⟨237, true, (88797/250000)⟩⟩, ⟨.polynomial 44, [5, 21, 27], ⟨134, true, (740019/1000000)⟩⟩]
def state32 : List Endpoint := [⟨134, true, (740019/1000000)⟩, ⟨237, true, (88797/250000)⟩, ⟨37, true, (17689/50000)⟩, ⟨37, false, (485429/1000000)⟩, ⟨34, true, (347599/500000)⟩, ⟨478, true, (4153/25000)⟩, ⟨347, true, (62493/250000)⟩, ⟨57, false, (284313/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [39, 6, 22], ⟨147, false, (53367/200000)⟩⟩, ⟨.polynomial 61, [33, 23, 19], ⟨135, true, (746403/1000000)⟩⟩, ⟨.polynomial 47, [49, 19, 47], ⟨569, true, (67331/200000)⟩⟩, ⟨.polynomial 48, [68, 58, 39, 13, 41], ⟨36, true, (55269/500000)⟩⟩, ⟨.polynomial 6, [24, 58, 5, 59, 23], ⟨236, true, (79001/500000)⟩⟩, ⟨.polynomial 7, [5, 59, 11, 60, 24], ⟨346, true, (197307/1000000)⟩⟩, ⟨.polynomial 8, [4, 60, 38, 61, 25], ⟨356, true, (93379/500000)⟩⟩, ⟨.polynomial 62, [73, 5, 42, 27, 48], ⟨13, true, (81129/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (81129/500000)⟩, ⟨356, true, (93379/500000)⟩, ⟨346, true, (197307/1000000)⟩, ⟨236, true, (79001/500000)⟩, ⟨36, true, (55269/500000)⟩, ⟨569, true, (67331/200000)⟩, ⟨135, true, (746403/1000000)⟩, ⟨147, false, (53367/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 9, [74, 42, 70, 68, 48], ⟨14, true, (160991/1000000)⟩⟩, ⟨.polynomial 9, [75, 43, 71, 69, 33], ⟨129, true, (129831/1000000)⟩⟩, ⟨.polynomial 10, [2, 58, 72, 8, 47], ⟨15, true, (143117/1000000)⟩⟩, ⟨.polynomial 63, [31, 59, 1, 9, 52], ⟨139, true, (42397/250000)⟩⟩, ⟨.polynomial 64, [12, 60, 0, 64, 50], ⟨149, true, (52391/500000)⟩⟩, ⟨.polynomial 52, [16, 12, 76, 35, 19], ⟨17, false, (386871/1000000)⟩⟩, ⟨.polynomial 12, [16, 61, 44, 68, 29], ⟨67, true, (31007/200000)⟩⟩, ⟨.polynomial 15, [8, 78, 62, 19, 69, 79, 29], ⟨357, true, (7731/40000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (7731/40000)⟩, ⟨67, true, (31007/200000)⟩, ⟨17, false, (386871/1000000)⟩, ⟨149, true, (52391/500000)⟩, ⟨139, true, (42397/250000)⟩, ⟨15, true, (143117/1000000)⟩, ⟨129, true, (129831/1000000)⟩, ⟨14, true, (160991/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 16, [71, 74, 70, 76, 38, 75, 58], ⟨167, true, (83479/500000)⟩⟩, ⟨.polynomial 21, [43, 39, 75, 9, 80, 37, 56], ⟨27, true, (115993/500000)⟩⟩, ⟨.polynomial 22, [82, 40, 69, 10, 81, 16, 57], ⟨57, true, (33359/200000)⟩⟩, ⟨.polynomial 53, [78, 41, 46, 39, 77, 74, 58], ⟨267, true, (26761/250000)⟩⟩, ⟨.polynomial 54, [18, 83, 9, 26, 12, 71, 63], ⟨147, true, (138631/1000000)⟩⟩, ⟨.polynomial 24, [78, 4, 73, 75, 21, 68, 59], ⟨467, true, (23751/200000)⟩⟩, ⟨.polynomial 25, [4, 85, 80], ⟨24, true, (208993/500000)⟩⟩, ⟨.polynomial 66, [25, 4, 7], ⟨35, true, (14277/20000)⟩⟩]
def state35 : List Endpoint := [⟨35, true, (14277/20000)⟩, ⟨24, true, (208993/500000)⟩, ⟨467, true, (23751/200000)⟩, ⟨147, true, (138631/1000000)⟩, ⟨267, true, (26761/250000)⟩, ⟨57, true, (33359/200000)⟩, ⟨27, true, (115993/500000)⟩, ⟨167, true, (83479/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨35, true, (14277/20000)⟩, ⟨24, true, (208993/500000)⟩, ⟨467, true, (23751/200000)⟩, ⟨147, true, (138631/1000000)⟩, ⟨267, true, (26761/250000)⟩, ⟨57, true, (33359/200000)⟩, ⟨167, true, (83479/500000)⟩, ⟨357, true, (7731/40000)⟩, ⟨67, true, (31007/200000)⟩, ⟨17, false, (386871/1000000)⟩, ⟨149, true, (52391/500000)⟩, ⟨15, true, (143117/1000000)⟩, ⟨14, true, (160991/1000000)⟩, ⟨13, true, (81129/500000)⟩, ⟨356, true, (93379/500000)⟩, ⟨346, true, (197307/1000000)⟩, ⟨236, true, (79001/500000)⟩, ⟨36, true, (55269/500000)⟩, ⟨569, true, (67331/200000)⟩, ⟨147, false, (53367/200000)⟩, ⟨478, true, (4153/25000)⟩, ⟨347, true, (62493/250000)⟩, ⟨57, false, (284313/1000000)⟩, ⟨56, false, (551219/1000000)⟩, ⟨46, false, (126737/250000)⟩, ⟨157, true, (202811/1000000)⟩, ⟨137, true, (352931/1000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 29, 30, 31, 37, 38, 42, 46, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [17, 8, 44], ⟨37, true, (358573/1000000)⟩⟩, ⟨.polynomial 58, [54, 10, 20], ⟨14, false, (280353/500000)⟩⟩, ⟨.polynomial 31, [18, 51, 17], ⟨234, true, (448309/1000000)⟩⟩, ⟨.polynomial 32, [19, 7, 47], ⟨237, true, (179023/500000)⟩⟩, ⟨.polynomial 65, [25, 30, 7], ⟨134, true, (370767/500000)⟩⟩, ⟨.polynomial 59, [12, 31, 30], ⟨135, true, (749017/1000000)⟩⟩, ⟨.polynomial 34, [51, 50, 12], ⟨137, true, (176479/500000)⟩⟩, ⟨.polynomial 36, [10, 27, 43], ⟨148, true, (397751/1000000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (397751/1000000)⟩, ⟨137, true, (176479/500000)⟩, ⟨135, true, (749017/1000000)⟩, ⟨134, true, (370767/500000)⟩, ⟨237, true, (179023/500000)⟩, ⟨234, true, (448309/1000000)⟩, ⟨14, false, (280353/500000)⟩, ⟨37, true, (358573/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [33, 45, 14], ⟨156, true, (462769/1000000)⟩⟩, ⟨.polynomial 60, [27, 32], ⟨59, true, (19407/125000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (448309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [45, 32, 64, 10, 24, 40], ⟨137, false, (46069/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [46, 33, 65, 11, 23, 6, 54], ⟨157, true, (40721/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [37, 15, 21, 66, 3, 52, 31], ⟨579, true, (76141/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [42, 5, 59, 28, 14, 27], ⟨36, true, (55721/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [43, 2, 8, 22, 49, 69, 27], ⟨47, false, (50299/250000)⟩⟩]
def state37 : List Endpoint := [⟨47, false, (50299/250000)⟩, ⟨36, true, (55721/500000)⟩, ⟨579, true, (76141/500000)⟩, ⟨157, true, (40721/200000)⟩, ⟨137, false, (46069/100000)⟩, ⟨123, true, (448309/1000000)⟩, ⟨59, true, (19407/125000)⟩, ⟨156, true, (462769/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [44, 3, 9, 23, 44], ⟨357, false, (311069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [45, 4, 10, 24, 45], ⟨157, false, (321399/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [6, 24, 62, 63, 52, 30, 2], ⟨46, false, (502057/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 25, 63, 64, 52, 30, 41], ⟨56, false, (136459/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 26, 64, 65, 9, 16], ⟨236, true, (162779/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 27, 65, 66, 16, 42], ⟨346, true, (50039/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 28, 66, 67, 68, 14, 42], ⟨468, true, (169281/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [11, 29, 67, 68, 51, 5], ⟨156, false, (291107/500000)⟩⟩]
def state38 : List Endpoint := [⟨156, false, (291107/500000)⟩, ⟨468, true, (169281/1000000)⟩, ⟨346, true, (50039/250000)⟩, ⟨236, true, (162779/1000000)⟩, ⟨56, false, (136459/250000)⟩, ⟨46, false, (502057/1000000)⟩, ⟨157, false, (321399/1000000)⟩, ⟨357, false, (311069/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 30, 61, 11, 35, 4], ⟨57, false, (13963/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 31, 62, 12, 72, 20, 3], ⟨347, true, (253379/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 32, 63, 13, 66, 18, 3], ⟨478, true, (33671/200000)⟩⟩, ⟨.polynomial 41, [26, 80, 1], ⟨34, true, (88119/125000)⟩⟩, ⟨.polynomial 41, [62, 81, 2], ⟨37, false, (241011/500000)⟩⟩, ⟨.polynomial 42, [14, 37, 73], ⟨37, true, (359477/1000000)⟩⟩, ⟨.polynomial 43, [9, 34, 74], ⟨237, true, (362823/1000000)⟩⟩, ⟨.polynomial 44, [5, 24, 34], ⟨134, true, (93121/125000)⟩⟩]
def state39 : List Endpoint := [⟨134, true, (93121/125000)⟩, ⟨237, true, (362823/1000000)⟩, ⟨37, true, (359477/1000000)⟩, ⟨37, false, (241011/500000)⟩, ⟨34, true, (88119/125000)⟩, ⟨478, true, (33671/200000)⟩, ⟨347, true, (253379/1000000)⟩, ⟨57, false, (13963/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨134, true, (93121/125000)⟩, ⟨237, true, (362823/1000000)⟩, ⟨37, true, (359477/1000000)⟩, ⟨37, false, (241011/500000)⟩, ⟨34, true, (88119/125000)⟩, ⟨478, true, (33671/200000)⟩, ⟨347, true, (253379/1000000)⟩, ⟨57, false, (13963/50000)⟩, ⟨468, true, (169281/1000000)⟩, ⟨346, true, (50039/250000)⟩, ⟨56, false, (136459/250000)⟩, ⟨46, false, (502057/1000000)⟩, ⟨357, false, (311069/1000000)⟩, ⟨579, true, (76141/500000)⟩, ⟨157, true, (40721/200000)⟩, ⟨137, false, (46069/100000)⟩, ⟨123, true, (448309/1000000)⟩, ⟨137, true, (176479/500000)⟩, ⟨14, false, (280353/500000)⟩, ⟨24, true, (208993/500000)⟩, ⟨467, true, (23751/200000)⟩, ⟨57, true, (33359/200000)⟩, ⟨357, true, (7731/40000)⟩, ⟨149, true, (52391/500000)⟩, ⟨15, true, (143117/1000000)⟩, ⟨13, true, (81129/500000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨234, false, (40324119059/62500000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 18, 19, 20, 21, 25, 30, 33, 34, 37, 39, 42, 43, 45, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [28, 6, 17], ⟨147, false, (263401/1000000)⟩⟩, ⟨.polynomial 61, [23, 18, 15], ⟨135, true, (374919/500000)⟩⟩, ⟨.polynomial 47, [38, 15, 36], ⟨569, true, (169141/500000)⟩⟩, ⟨.polynomial 67, [7, 47, 28, 12, 31], ⟨36, true, (1409/12500)⟩⟩, ⟨.polynomial 6, [20, 47, 5, 48, 19], ⟨236, true, (5117/31250)⟩⟩, ⟨.polynomial 7, [5, 48, 11, 49, 20], ⟨346, true, (201537/1000000)⟩⟩, ⟨.polynomial 8, [4, 49, 28, 50, 21], ⟨356, true, (190387/1000000)⟩⟩, ⟨.polynomial 62, [61, 5, 31, 23, 37], ⟨13, true, (8251/50000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (8251/50000)⟩, ⟨356, true, (190387/1000000)⟩, ⟨346, true, (201537/1000000)⟩, ⟨236, true, (5117/31250)⟩, ⟨36, true, (1409/12500)⟩, ⟨569, true, (169141/500000)⟩, ⟨135, true, (374919/500000)⟩, ⟨147, false, (263401/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 9, [62, 31, 59, 57, 37], ⟨14, true, (161361/1000000)⟩⟩, ⟨.polynomial 9, [63, 32, 60, 58, 27], ⟨129, true, (13553/100000)⟩⟩, ⟨.polynomial 10, [2, 47, 61, 8, 36], ⟨15, true, (144093/1000000)⟩⟩, ⟨.polynomial 63, [27, 48, 1, 9, 41], ⟨139, true, (176633/1000000)⟩⟩, ⟨.polynomial 64, [12, 49, 0, 53, 39], ⟨149, true, (10637/100000)⟩⟩, ⟨.polynomial 52, [16, 12, 65, 30, 19], ⟨17, false, (371539/1000000)⟩⟩, ⟨.polynomial 12, [16, 50, 35, 57, 26], ⟨67, true, (157339/1000000)⟩⟩, ⟨.polynomial 15, [8, 67, 51, 19, 58, 68, 26], ⟨357, true, (197637/1000000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (197637/1000000)⟩, ⟨67, true, (157339/1000000)⟩, ⟨17, false, (371539/1000000)⟩, ⟨149, true, (10637/100000)⟩, ⟨139, true, (176633/1000000)⟩, ⟨15, true, (144093/1000000)⟩, ⟨129, true, (13553/100000)⟩, ⟨14, true, (161361/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 16, [60, 63, 59, 65, 33, 64, 47], ⟨167, true, (83481/500000)⟩⟩, ⟨.polynomial 21, [36, 34, 64, 9, 69, 33, 45], ⟨27, true, (23521/100000)⟩⟩, ⟨.polynomial 22, [71, 35, 58, 10, 70, 16, 46], ⟨57, true, (167463/1000000)⟩⟩, ⟨.polynomial 53, [67, 36, 39, 35, 66, 63, 47], ⟨267, true, (54449/500000)⟩⟩, ⟨.polynomial 54, [18, 72, 9, 26, 12, 60, 52], ⟨147, true, (70071/500000)⟩⟩, ⟨.polynomial 24, [67, 4, 62, 64, 21, 57, 48], ⟨467, true, (59643/500000)⟩⟩, ⟨.polynomial 68, [22, 72, 13, 64, 14, 30, 55], ⟨168, true, (135469/1000000)⟩⟩, ⟨.polynomial 25, [5, 75, 70], ⟨24, true, (42121/100000)⟩⟩]
def state42 : List Endpoint := [⟨24, true, (42121/100000)⟩, ⟨168, true, (135469/1000000)⟩, ⟨467, true, (59643/500000)⟩, ⟨147, true, (70071/500000)⟩, ⟨267, true, (54449/500000)⟩, ⟨57, true, (167463/1000000)⟩, ⟨27, true, (23521/100000)⟩, ⟨167, true, (83481/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 66, [26, 5, 8], ⟨35, true, (724577/1000000)⟩⟩, ⟨.polynomial 28, [21, 10, 68], ⟨37, true, (363059/1000000)⟩⟩, ⟨.polynomial 57, [22, 76, 68], ⟨38, true, (1867/6250)⟩⟩, ⟨.polynomial 58, [79, 13, 26], ⟨14, false, (27097/50000)⟩⟩, ⟨.polynomial 31, [23, 76, 22], ⟨234, true, (458281/1000000)⟩⟩, ⟨.polynomial 32, [24, 9, 72], ⟨237, true, (182821/500000)⟩⟩, ⟨.polynomial 65, [36, 47, 9], ⟨134, true, (746479/1000000)⟩⟩, ⟨.polynomial 59, [15, 48, 45], ⟨135, true, (3771/5000)⟩⟩]
def state43 : List Endpoint := [⟨135, true, (3771/5000)⟩, ⟨134, true, (746479/1000000)⟩, ⟨237, true, (182821/500000)⟩, ⟨234, true, (458281/1000000)⟩, ⟨14, false, (27097/50000)⟩, ⟨38, true, (1867/6250)⟩, ⟨37, true, (363059/1000000)⟩, ⟨35, true, (724577/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 34, [76, 75, 15], ⟨137, true, (176481/500000)⟩⟩, ⟨.polynomial 35, [77, 75, 10], ⟨138, true, (321469/1000000)⟩⟩, ⟨.polynomial 36, [13, 39, 69], ⟨148, true, (401497/1000000)⟩⟩, ⟨.polynomial 37, [49, 71, 18], ⟨156, true, (463567/1000000)⟩⟩, ⟨.polynomial 60, [33, 46], ⟨59, true, (78893/500000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (458281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [71, 44, 90, 12, 30, 66], ⟨137, false, (455601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [72, 45, 91, 13, 28, 7, 80], ⟨157, true, (102269/500000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (102269/500000)⟩, ⟨137, false, (455601/1000000)⟩, ⟨123, true, (458281/1000000)⟩, ⟨59, true, (78893/500000)⟩, ⟨156, true, (463567/1000000)⟩, ⟨148, true, (401497/1000000)⟩, ⟨138, true, (321469/1000000)⟩, ⟨137, true, (176481/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨157, true, (102269/500000)⟩, ⟨137, false, (455601/1000000)⟩, ⟨123, true, (458281/1000000)⟩, ⟨59, true, (78893/500000)⟩, ⟨156, true, (463567/1000000)⟩, ⟨148, true, (401497/1000000)⟩, ⟨138, true, (321469/1000000)⟩, ⟨137, true, (176481/500000)⟩, ⟨135, true, (3771/5000)⟩, ⟨134, true, (746479/1000000)⟩, ⟨237, true, (182821/500000)⟩, ⟨14, false, (27097/50000)⟩, ⟨38, true, (1867/6250)⟩, ⟨37, true, (363059/1000000)⟩, ⟨35, true, (724577/1000000)⟩, ⟨24, true, (42121/100000)⟩, ⟨168, true, (135469/1000000)⟩, ⟨467, true, (59643/500000)⟩, ⟨147, true, (70071/500000)⟩, ⟨267, true, (54449/500000)⟩, ⟨57, true, (167463/1000000)⟩, ⟨167, true, (83481/500000)⟩, ⟨357, true, (197637/1000000)⟩, ⟨67, true, (157339/1000000)⟩, ⟨149, true, (10637/100000)⟩, ⟨15, true, (144093/1000000)⟩, ⟨14, true, (161361/1000000)⟩, ⟨13, true, (8251/50000)⟩, ⟨356, true, (190387/1000000)⟩, ⟨569, true, (169141/500000)⟩, ⟨478, true, (33671/200000)⟩, ⟨347, true, (253379/1000000)⟩, ⟨57, false, (13963/50000)⟩, ⟨46, false, (502057/1000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 29, 31, 32, 33, 37, 45, 46, 47, 51, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [33, 17, 23, 59, 12, 52, 49], ⟨378, true, (141877/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [34, 18, 24, 60, 4, 46, 30], ⟨579, true, (38457/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 6, 53, 30, 16, 29], ⟨36, true, (28469/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [38, 3, 10, 25, 43, 63, 29], ⟨47, false, (196133/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [39, 4, 11, 26, 39], ⟨357, false, (77533/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [40, 5, 12, 27, 40], ⟨157, false, (317033/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [7, 27, 56, 57, 46, 32, 2], ⟨46, false, (497303/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 28, 57, 58, 46, 32, 39], ⟨56, false, (541011/1000000)⟩⟩]
def state45 : List Endpoint := [⟨56, false, (541011/1000000)⟩, ⟨46, false, (497303/1000000)⟩, ⟨157, false, (317033/1000000)⟩, ⟨357, false, (77533/250000)⟩, ⟨47, false, (196133/1000000)⟩, ⟨36, true, (28469/250000)⟩, ⟨579, true, (38457/250000)⟩, ⟨378, true, (141877/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 29, 58, 59, 10, 18], ⟨236, true, (21023/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 30, 59, 60, 18, 40], ⟨346, true, (3189/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 31, 60, 61, 18, 32], ⟨356, true, (97147/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [12, 32, 61, 62, 17, 10], ⟨368, true, (4729/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 33, 62, 63, 64, 17, 42], ⟨468, true, (85677/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [14, 34, 63, 64, 48, 7], ⟨156, false, (115627/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 35, 57, 14, 39, 6], ⟨57, false, (274563/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 36, 58, 15, 68, 24, 5], ⟨347, true, (256531/1000000)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (256531/1000000)⟩, ⟨57, false, (274563/1000000)⟩, ⟨156, false, (115627/200000)⟩, ⟨468, true, (85677/500000)⟩, ⟨368, true, (4729/50000)⟩, ⟨356, true, (97147/500000)⟩, ⟨346, true, (3189/15625)⟩, ⟨236, true, (21023/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 37, 59, 16, 62, 21, 3], ⟨478, true, (85173/500000)⟩⟩, ⟨.polynomial 41, [30, 76, 1], ⟨34, true, (71259/100000)⟩⟩, ⟨.polynomial 41, [58, 77, 2], ⟨37, false, (47887/100000)⟩⟩, ⟨.polynomial 69, [32, 39, 41], ⟨35, true, (728159/1000000)⟩⟩, ⟨.polynomial 42, [17, 43, 70], ⟨37, true, (72843/200000)⟩⟩, ⟨.polynomial 43, [12, 40, 71], ⟨237, true, (185041/500000)⟩⟩, ⟨.polynomial 44, [6, 29, 40], ⟨134, true, (149927/200000)⟩⟩, ⟨.polynomial 44, [59, 7, 30], ⟨147, false, (52049/200000)⟩⟩]
def state47 : List Endpoint := [⟨147, false, (52049/200000)⟩, ⟨134, true, (149927/200000)⟩, ⟨237, true, (185041/500000)⟩, ⟨37, true, (72843/200000)⟩, ⟨35, true, (728159/1000000)⟩, ⟨37, false, (47887/100000)⟩, ⟨34, true, (71259/100000)⟩, ⟨478, true, (85173/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 61, [46, 31, 24], ⟨135, true, (755137/1000000)⟩⟩, ⟨.polynomial 70, [76, 13, 41], ⟨138, true, (323049/1000000)⟩⟩, ⟨.polynomial 47, [69, 24, 67], ⟨569, true, (84957/250000)⟩⟩, ⟨.polynomial 48, [7, 78, 54, 16, 62], ⟨36, true, (28751/250000)⟩⟩, ⟨.polynomial 6, [30, 78, 6, 79, 29], ⟨236, true, (16909/100000)⟩⟩, ⟨.polynomial 7, [6, 79, 13, 80, 30], ⟨346, true, (25673/125000)⟩⟩, ⟨.polynomial 8, [5, 80, 52, 81, 31], ⟨356, true, (38897/200000)⟩⟩, ⟨.polynomial 71, [82, 30, 5, 81, 32], ⟨368, true, (94903/1000000)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (94903/1000000)⟩, ⟨356, true, (38897/200000)⟩, ⟨346, true, (25673/125000)⟩, ⟨236, true, (16909/100000)⟩, ⟨36, true, (28751/250000)⟩, ⟨569, true, (84957/250000)⟩, ⟨138, true, (323049/1000000)⟩, ⟨135, true, (755137/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨368, true, (94903/1000000)⟩, ⟨356, true, (38897/200000)⟩, ⟨346, true, (25673/125000)⟩, ⟨236, true, (16909/100000)⟩, ⟨36, true, (28751/250000)⟩, ⟨569, true, (84957/250000)⟩, ⟨135, true, (755137/1000000)⟩, ⟨147, false, (52049/200000)⟩, ⟨134, true, (149927/200000)⟩, ⟨37, true, (72843/200000)⟩, ⟨37, false, (47887/100000)⟩, ⟨34, true, (71259/100000)⟩, ⟨478, true, (85173/500000)⟩, ⟨347, true, (256531/1000000)⟩, ⟨57, false, (274563/1000000)⟩, ⟨468, true, (85677/500000)⟩, ⟨56, false, (541011/1000000)⟩, ⟨46, false, (497303/1000000)⟩, ⟨357, false, (77533/250000)⟩, ⟨157, true, (102269/500000)⟩, ⟨123, true, (458281/1000000)⟩, ⟨137, true, (176481/500000)⟩, ⟨14, false, (27097/50000)⟩, ⟨24, true, (42121/100000)⟩, ⟨467, true, (59643/500000)⟩, ⟨57, true, (167463/1000000)⟩, ⟨149, true, (10637/100000)⟩, ⟨15, true, (144093/1000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17, 19, 24, 25, 27, 32, 34, 39, 43, 47, 49, 52, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 62, [54, 6, 27, 20, 32], ⟨13, true, (83969/500000)⟩⟩, ⟨.polynomial 9, [55, 27, 52, 50, 32], ⟨14, true, (6467/40000)⟩⟩, ⟨.polynomial 9, [56, 28, 53, 51, 24], ⟨129, true, (28099/200000)⟩⟩, ⟨.polynomial 10, [2, 41, 54, 9, 31], ⟨15, true, (145387/1000000)⟩⟩, ⟨.polynomial 63, [24, 42, 1, 10, 36], ⟨139, true, (91641/500000)⟩⟩, ⟨.polynomial 64, [13, 43, 0, 47, 34], ⟨149, true, (107869/1000000)⟩⟩, ⟨.polynomial 52, [16, 13, 58, 27, 19], ⟨17, false, (89461/250000)⟩⟩, ⟨.polynomial 12, [16, 44, 32, 50, 25], ⟨67, true, (31887/200000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (31887/200000)⟩, ⟨17, false, (89461/250000)⟩, ⟨149, true, (107869/1000000)⟩, ⟨139, true, (91641/500000)⟩, ⟨15, true, (145387/1000000)⟩, ⟨129, true, (28099/200000)⟩, ⟨14, true, (6467/40000)⟩, ⟨13, true, (83969/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 13, [29, 45, 51, 27, 26], ⟨167, true, (83589/500000)⟩⟩, ⟨.polynomial 15, [10, 61, 46, 20, 52, 62, 26], ⟨357, true, (201721/1000000)⟩⟩, ⟨.polynomial 21, [33, 31, 57, 9, 62, 30, 40], ⟨27, true, (118949/500000)⟩⟩, ⟨.polynomial 22, [64, 32, 52, 10, 63, 17, 41], ⟨57, true, (84171/500000)⟩⟩, ⟨.polynomial 53, [60, 33, 36, 32, 59, 56, 42], ⟨267, true, (5527/50000)⟩⟩, ⟨.polynomial 54, [19, 65, 9, 26, 12, 54, 46], ⟨147, true, (141929/1000000)⟩⟩, ⟨.polynomial 24, [60, 5, 56, 57, 22, 51, 43], ⟨467, true, (119819/1000000)⟩⟩, ⟨.polynomial 68, [23, 65, 13, 15, 14, 30, 49], ⟨168, true, (137417/1000000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (137417/1000000)⟩, ⟨467, true, (119819/1000000)⟩, ⟨147, true, (141929/1000000)⟩, ⟨267, true, (5527/50000)⟩, ⟨57, true, (84171/500000)⟩, ⟨27, true, (118949/500000)⟩, ⟨357, true, (201721/1000000)⟩, ⟨167, true, (83589/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 25, [5, 68, 63], ⟨24, true, (211949/500000)⟩⟩, ⟨.polynomial 66, [26, 5, 7], ⟨35, true, (367139/500000)⟩⟩, ⟨.polynomial 28, [22, 10, 61], ⟨37, true, (367439/1000000)⟩⟩, ⟨.polynomial 57, [23, 69, 19], ⟨38, true, (302907/1000000)⟩⟩, ⟨.polynomial 58, [72, 13, 27], ⟨14, false, (525089/1000000)⟩⟩, ⟨.polynomial 31, [24, 69, 23], ⟨234, true, (233737/500000)⟩⟩, ⟨.polynomial 32, [25, 9, 65], ⟨237, true, (37263/100000)⟩⟩, ⟨.polynomial 65, [36, 44, 9], ⟨134, true, (375711/500000)⟩⟩]
def state51 : List Endpoint := [⟨134, true, (375711/500000)⟩, ⟨237, true, (37263/100000)⟩, ⟨234, true, (233737/500000)⟩, ⟨14, false, (525089/1000000)⟩, ⟨38, true, (302907/1000000)⟩, ⟨37, true, (367439/1000000)⟩, ⟨35, true, (367139/500000)⟩, ⟨24, true, (211949/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 59, [14, 45, 43], ⟨135, true, (759221/1000000)⟩⟩, ⟨.polynomial 34, [69, 68, 16], ⟨137, true, (176589/500000)⟩⟩, ⟨.polynomial 35, [70, 26, 10], ⟨138, true, (8133/25000)⟩⟩, ⟨.polynomial 36, [13, 39, 63], ⟨148, true, (16211/40000)⟩⟩, ⟨.polynomial 37, [47, 65, 19], ⟨156, true, (116179/250000)⟩⟩, ⟨.polynomial 60, [34, 45], ⟨59, true, (16011/100000)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (233737/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [65, 44, 83, 12, 30, 61], ⟨137, false, (11269/25000)⟩⟩]
def state52 : List Endpoint := [⟨137, false, (11269/25000)⟩, ⟨123, true, (233737/500000)⟩, ⟨59, true, (16011/100000)⟩, ⟨156, true, (116179/250000)⟩, ⟨148, true, (16211/40000)⟩, ⟨138, true, (8133/25000)⟩, ⟨137, true, (176589/500000)⟩, ⟨135, true, (759221/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [66, 45, 84, 13, 28, 7, 74], ⟨157, true, (41111/200000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [50, 18, 25, 85, 13, 78, 33], ⟨378, true, (14393/100000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [51, 19, 26, 86, 4, 73, 39], ⟨579, true, (2427/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [64, 6, 79, 36, 17, 34], ⟨36, true, (2327/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [65, 3, 10, 26, 70, 89, 34], ⟨47, false, (11947/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [66, 4, 11, 27, 66], ⟨357, false, (308899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [67, 5, 12, 28, 67], ⟨157, false, (312733/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [7, 30, 82, 83, 73, 37, 2], ⟨46, false, (246327/500000)⟩⟩]
def state53 : List Endpoint := [⟨46, false, (246327/500000)⟩, ⟨157, false, (312733/1000000)⟩, ⟨357, false, (308899/1000000)⟩, ⟨47, false, (11947/62500)⟩, ⟨36, true, (2327/20000)⟩, ⟨579, true, (2427/15625)⟩, ⟨378, true, (14393/100000)⟩, ⟨157, true, (41111/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨46, false, (246327/500000)⟩, ⟨157, false, (312733/1000000)⟩, ⟨357, false, (308899/1000000)⟩, ⟨36, true, (2327/20000)⟩, ⟨579, true, (2427/15625)⟩, ⟨378, true, (14393/100000)⟩, ⟨157, true, (41111/200000)⟩, ⟨137, false, (11269/25000)⟩, ⟨123, true, (233737/500000)⟩, ⟨148, true, (16211/40000)⟩, ⟨138, true, (8133/25000)⟩, ⟨137, true, (176589/500000)⟩, ⟨135, true, (759221/1000000)⟩, ⟨134, true, (375711/500000)⟩, ⟨237, true, (37263/100000)⟩, ⟨14, false, (525089/1000000)⟩, ⟨37, true, (367439/1000000)⟩, ⟨24, true, (211949/500000)⟩, ⟨168, true, (137417/1000000)⟩, ⟨467, true, (119819/1000000)⟩, ⟨147, true, (141929/1000000)⟩, ⟨267, true, (5527/50000)⟩, ⟨57, true, (84171/500000)⟩, ⟨357, true, (201721/1000000)⟩, ⟨167, true, (83589/500000)⟩, ⟨67, true, (31887/200000)⟩, ⟨149, true, (107869/1000000)⟩, ⟨15, true, (145387/1000000)⟩, ⟨13, true, (83969/500000)⟩, ⟨478, true, (85173/500000)⟩, ⟨347, true, (256531/1000000)⟩, ⟨57, false, (274563/1000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 36, 39, 52, 53, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [7, 24, 47, 48, 37, 27, 31], ⟨56, false, (536267/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [8, 25, 48, 49, 9, 15], ⟨236, true, (10833/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [9, 26, 49, 50, 15, 32], ⟨346, true, (207959/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 27, 50, 51, 15, 26], ⟨356, true, (198259/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [11, 28, 51, 52, 14, 9], ⟨368, true, (48407/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 29, 52, 53, 54, 14, 34], ⟨468, true, (34677/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [13, 30, 53, 54, 39, 7], ⟨156, false, (287069/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 31, 48, 13, 34, 6], ⟨57, false, (269701/1000000)⟩⟩]
def state54 : List Endpoint := [⟨57, false, (269701/1000000)⟩, ⟨156, false, (287069/500000)⟩, ⟨468, true, (34677/200000)⟩, ⟨368, true, (48407/500000)⟩, ⟨356, true, (198259/1000000)⟩, ⟨346, true, (207959/1000000)⟩, ⟨236, true, (10833/62500)⟩, ⟨56, false, (536267/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 32, 49, 14, 58, 21, 5], ⟨347, true, (129853/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 33, 50, 15, 53, 18, 3], ⟨478, true, (86181/500000)⟩⟩, ⟨.polynomial 41, [26, 66, 1], ⟨34, true, (144029/200000)⟩⟩, ⟨.polynomial 41, [49, 67, 2], ⟨37, false, (95139/200000)⟩⟩, ⟨.polynomial 69, [28, 34, 35], ⟨35, true, (368751/500000)⟩⟩, ⟨.polynomial 42, [16, 38, 60], ⟨37, true, (73757/200000)⟩⟩, ⟨.polynomial 72, [17, 68, 9], ⟨38, true, (76541/250000)⟩⟩, ⟨.polynomial 43, [13, 36, 62], ⟨237, true, (94217/250000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (94217/250000)⟩, ⟨38, true, (76541/250000)⟩, ⟨37, true, (73757/200000)⟩, ⟨35, true, (368751/500000)⟩, ⟨37, false, (95139/200000)⟩, ⟨34, true, (144029/200000)⟩, ⟨478, true, (86181/500000)⟩, ⟨347, true, (129853/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 44, [7, 27, 36], ⟨134, true, (754813/1000000)⟩⟩, ⟨.polynomial 44, [51, 8, 28], ⟨147, false, (128427/500000)⟩⟩, ⟨.polynomial 61, [41, 29, 24], ⟨135, true, (380227/500000)⟩⟩, ⟨.polynomial 70, [67, 14, 37], ⟨138, true, (327231/1000000)⟩⟩, ⟨.polynomial 47, [61, 24, 59], ⟨569, true, (21333/62500)⟩⟩, ⟨.polynomial 5, [8, 70, 6, 71, 59], ⟨358, true, (32929/250000)⟩⟩, ⟨.polynomial 48, [9, 70, 50, 18, 55], ⟨36, true, (58713/500000)⟩⟩, ⟨.polynomial 6, [31, 70, 7, 71, 30], ⟨236, true, (174203/1000000)⟩⟩]
def state56 : List Endpoint := [⟨236, true, (174203/1000000)⟩, ⟨36, true, (58713/500000)⟩, ⟨358, true, (32929/250000)⟩, ⟨569, true, (21333/62500)⟩, ⟨138, true, (327231/1000000)⟩, ⟨135, true, (380227/500000)⟩, ⟨147, false, (128427/500000)⟩, ⟨134, true, (754813/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 7, [7, 71, 15, 72, 31], ⟨346, true, (209313/1000000)⟩⟩, ⟨.polynomial 8, [6, 72, 48, 73, 32], ⟨356, true, (99257/500000)⟩⟩, ⟨.polynomial 71, [74, 31, 6, 73, 33], ⟨368, true, (97209/1000000)⟩⟩, ⟨.polynomial 62, [85, 8, 54, 35, 63], ⟨13, true, (6837/40000)⟩⟩, ⟨.polynomial 9, [86, 54, 83, 81, 63], ⟨14, true, (161971/1000000)⟩⟩, ⟨.polynomial 9, [87, 55, 84, 82, 44], ⟨129, true, (14527/100000)⟩⟩, ⟨.polynomial 10, [2, 72, 85, 11, 62], ⟨15, true, (29339/200000)⟩⟩, ⟨.polynomial 63, [39, 73, 1, 12, 67], ⟨139, true, (47433/250000)⟩⟩]
def state57 : List Endpoint := [⟨139, true, (47433/250000)⟩, ⟨15, true, (29339/200000)⟩, ⟨129, true, (14527/100000)⟩, ⟨14, true, (161971/1000000)⟩, ⟨13, true, (6837/40000)⟩, ⟨368, true, (97209/1000000)⟩, ⟨356, true, (99257/500000)⟩, ⟨346, true, (209313/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨139, true, (47433/250000)⟩, ⟨15, true, (29339/200000)⟩, ⟨14, true, (161971/1000000)⟩, ⟨13, true, (6837/40000)⟩, ⟨368, true, (97209/1000000)⟩, ⟨356, true, (99257/500000)⟩, ⟨346, true, (209313/1000000)⟩, ⟨236, true, (174203/1000000)⟩, ⟨36, true, (58713/500000)⟩, ⟨358, true, (32929/250000)⟩, ⟨569, true, (21333/62500)⟩, ⟨135, true, (380227/500000)⟩, ⟨147, false, (128427/500000)⟩, ⟨134, true, (754813/1000000)⟩, ⟨37, true, (73757/200000)⟩, ⟨37, false, (95139/200000)⟩, ⟨34, true, (144029/200000)⟩, ⟨478, true, (86181/500000)⟩, ⟨347, true, (129853/500000)⟩, ⟨57, false, (269701/1000000)⟩, ⟨468, true, (34677/200000)⟩, ⟨56, false, (536267/1000000)⟩, ⟨46, false, (246327/500000)⟩, ⟨357, false, (308899/1000000)⟩, ⟨157, true, (41111/200000)⟩, ⟨123, true, (233737/500000)⟩, ⟨137, true, (176589/500000)⟩, ⟨24, true, (211949/500000)⟩, ⟨467, true, (119819/1000000)⟩, ⟨57, true, (84171/500000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 20, 21, 22, 23, 24, 26, 31, 32, 34, 38, 40, 43, 49, 51, 54, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 64, [13, 40, 0, 44, 31], ⟨149, true, (6837/62500)⟩⟩, ⟨.polynomial 52, [16, 13, 55, 27, 19], ⟨17, false, (43/125)⟩⟩, ⟨.polynomial 12, [16, 41, 31, 47, 25], ⟨67, true, (10107/62500)⟩⟩, ⟨.polynomial 13, [29, 42, 48, 27, 26], ⟨167, true, (168217/1000000)⟩⟩, ⟨.polynomial 15, [9, 58, 43, 20, 49, 59, 26], ⟨357, true, (205811/1000000)⟩⟩, ⟨.polynomial 21, [32, 31, 54, 8, 59, 30, 37], ⟨27, true, (240397/1000000)⟩⟩, ⟨.polynomial 22, [61, 32, 49, 9, 60, 17, 38], ⟨57, true, (169273/1000000)⟩⟩, ⟨.polynomial 53, [57, 33, 35, 32, 56, 53, 39], ⟨267, true, (11211/100000)⟩⟩]
def state58 : List Endpoint := [⟨267, true, (11211/100000)⟩, ⟨57, true, (169273/1000000)⟩, ⟨27, true, (240397/1000000)⟩, ⟨357, true, (205811/1000000)⟩, ⟨167, true, (168217/1000000)⟩, ⟨67, true, (10107/62500)⟩, ⟨17, false, (43/125)⟩, ⟨149, true, (6837/62500)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 54, [19, 62, 9, 26, 11, 51, 43], ⟨147, true, (71871/500000)⟩⟩, ⟨.polynomial 24, [57, 5, 53, 54, 22, 48, 40], ⟨467, true, (120533/1000000)⟩⟩, ⟨.polynomial 68, [23, 62, 12, 14, 13, 30, 46], ⟨168, true, (436/3125)⟩⟩, ⟨.polynomial 25, [5, 65, 60], ⟨24, true, (426397/1000000)⟩⟩, ⟨.polynomial 66, [26, 5, 7], ⟨35, true, (743869/1000000)⟩⟩, ⟨.polynomial 28, [21, 10, 58], ⟨37, true, (186069/500000)⟩⟩, ⟨.polynomial 57, [22, 66, 18], ⟨38, true, (61527/200000)⟩⟩, ⟨.polynomial 58, [69, 13, 27], ⟨14, false, (253927/500000)⟩⟩]
def state59 : List Endpoint := [⟨14, false, (253927/500000)⟩, ⟨38, true, (61527/200000)⟩, ⟨37, true, (186069/500000)⟩, ⟨35, true, (743869/1000000)⟩, ⟨24, true, (426397/1000000)⟩, ⟨168, true, (436/3125)⟩, ⟨467, true, (120533/1000000)⟩, ⟨147, true, (71871/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 31, [23, 66, 22], ⟨234, true, (119129/250000)⟩⟩, ⟨.polynomial 32, [24, 9, 62], ⟨237, true, (379313/1000000)⟩⟩, ⟨.polynomial 65, [36, 44, 9], ⟨134, true, (378313/500000)⟩⟩, ⟨.polynomial 59, [14, 45, 43], ⟨135, true, (11946/15625)⟩⟩, ⟨.polynomial 34, [66, 65, 16], ⟨137, true, (354217/1000000)⟩⟩, ⟨.polynomial 35, [67, 25, 10], ⟨138, true, (329729/1000000)⟩⟩, ⟨.polynomial 36, [13, 39, 60], ⟨148, true, (25569/62500)⟩⟩, ⟨.polynomial 37, [47, 62, 19], ⟨156, true, (116693/250000)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (116693/250000)⟩, ⟨148, true, (25569/62500)⟩, ⟨138, true, (329729/1000000)⟩, ⟨137, true, (354217/1000000)⟩, ⟨135, true, (11946/15625)⟩, ⟨134, true, (378313/500000)⟩, ⟨237, true, (379313/1000000)⟩, ⟨234, true, (119129/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [34, 45], ⟨59, true, (203/1250)⟩⟩, ⟨.polynomial 39, [8], ⟨123, true, (119129/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [62, 44, 80, 12, 29, 58], ⟨137, false, (445847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [63, 45, 81, 13, 28, 7, 71], ⟨157, true, (206621/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [50, 18, 25, 82, 13, 75, 32], ⟨378, true, (146307/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 5,9, false⟩, [51, 19, 26, 83, 4, 70, 39], ⟨579, true, (156857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 6, 76, 35, 17, 33], ⟨36, true, (118841/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [62, 3, 10, 26, 67, 86, 33], ⟨47, false, (185217/1000000)⟩⟩]
def state61 : List Endpoint := [⟨47, false, (185217/1000000)⟩, ⟨36, true, (118841/1000000)⟩, ⟨579, true, (156857/1000000)⟩, ⟨378, true, (146307/1000000)⟩, ⟨157, true, (206621/1000000)⟩, ⟨137, false, (445847/1000000)⟩, ⟨123, true, (119129/250000)⟩, ⟨59, true, (203/1250)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [63, 4, 11, 27, 63], ⟨357, false, (153397/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [64, 5, 12, 28, 64], ⟨157, false, (76901/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [7, 30, 79, 80, 70, 36, 2], ⟨46, false, (97531/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [8, 31, 80, 81, 70, 36, 54], ⟨56, false, (531329/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 32, 81, 82, 10, 18], ⟨236, true, (89259/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 33, 82, 83, 18, 55], ⟨346, true, (105999/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [11, 34, 83, 84, 18, 33], ⟨356, true, (25301/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [12, 35, 84, 85, 17, 10], ⟨368, true, (99297/1000000)⟩⟩]
def state62 : List Endpoint := [⟨368, true, (99297/1000000)⟩, ⟨356, true, (25301/125000)⟩, ⟨346, true, (105999/500000)⟩, ⟨236, true, (89259/500000)⟩, ⟨56, false, (531329/1000000)⟩, ⟨46, false, (97531/200000)⟩, ⟨157, false, (76901/250000)⟩, ⟨357, false, (153397/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨368, true, (99297/1000000)⟩, ⟨356, true, (25301/125000)⟩, ⟨346, true, (105999/500000)⟩, ⟨236, true, (89259/500000)⟩, ⟨56, false, (531329/1000000)⟩, ⟨46, false, (97531/200000)⟩, ⟨157, false, (76901/250000)⟩, ⟨357, false, (153397/500000)⟩, ⟨36, true, (118841/1000000)⟩, ⟨579, true, (156857/1000000)⟩, ⟨157, true, (206621/1000000)⟩, ⟨137, false, (445847/1000000)⟩, ⟨123, true, (119129/250000)⟩, ⟨148, true, (25569/62500)⟩, ⟨138, true, (329729/1000000)⟩, ⟨137, true, (354217/1000000)⟩, ⟨134, true, (378313/500000)⟩, ⟨14, false, (253927/500000)⟩, ⟨37, true, (186069/500000)⟩, ⟨24, true, (426397/1000000)⟩, ⟨168, true, (436/3125)⟩, ⟨467, true, (120533/1000000)⟩, ⟨147, true, (71871/500000)⟩, ⟨267, true, (11211/100000)⟩, ⟨57, true, (169273/1000000)⟩, ⟨357, true, (205811/1000000)⟩, ⟨167, true, (168217/1000000)⟩, ⟨67, true, (10107/62500)⟩, ⟨149, true, (6837/62500)⟩, ⟨15, true, (29339/200000)⟩, ⟨13, true, (6837/40000)⟩, ⟨358, true, (32929/250000)⟩, ⟨478, true, (86181/500000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 21, 24, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 41, 43, 49, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 26, 48, 49, 50, 13, 32], ⟨468, true, (17549/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [12, 27, 49, 50, 35, 7], ⟨156, false, (284917/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [0, 28, 44, 12, 31, 6], ⟨57, false, (131911/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 29, 45, 13, 54, 19, 5], ⟨347, true, (65781/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 30, 46, 14, 35, 18, 4], ⟨378, true, (73237/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 31, 47, 15, 50, 18, 4], ⟨478, true, (349/2000)⟩⟩, ⟨.polynomial 41, [24, 63, 2], ⟨34, true, (364131/500000)⟩⟩, ⟨.polynomial 41, [46, 64, 3], ⟨37, false, (472277/1000000)⟩⟩]
def state63 : List Endpoint := [⟨37, false, (472277/1000000)⟩, ⟨34, true, (364131/500000)⟩, ⟨478, true, (349/2000)⟩, ⟨378, true, (73237/500000)⟩, ⟨347, true, (65781/250000)⟩, ⟨57, false, (131911/500000)⟩, ⟨156, false, (284917/500000)⟩, ⟨468, true, (17549/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 69, [26, 32, 33], ⟨35, true, (373611/500000)⟩⟩, ⟨.polynomial 42, [17, 36, 57], ⟨37, true, (373553/1000000)⟩⟩, ⟨.polynomial 72, [18, 65, 10], ⟨38, true, (155569/500000)⟩⟩, ⟨.polynomial 43, [14, 34, 59], ⟨237, true, (95907/250000)⟩⟩, ⟨.polynomial 44, [8, 27, 34], ⟨134, true, (761083/1000000)⟩⟩, ⟨.polynomial 44, [48, 9, 28], ⟨147, false, (252397/1000000)⟩⟩, ⟨.polynomial 61, [39, 29, 24], ⟨135, true, (766649/1000000)⟩⟩, ⟨.polynomial 70, [64, 15, 35], ⟨138, true, (331817/1000000)⟩⟩]
def state64 : List Endpoint := [⟨138, true, (331817/1000000)⟩, ⟨135, true, (766649/1000000)⟩, ⟨147, false, (252397/1000000)⟩, ⟨134, true, (761083/1000000)⟩, ⟨237, true, (95907/250000)⟩, ⟨38, true, (155569/500000)⟩, ⟨37, true, (373553/1000000)⟩, ⟨35, true, (373611/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 47, [58, 25, 56], ⟨569, true, (342857/1000000)⟩⟩, ⟨.polynomial 5, [8, 67, 6, 68, 56], ⟨358, true, (66801/500000)⟩⟩, ⟨.polynomial 48, [9, 67, 48, 19, 52], ⟨36, true, (3749/31250)⟩⟩, ⟨.polynomial 6, [31, 67, 7, 68, 30], ⟨236, true, (89709/500000)⟩⟩, ⟨.polynomial 7, [7, 68, 16, 69, 31], ⟨346, true, (213641/1000000)⟩⟩, ⟨.polynomial 8, [6, 69, 46, 70, 32], ⟨356, true, (202847/1000000)⟩⟩, ⟨.polynomial 71, [71, 17, 6, 70, 33], ⟨368, true, (99767/1000000)⟩⟩, ⟨.polynomial 62, [82, 8, 52, 35, 60], ⟨13, true, (21753/125000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (21753/125000)⟩, ⟨368, true, (99767/1000000)⟩, ⟨356, true, (202847/1000000)⟩, ⟨346, true, (213641/1000000)⟩, ⟨236, true, (89709/500000)⟩, ⟨36, true, (3749/31250)⟩, ⟨358, true, (66801/500000)⟩, ⟨569, true, (342857/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 9, [83, 52, 80, 78, 60], ⟨14, true, (5071/31250)⟩⟩, ⟨.polynomial 9, [84, 53, 81, 79, 42], ⟨129, true, (150479/1000000)⟩⟩, ⟨.polynomial 10, [2, 69, 82, 11, 59], ⟨15, true, (148159/1000000)⟩⟩, ⟨.polynomial 63, [39, 70, 1, 12, 64], ⟨139, true, (196799/1000000)⟩⟩, ⟨.polynomial 64, [15, 71, 0, 75, 62], ⟨149, true, (889/8000)⟩⟩, ⟨.polynomial 52, [21, 15, 86, 44, 25], ⟨17, false, (327827/1000000)⟩⟩, ⟨.polynomial 12, [20, 72, 54, 78, 37], ⟨67, true, (164549/1000000)⟩⟩, ⟨.polynomial 13, [46, 73, 79, 41, 38], ⟨167, true, (170009/1000000)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (170009/1000000)⟩, ⟨67, true, (164549/1000000)⟩, ⟨17, false, (327827/1000000)⟩, ⟨149, true, (889/8000)⟩, ⟨139, true, (196799/1000000)⟩, ⟨15, true, (148159/1000000)⟩, ⟨129, true, (150479/1000000)⟩, ⟨14, true, (5071/31250)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨167, true, (170009/1000000)⟩, ⟨67, true, (164549/1000000)⟩, ⟨17, false, (327827/1000000)⟩, ⟨149, true, (889/8000)⟩, ⟨15, true, (148159/1000000)⟩, ⟨14, true, (5071/31250)⟩, ⟨13, true, (21753/125000)⟩, ⟨368, true, (99767/1000000)⟩, ⟨356, true, (202847/1000000)⟩, ⟨346, true, (213641/1000000)⟩, ⟨236, true, (89709/500000)⟩, ⟨36, true, (3749/31250)⟩, ⟨358, true, (66801/500000)⟩, ⟨569, true, (342857/1000000)⟩, ⟨135, true, (766649/1000000)⟩, ⟨147, false, (252397/1000000)⟩, ⟨134, true, (761083/1000000)⟩, ⟨37, true, (373553/1000000)⟩, ⟨37, false, (472277/1000000)⟩, ⟨34, true, (364131/500000)⟩, ⟨478, true, (349/2000)⟩, ⟨378, true, (73237/500000)⟩, ⟨347, true, (65781/250000)⟩, ⟨57, false, (131911/500000)⟩, ⟨468, true, (17549/100000)⟩, ⟨56, false, (531329/1000000)⟩, ⟨46, false, (97531/200000)⟩, ⟨157, true, (206621/1000000)⟩, ⟨123, true, (119129/250000)⟩, ⟨137, true, (354217/1000000)⟩, ⟨24, true, (426397/1000000)⟩, ⟨467, true, (120533/1000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 24, 25, 26, 27, 28, 29, 31, 36, 37, 42, 44, 47, 51, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 15, [8, 56, 41, 19, 47, 57, 26], ⟨357, true, (26287/125000)⟩⟩, ⟨.polynomial 21, [31, 30, 52, 7, 57, 29, 35], ⟨27, true, (243219/1000000)⟩⟩, ⟨.polynomial 22, [59, 31, 47, 8, 58, 16, 36], ⟨57, true, (21309/125000)⟩⟩, ⟨.polynomial 53, [55, 32, 34, 31, 54, 51, 37], ⟨267, true, (56929/500000)⟩⟩, ⟨.polynomial 54, [18, 60, 8, 26, 10, 49, 41], ⟨147, true, (911/6250)⟩⟩, ⟨.polynomial 73, [24, 46, 55, 6, 62, 52, 42], ⟨467, true, (60779/500000)⟩⟩, ⟨.polynomial 68, [22, 60, 11, 13, 12, 30, 44], ⟨168, true, (141851/1000000)⟩⟩, ⟨.polynomial 56, [26, 47, 12, 28, 13, 27, 41], ⟨78, true, (28023/200000)⟩⟩]
def state67 : List Endpoint := [⟨78, true, (28023/200000)⟩, ⟨168, true, (141851/1000000)⟩, ⟨467, true, (60779/500000)⟩, ⟨147, true, (911/6250)⟩, ⟨267, true, (56929/500000)⟩, ⟨57, true, (21309/125000)⟩, ⟨27, true, (243219/1000000)⟩, ⟨357, true, (26287/125000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [6, 64, 59], ⟨24, true, (429219/1000000)⟩⟩, ⟨.polynomial 66, [26, 6, 8], ⟨35, true, (754321/1000000)⟩⟩, ⟨.polynomial 28, [21, 11, 57], ⟨37, true, (377517/1000000)⟩⟩, ⟨.polynomial 57, [22, 65, 18], ⟨38, true, (62547/200000)⟩⟩, ⟨.polynomial 58, [68, 14, 27], ⟨14, false, (60903/125000)⟩⟩, ⟨.polynomial 29, [69, 5, 33], ⟨48, true, (81523/200000)⟩⟩, ⟨.polynomial 31, [24, 66, 23], ⟨234, true, (486059/1000000)⟩⟩, ⟨.polynomial 32, [25, 11, 62], ⟨237, true, (96569/250000)⟩⟩]
def state68 : List Endpoint := [⟨237, true, (96569/250000)⟩, ⟨234, true, (486059/1000000)⟩, ⟨48, true, (81523/200000)⟩, ⟨14, false, (60903/125000)⟩, ⟨38, true, (62547/200000)⟩, ⟨37, true, (377517/1000000)⟩, ⟨35, true, (754321/1000000)⟩, ⟨24, true, (429219/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 65, [38, 45, 11], ⟨134, true, (763101/1000000)⟩⟩, ⟨.polynomial 59, [16, 46, 44], ⟨135, true, (385567/500000)⟩⟩, ⟨.polynomial 34, [66, 65, 18], ⟨137, true, (356009/1000000)⟩⟩, ⟨.polynomial 35, [67, 26, 12], ⟨138, true, (167309/500000)⟩⟩, ⟨.polynomial 36, [15, 40, 60], ⟨148, true, (20663/50000)⟩⟩, ⟨.polynomial 37, [48, 62, 21], ⟨156, true, (46963/100000)⟩⟩, ⟨.polynomial 39, [7], ⟨123, true, (486059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [61, 45, 79, 12, 29, 57], ⟨137, false, (55071/125000)⟩⟩]
def state69 : List Endpoint := [⟨137, false, (55071/125000)⟩, ⟨123, true, (486059/1000000)⟩, ⟨156, true, (46963/100000)⟩, ⟨148, true, (20663/50000)⟩, ⟨138, true, (167309/500000)⟩, ⟨137, true, (356009/1000000)⟩, ⟨135, true, (385567/500000)⟩, ⟨134, true, (763101/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [62, 46, 80, 13, 28, 6, 70], ⟨157, true, (207893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [43, 72, 26, 36, 11, 74, 45], ⟨468, true, (21957/125000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [52, 20, 27, 82, 14, 75, 33], ⟨378, true, (149063/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 68, 28, 24, 13, 71, 1], ⟨478, true, (174587/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [61, 6, 76, 36, 18, 34], ⟨36, true, (6077/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, false⟩, [62, 4, 10, 28, 67, 86, 34], ⟨47, false, (4449/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,5, true⟩, [63, 5, 11, 29, 63], ⟨357, false, (30373/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,1, true⟩, [64, 6, 12, 30, 65, 77], ⟨147, false, (248609/1000000)⟩⟩]
def state70 : List Endpoint := [⟨147, false, (248609/1000000)⟩, ⟨357, false, (30373/100000)⟩, ⟨47, false, (4449/25000)⟩, ⟨36, true, (6077/50000)⟩, ⟨478, true, (174587/1000000)⟩, ⟨378, true, (149063/1000000)⟩, ⟨468, true, (21957/125000)⟩, ⟨157, true, (207893/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [65, 7, 13, 31, 65], ⟨157, false, (301327/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,4, false⟩, [9, 33, 80, 81, 71, 38, 3], ⟨46, false, (60247/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [10, 34, 81, 82, 71, 38, 57], ⟨56, false, (525749/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 35, 82, 83, 12, 19], ⟨236, true, (92071/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 36, 83, 84, 19, 58], ⟨346, true, (216627/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [13, 37, 84, 85, 19, 36], ⟨356, true, (207171/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [14, 38, 85, 86, 18, 11], ⟨368, true, (1021/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [15, 39, 86, 87, 73, 7], ⟨146, false, (55503/100000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (55503/100000)⟩, ⟨368, true, (1021/10000)⟩, ⟨356, true, (207171/1000000)⟩, ⟨346, true, (216627/1000000)⟩, ⟨236, true, (92071/500000)⟩, ⟨56, false, (525749/1000000)⟩, ⟨46, false, (60247/125000)⟩, ⟨157, false, (301327/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨146, false, (55503/100000)⟩, ⟨368, true, (1021/10000)⟩, ⟨356, true, (207171/1000000)⟩, ⟨346, true, (216627/1000000)⟩, ⟨236, true, (92071/500000)⟩, ⟨56, false, (525749/1000000)⟩, ⟨46, false, (60247/125000)⟩, ⟨157, false, (301327/1000000)⟩, ⟨357, false, (30373/100000)⟩, ⟨36, true, (6077/50000)⟩, ⟨478, true, (174587/1000000)⟩, ⟨157, true, (207893/1000000)⟩, ⟨137, false, (55071/125000)⟩, ⟨123, true, (486059/1000000)⟩, ⟨148, true, (20663/50000)⟩, ⟨138, true, (167309/500000)⟩, ⟨137, true, (356009/1000000)⟩, ⟨134, true, (763101/1000000)⟩, ⟨14, false, (60903/125000)⟩, ⟨37, true, (377517/1000000)⟩, ⟨24, true, (429219/1000000)⟩, ⟨168, true, (141851/1000000)⟩, ⟨467, true, (60779/500000)⟩, ⟨147, true, (911/6250)⟩, ⟨267, true, (56929/500000)⟩, ⟨57, true, (21309/125000)⟩, ⟨357, true, (26287/125000)⟩, ⟨167, true, (170009/1000000)⟩, ⟨67, true, (164549/1000000)⟩, ⟨149, true, (889/8000)⟩, ⟨15, true, (148159/1000000)⟩, ⟨13, true, (21753/125000)⟩, ⟨358, true, (66801/500000)⟩, ⟨569, true, (342857/1000000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨129, false, (235473198691/500000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (89043/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 16, 17, 19, 20, 21, 23, 27, 29, 31, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 46, 52, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 27, 49, 50, 51, 14, 10], ⟨468, true, (88913/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [13, 28, 50, 51, 36, 8], ⟨156, false, (564941/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 29, 24, 25, 47, 46, 35], ⟨579, true, (19827/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 30, 46, 14, 55, 20, 6], ⟨347, true, (53441/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [2, 31, 47, 15, 36, 19, 5], ⟨378, true, (4683/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 32, 48, 16, 51, 19, 4], ⟨478, true, (22117/125000)⟩⟩, ⟨.polynomial 41, [25, 64, 2], ⟨34, true, (368861/500000)⟩⟩, ⟨.polynomial 41, [47, 65, 3], ⟨37, false, (117049/250000)⟩⟩]
def state72 : List Endpoint := [⟨37, false, (117049/250000)⟩, ⟨34, true, (368861/500000)⟩, ⟨478, true, (22117/125000)⟩, ⟨378, true, (4683/31250)⟩, ⟨347, true, (53441/200000)⟩, ⟨579, true, (19827/125000)⟩, ⟨156, false, (564941/1000000)⟩, ⟨468, true, (88913/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 69, [27, 33, 34], ⟨35, true, (151657/200000)⟩⟩, ⟨.polynomial 42, [18, 37, 58], ⟨37, true, (379089/1000000)⟩⟩, ⟨.polynomial 43, [14, 34, 59], ⟨237, true, (391/1000)⟩⟩, ⟨.polynomial 44, [7, 27, 34], ⟨134, true, (384487/500000)⟩⟩, ⟨.polynomial 44, [48, 8, 28], ⟨147, false, (61631/250000)⟩⟩, ⟨.polynomial 61, [39, 29, 24], ⟨135, true, (387099/500000)⟩⟩, ⟨.polynomial 70, [64, 15, 35], ⟨138, true, (336951/1000000)⟩⟩, ⟨.polynomial 47, [58, 12, 56], ⟨569, true, (43077/125000)⟩⟩]
def state73 : List Endpoint := [⟨569, true, (43077/125000)⟩, ⟨138, true, (336951/1000000)⟩, ⟨135, true, (387099/500000)⟩, ⟨147, false, (61631/250000)⟩, ⟨134, true, (384487/500000)⟩, ⟨237, true, (391/1000)⟩, ⟨37, true, (379089/1000000)⟩, ⟨35, true, (151657/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 48, [7, 66, 47, 18, 51], ⟨36, true, (7677/62500)⟩⟩, ⟨.polynomial 6, [30, 66, 6, 67, 29], ⟨236, true, (185139/1000000)⟩⟩, ⟨.polynomial 7, [6, 67, 14, 68, 30], ⟨346, true, (27341/125000)⟩⟩, ⟨.polynomial 8, [5, 68, 45, 69, 31], ⟨356, true, (207817/1000000)⟩⟩, ⟨.polynomial 71, [70, 15, 5, 69, 32], ⟨368, true, (2569/25000)⟩⟩, ⟨.polynomial 62, [81, 7, 51, 34, 59], ⟨13, true, (177491/1000000)⟩⟩, ⟨.polynomial 9, [82, 51, 79, 77, 59], ⟨14, true, (81307/500000)⟩⟩, ⟨.polynomial 9, [83, 52, 80, 78, 41], ⟨129, true, (157181/1000000)⟩⟩]
def state74 : List Endpoint := [⟨129, true, (157181/1000000)⟩, ⟨14, true, (81307/500000)⟩, ⟨13, true, (177491/1000000)⟩, ⟨368, true, (2569/25000)⟩, ⟨356, true, (207817/1000000)⟩, ⟨346, true, (27341/125000)⟩, ⟨236, true, (185139/1000000)⟩, ⟨36, true, (7677/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨129, true, (157181/1000000)⟩, ⟨14, true, (81307/500000)⟩, ⟨13, true, (177491/1000000)⟩, ⟨368, true, (2569/25000)⟩, ⟨356, true, (207817/1000000)⟩, ⟨346, true, (27341/125000)⟩, ⟨236, true, (185139/1000000)⟩, ⟨36, true, (7677/62500)⟩, ⟨569, true, (43077/125000)⟩, ⟨135, true, (387099/500000)⟩, ⟨147, false, (61631/250000)⟩, ⟨134, true, (384487/500000)⟩, ⟨237, true, (391/1000)⟩, ⟨37, true, (379089/1000000)⟩, ⟨37, false, (117049/250000)⟩, ⟨34, true, (368861/500000)⟩, ⟨478, true, (22117/125000)⟩, ⟨378, true, (4683/31250)⟩, ⟨347, true, (53441/200000)⟩, ⟨56, false, (525749/1000000)⟩, ⟨46, false, (60247/125000)⟩, ⟨357, false, (30373/100000)⟩, ⟨157, true, (207893/1000000)⟩, ⟨123, true, (486059/1000000)⟩, ⟨137, true, (356009/1000000)⟩, ⟨24, true, (429219/1000000)⟩, ⟨467, true, (60779/500000)⟩, ⟨57, true, (21309/125000)⟩, ⟨139, false, (9225965609/15625000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨134, false, (108717241197/125000000000)⟩, ⟨125, false, (81138710987/100000000000)⟩, ⟨35, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (2144998621/12500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 29, 30, 32, 35, 37, 40, 44, 46, 49, 58, 59, 60, 62, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 10, [2, 36, 46, 9, 28], ⟨15, true, (74947/500000)⟩⟩, ⟨.polynomial 63, [24, 37, 1, 10, 32], ⟨139, true, (25711/125000)⟩⟩, ⟨.polynomial 64, [13, 38, 0, 40, 31], ⟨149, true, (56653/500000)⟩⟩, ⟨.polynomial 52, [17, 13, 50, 27, 21], ⟨17, false, (308051/1000000)⟩⟩, ⟨.polynomial 12, [17, 39, 31, 43, 25], ⟨67, true, (168271/1000000)⟩⟩, ⟨.polynomial 13, [29, 40, 44, 27, 26], ⟨167, true, (86331/500000)⟩⟩, ⟨.polynomial 15, [10, 53, 41, 21, 45, 54, 26], ⟨357, true, (107779/500000)⟩⟩, ⟨.polynomial 21, [32, 31, 50, 9, 54, 30, 37], ⟨27, true, (61661/250000)⟩⟩]
def state75 : List Endpoint := [⟨27, true, (61661/250000)⟩, ⟨357, true, (107779/500000)⟩, ⟨167, true, (86331/500000)⟩, ⟨67, true, (168271/1000000)⟩, ⟨17, false, (308051/1000000)⟩, ⟨149, true, (56653/500000)⟩, ⟨139, true, (25711/125000)⟩, ⟨15, true, (74947/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 22, [56, 32, 45, 10, 55, 17, 38], ⟨57, true, (172003/1000000)⟩⟩, ⟨.polynomial 53, [53, 33, 35, 32, 52, 49, 39], ⟨267, true, (23189/200000)⟩⟩, ⟨.polynomial 54, [19, 57, 9, 28, 12, 47, 42], ⟨147, true, (37043/250000)⟩⟩, ⟨.polynomial 73, [26, 46, 53, 6, 59, 50, 43], ⟨467, true, (6157/50000)⟩⟩, ⟨.polynomial 56, [27, 46, 13, 29, 14, 28, 42], ⟨78, true, (14301/100000)⟩⟩, ⟨.polynomial 74, [5, 27, 25], ⟨23, true, (21181/125000)⟩⟩, ⟨.polynomial 25, [6, 61, 57], ⟨24, true, (108161/250000)⟩⟩, ⟨.polynomial 26, [28, 62, 33], ⟨34, true, (369647/500000)⟩⟩]
def state76 : List Endpoint := [⟨34, true, (369647/500000)⟩, ⟨24, true, (108161/250000)⟩, ⟨23, true, (21181/125000)⟩, ⟨78, true, (14301/100000)⟩, ⟨467, true, (6157/50000)⟩, ⟨147, true, (37043/250000)⟩, ⟨267, true, (23189/200000)⟩, ⟨57, true, (172003/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 28, [23, 11, 55], ⟨37, true, (384103/1000000)⟩⟩, ⟨.polynomial 57, [24, 62, 20], ⟨38, true, (4978/15625)⟩⟩, ⟨.polynomial 58, [65, 14, 28], ⟨14, false, (18463/40000)⟩⟩, ⟨.polynomial 75, [66, 14, 7], ⟨46, true, (384411/1000000)⟩⟩, ⟨.polynomial 29, [67, 7, 36], ⟨48, true, (206473/500000)⟩⟩, ⟨.polynomial 30, [12, 16, 56], ⟨56, true, (216637/500000)⟩⟩, ⟨.polynomial 31, [28, 66, 27], ⟨234, true, (496867/1000000)⟩⟩, ⟨.polynomial 32, [29, 13, 62], ⟨237, true, (98521/250000)⟩⟩]
def state77 : List Endpoint := [⟨237, true, (98521/250000)⟩, ⟨234, true, (496867/1000000)⟩, ⟨56, true, (216637/500000)⟩, ⟨48, true, (206473/500000)⟩, ⟨46, true, (384411/1000000)⟩, ⟨14, false, (18463/40000)⟩, ⟨38, true, (4978/15625)⟩, ⟨37, true, (384103/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 65, [42, 48, 13], ⟨134, true, (385693/500000)⟩⟩, ⟨.polynomial 59, [18, 49, 47], ⟨135, true, (38973/50000)⟩⟩, ⟨.polynomial 34, [66, 65, 20], ⟨137, true, (179331/500000)⟩⟩, ⟨.polynomial 36, [16, 43, 61], ⟨148, true, (104527/250000)⟩⟩, ⟨.polynomial 37, [50, 63, 22], ⟨156, true, (94711/200000)⟩⟩, ⟨.polynomial 39, [6], ⟨123, true, (496867/1000000)⟩⟩, ⟨.polynomial 76, [4], ⟨345, false, (11027/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,1, false⟩, [64, 49, 78, 14, 33, 61], ⟨137, false, (108577/250000)⟩⟩]
def state78 : List Endpoint := [⟨137, false, (108577/250000)⟩, ⟨345, false, (11027/50000)⟩, ⟨123, true, (496867/1000000)⟩, ⟨156, true, (94711/200000)⟩, ⟨148, true, (104527/250000)⟩, ⟨137, true, (179331/500000)⟩, ⟨135, true, (38973/50000)⟩, ⟨134, true, (385693/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨137, false, (108577/250000)⟩, ⟨345, false, (11027/50000)⟩, ⟨123, true, (496867/1000000)⟩, ⟨156, true, (94711/200000)⟩, ⟨148, true, (104527/250000)⟩, ⟨137, true, (179331/500000)⟩, ⟨135, true, (38973/50000)⟩, ⟨134, true, (385693/500000)⟩, ⟨237, true, (98521/250000)⟩, ⟨234, true, (496867/1000000)⟩, ⟨56, true, (216637/500000)⟩, ⟨48, true, (206473/500000)⟩, ⟨46, true, (384411/1000000)⟩, ⟨14, false, (18463/40000)⟩, ⟨38, true, (4978/15625)⟩, ⟨37, true, (384103/1000000)⟩, ⟨34, true, (369647/500000)⟩, ⟨24, true, (108161/250000)⟩, ⟨23, true, (21181/125000)⟩, ⟨467, true, (6157/50000)⟩, ⟨267, true, (23189/200000)⟩, ⟨57, true, (172003/1000000)⟩, ⟨357, true, (107779/500000)⟩, ⟨167, true, (86331/500000)⟩, ⟨67, true, (168271/1000000)⟩, ⟨149, true, (56653/500000)⟩, ⟨15, true, (74947/500000)⟩, ⟨346, true, (27341/125000)⟩, ⟨569, true, (43077/125000)⟩, ⟨347, true, (53441/200000)⟩, ⟨56, false, (525749/1000000)⟩, ⟨135, false, (54227/62500)⟩, ⟨34, false, (10355001379/12500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨145, true, (16282758803/125000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8273/62500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 29, 31, 37, 40, 50, 51, 61, 65, 66, 67, 68, 70, 71, 72, 73, 74, 76, 78, 79, 81] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [32, 29, 43, 15, 26, 6, 36], ⟨157, true, (52369/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [31, 35, 25, 22, 17, 41, 28], ⟨347, true, (13399/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [33, 1, 7, 24, 33], ⟨157, false, (73353/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [3, 26, 40, 41, 5, 11], ⟨236, true, (95391/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [4, 27, 41, 42, 11, 2], ⟨346, true, (222563/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [5, 28, 42, 43, 36, 2], ⟨156, false, (558883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [0, 29, 40, 5, 46, 13, 1], ⟨347, true, (68127/250000)⟩⟩]
def state79 : List Endpoint := [⟨347, true, (68127/250000)⟩, ⟨156, false, (558883/1000000)⟩, ⟨346, true, (222563/1000000)⟩, ⟨236, true, (95391/500000)⟩, ⟨157, false, (73353/250000)⟩, ⟨347, true, (13399/50000)⟩, ⟨157, true, (52369/250000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-21181/125000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-4978/15625),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-369647/500000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-206473/500000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[0]), ((18463/40000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-496867/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [((-38973/50000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-104527/250000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-95391/500000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-43077/125000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-222563/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-94711/200000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-98521/250000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-179331/500000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-68127/250000),[])]
def factor20 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-23189/200000),[])]
def factor21 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-216637/500000),[])]
def factor24 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-384411/1000000),[])]
def factor25 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor34 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-108161/250000),[])]
def factor35 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-56653/500000),[])]
def factor36 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-6157/50000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (21181/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((21181/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (4978/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((4978/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (369647/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((369647/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (206473/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((206473/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, false, (18463/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((18463/40000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (496867/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((496867/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (11027/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((11027/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (104527/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((104527/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (95391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((95391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (43077/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((43077/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (222563/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((222563/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (94711/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((94711/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (98521/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((98521/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (179331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((179331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (68127/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((68127/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (23189/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((23189/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (216637/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((216637/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (384411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((384411/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨24, true, (108161/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((108161/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (56653/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((56653/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (6157/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((6157/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((39591/100000),(502587/1000000)), ((198829/1000000),(9123/40000)), ((405491/500000),(210057/250000)), ((156439/200000),(423283/500000)), ((772769/1000000),(423283/500000)), ((772769/1000000),(107053/125000)), ((564061/1000000),(595071/1000000)), ((148723/500000),(83691/250000)), ((299753/500000),(155573/250000)), ((124411/200000),(643767/1000000)), ((962541/1000000),1), ((33061/125000),(25781/62500)), ((198829/1000000),(22253/62500)), ((935993/1000000),1)]

def box0 : Box := [((250769/1000000),(571247/1000000)), ((143721/1000000),(147481/500000)), ((89043/125000),(54227/62500)), ((764931/1000000),(54227/62500)), ((89043/125000),(54227/62500)), ((89043/125000),(874953/1000000)), ((40129/100000),(69231/100000)), ((84529/500000),(109421/250000)), ((93461/200000),(345973/500000)), ((115287/250000),(136939/200000)), ((174629/200000),1), ((43313/200000),(227343/500000)), ((74497/500000),(59817/125000)), ((858917/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(227869/1000000)⟩, ⟨1,1,true,(143721/1000000)⟩, ⟨2,11,true,(43313/200000)⟩, ⟨3,3,true,(764931/1000000)⟩, ⟨4,11,false,(227343/500000)⟩, ⟨5,0,true,(250769/1000000)⟩, ⟨6,12,true,(74497/500000)⟩, ⟨7,1,false,(147481/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((250769/1000000),(571247/1000000)), ((143721/1000000),(147481/500000)), ((716391/1000000),(428579/500000)), ((764931/1000000),(54227/62500)), ((377791/500000),(54227/62500)), ((89043/125000),(870589/1000000)), ((40129/100000),(69231/100000)), ((66853/250000),(109421/250000)), ((93461/200000),(345973/500000)), ((115287/250000),(136939/200000)), ((894369/1000000),1), ((43313/200000),(225149/500000)), ((74497/500000),(59817/125000)), ((868929/1000000),1)]
def cutGroup1 : List Cut := [⟨7,2,true,(716391/1000000)⟩, ⟨8,2,false,(428579/500000)⟩, ⟨8,10,true,(894369/1000000)⟩, ⟨9,4,true,(377791/500000)⟩, ⟨10,11,false,(225149/500000)⟩, ⟨11,5,false,(870589/1000000)⟩, ⟨11,13,true,(868929/1000000)⟩, ⟨12,7,true,(66853/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((250769/1000000),(571247/1000000)), ((143721/1000000),(281597/1000000)), ((359641/500000),(428579/500000)), ((764931/1000000),(54227/62500)), ((377791/500000),(54227/62500)), ((89043/125000),(870589/1000000)), ((16271/40000),(672699/1000000)), ((66853/250000),(106281/250000)), ((531413/1000000),(345973/500000)), ((552373/1000000),(136939/200000)), ((894369/1000000),1), ((43313/200000),(225149/500000)), ((74497/500000),(397223/1000000)), ((868929/1000000),1)]
def cutGroup2 : List Cut := [⟨13,12,false,(397223/1000000)⟩, ⟨14,6,true,(16271/40000)⟩, ⟨15,6,false,(672699/1000000)⟩, ⟨16,7,false,(106281/250000)⟩, ⟨17,1,false,(281597/1000000)⟩, ⟨17,2,true,(359641/500000)⟩, ⟨17,9,true,(552373/1000000)⟩, ⟨18,8,true,(531413/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((263649/1000000),(571247/1000000)), ((143721/1000000),(281597/1000000)), ((359641/500000),(428579/500000)), ((764931/1000000),(54227/62500)), ((377791/500000),(54227/62500)), ((89043/125000),(870589/1000000)), ((232237/500000),(64269/100000)), ((66853/250000),(9433/25000)), ((531413/1000000),(643871/1000000)), ((552373/1000000),(669081/1000000)), ((894369/1000000),1), ((43313/200000),(225149/500000)), ((74497/500000),(397223/1000000)), ((868929/1000000),1)]
def cutGroup3 : List Cut := [⟨19,8,false,(3279/5000)⟩, ⟨20,6,true,(232237/500000)⟩, ⟨21,6,false,(64269/100000)⟩, ⟨22,8,false,(643871/1000000)⟩, ⟨23,7,false,(389467/1000000)⟩, ⟨24,0,true,(263649/1000000)⟩, ⟨24,7,false,(9433/25000)⟩, ⟨25,9,false,(669081/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((263649/1000000),(33651/62500)), ((9607/62500),(281597/1000000)), ((377791/500000),(428579/500000)), ((764931/1000000),(54227/62500)), ((377791/500000),(428579/500000)), ((764931/1000000),(34747/40000)), ((257411/500000),(64269/100000)), ((66853/250000),(9433/25000)), ((531413/1000000),(643871/1000000)), ((552373/1000000),(669081/1000000)), ((894369/1000000),1), ((43313/200000),(225149/500000)), ((9607/62500),(397223/1000000)), ((868929/1000000),1)]
def cutGroup4 : List Cut := [⟨26,6,true,(257411/500000)⟩, ⟨27,5,true,(764931/1000000)⟩, ⟨28,2,true,(377791/500000)⟩, ⟨28,4,false,(428579/500000)⟩, ⟨29,5,false,(34747/40000)⟩, ⟨30,12,true,(9607/62500)⟩, ⟨31,0,false,(33651/62500)⟩, ⟨31,1,true,(9607/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66561/250000),(33651/62500)), ((77187/500000),(281597/1000000)), ((764931/1000000),(428579/500000)), ((772769/1000000),(428579/500000)), ((764931/1000000),(428579/500000)), ((764931/1000000),(34747/40000)), ((257411/500000),(64269/100000)), ((66853/250000),(9433/25000)), ((531413/1000000),(643871/1000000)), ((552373/1000000),(669081/1000000)), ((894369/1000000),1), ((125519/500000),(111053/250000)), ((9607/62500),(397223/1000000)), ((868929/1000000),1)]
def cutGroup5 : List Cut := [⟨32,3,false,(428579/500000)⟩, ⟨32,4,true,(764931/1000000)⟩, ⟨33,2,true,(764931/1000000)⟩, ⟨34,0,true,(66561/250000)⟩, ⟨1,1,true,(77187/500000)⟩, ⟨2,11,true,(125519/500000)⟩, ⟨3,3,true,(772769/1000000)⟩, ⟨4,11,false,(111053/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((75839/250000),(33651/62500)), ((77187/500000),(277491/1000000)), ((764931/1000000),(423283/500000)), ((772769/1000000),(428579/500000)), ((764931/1000000),(428579/500000)), ((764931/1000000),(432867/500000)), ((257411/500000),(64269/100000)), ((66853/250000),(9433/25000)), ((531413/1000000),(643871/1000000)), ((552373/1000000),(669081/1000000)), ((471137/500000),1), ((125519/500000),(87943/200000)), ((41127/250000),(397223/1000000)), ((439763/500000),1)]
def cutGroup6 : List Cut := [⟨5,0,true,(75839/250000)⟩, ⟨6,12,true,(41127/250000)⟩, ⟨7,1,false,(277491/1000000)⟩, ⟨8,2,false,(423283/500000)⟩, ⟨8,10,true,(471137/500000)⟩, ⟨10,11,false,(87943/200000)⟩, ⟨35,13,true,(439763/500000)⟩, ⟨11,5,false,(432867/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((75839/250000),(33651/62500)), ((77187/500000),(128787/500000)), ((764931/1000000),(423283/500000)), ((772769/1000000),(428579/500000)), ((764931/1000000),(428579/500000)), ((764931/1000000),(432867/500000)), ((257411/500000),(78009/125000)), ((13781/50000),(9433/25000)), ((564731/1000000),(643871/1000000)), ((589941/1000000),(669081/1000000)), ((471137/500000),1), ((125519/500000),(87943/200000)), ((41127/250000),(381419/1000000)), ((57409/62500),1)]
def cutGroup7 : List Cut := [⟨11,13,true,(57409/62500)⟩, ⟨12,7,true,(13781/50000)⟩, ⟨13,12,false,(381419/1000000)⟩, ⟨17,1,false,(128787/500000)⟩, ⟨17,9,true,(569327/1000000)⟩, ⟨18,8,true,(564731/1000000)⟩, ⟨18,9,true,(589941/1000000)⟩, ⟨21,6,false,(78009/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((39591/100000),(33651/62500)), ((77187/500000),(128787/500000)), ((764931/1000000),(423283/500000)), ((772769/1000000),(428579/500000)), ((764931/1000000),(428579/500000)), ((764931/1000000),(432867/500000)), ((534783/1000000),(78009/125000)), ((13781/50000),(352923/1000000)), ((564731/1000000),(155573/250000)), ((589941/1000000),(643767/1000000)), ((471137/500000),1), ((125519/500000),(216009/500000)), ((41127/250000),(381419/1000000)), ((57409/62500),1)]
def cutGroup8 : List Cut := [⟨22,8,false,(155573/250000)⟩, ⟨23,7,false,(73801/200000)⟩, ⟨24,0,true,(332783/1000000)⟩, ⟨24,7,false,(352923/1000000)⟩, ⟨25,0,true,(39591/100000)⟩, ⟨25,9,false,(643767/1000000)⟩, ⟨26,6,true,(534783/1000000)⟩, ⟨36,11,false,(216009/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((39591/100000),(502587/1000000)), ((198829/1000000),(128787/500000)), ((764931/1000000),(423283/500000)), ((772769/1000000),(423283/500000)), ((772769/1000000),(423283/500000)), ((772769/1000000),(26989/31250)), ((534783/1000000),(78009/125000)), ((13781/50000),(352923/1000000)), ((564731/1000000),(155573/250000)), ((589941/1000000),(643767/1000000)), ((471137/500000),1), ((125519/500000),(216009/500000)), ((198829/1000000),(381419/1000000)), ((57409/62500),1)]
def cutGroup9 : List Cut := [⟨27,5,true,(772769/1000000)⟩, ⟨28,4,false,(423283/500000)⟩, ⟨29,5,false,(26989/31250)⟩, ⟨30,12,true,(198829/1000000)⟩, ⟨31,0,false,(502587/1000000)⟩, ⟨31,1,true,(198829/1000000)⟩, ⟨32,3,false,(423283/500000)⟩, ⟨32,4,true,(772769/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((39591/100000),(502587/1000000)), ((198829/1000000),(128787/500000)), ((785749/1000000),(210057/250000)), ((156439/200000),(423283/500000)), ((772769/1000000),(423283/500000)), ((772769/1000000),(107053/125000)), ((534783/1000000),(78009/125000)), ((13781/50000),(352923/1000000)), ((564731/1000000),(155573/250000)), ((589941/1000000),(643767/1000000)), ((962541/1000000),1), ((33061/125000),(25781/62500)), ((198829/1000000),(381419/1000000)), ((57409/62500),1)]
def cutGroup10 : List Cut := [⟨33,2,true,(772769/1000000)⟩, ⟨2,11,true,(33061/125000)⟩, ⟨3,3,true,(156439/200000)⟩, ⟨7,2,true,(785749/1000000)⟩, ⟨8,2,false,(210057/250000)⟩, ⟨8,10,true,(962541/1000000)⟩, ⟨8,11,false,(25781/62500)⟩, ⟨11,5,false,(107053/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((39591/100000),(502587/1000000)), ((198829/1000000),(9123/40000)), ((405491/500000),(210057/250000)), ((156439/200000),(423283/500000)), ((772769/1000000),(423283/500000)), ((772769/1000000),(107053/125000)), ((136811/250000),(78009/125000)), ((148723/500000),(352923/1000000)), ((299753/500000),(155573/250000)), ((614413/1000000),(643767/1000000)), ((962541/1000000),1), ((33061/125000),(25781/62500)), ((198829/1000000),(22253/62500)), ((935993/1000000),1)]
def cutGroup11 : List Cut := [⟨11,13,true,(935993/1000000)⟩, ⟨12,7,true,(148723/500000)⟩, ⟨13,12,false,(22253/62500)⟩, ⟨14,6,true,(136811/250000)⟩, ⟨17,1,false,(9123/40000)⟩, ⟨17,2,true,(405491/500000)⟩, ⟨17,9,true,(614413/1000000)⟩, ⟨18,8,true,(299753/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨18,9,true,(124411/200000)⟩, ⟨20,6,true,(564061/1000000)⟩, ⟨21,6,false,(595071/1000000)⟩, ⟨37,7,false,(83691/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor22.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor22 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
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
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact coordinate_false p hbox hs hstate79


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hbox := BoundsRppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmmpm
