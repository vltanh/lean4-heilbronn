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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmm

/-! The scalar contradiction of the BC/FS route Rpmmmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmmpp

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

def facts : List SFact := [Bracket.fact (3,7,9) true, Bracket.fact (7,8,1) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,4) false, Bracket.fact (7,0,4) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (2,6,8) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (3,6,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-235335265021/6902500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((284651559993/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((130678163/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((7274638426979/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((41824571879/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (6,0,4) false) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central false, .hull 2, .hull 4, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht5 (by rfl)
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,8,5) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht17
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb17 = some (Bracket.fact (3,7,9) true))
  let tb18 := (Bracket.fact (3,7,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨179, false, (355394835293/862812500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (65510259/125500000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨359, true, (347/500)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (10537613961/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (355394835293/862812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((355394835293/862812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52463386039/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52463386039/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (26224608419/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((26224608419/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (65510259/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((65510259/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10537613961/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10537613961/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,5,7⟩
def clause : Clause := [[(-1,[234, 257]), (1,[235, 247]), (-1,[237, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (-1,[257, 137]), (1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 3 6 7 9
def clause : Clause := [[(-1,[367, 249]), (1,[679, 234]), (-1,[379, 246]), (-1,[369, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 4 5 8
def clause : Clause := [[(-1,[45, 268]), (-1,[458, 26]), (-1,[58, 246]), (1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,6,7,9)
def clause : Clause := [[(-1,[367]), (1,[379]), (-1,[369]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (3,2,0,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (9,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(1,[236, 379]), (-1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(1,[36, 569]), (-1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(-1,[367, 259]), (1,[679, 235]), (-1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 9 2 5 6 7
def clause : Clause := [[(-1,[256, 379]), (-1,[567, 239]), (1,[267, 359]), (-1,[257, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (1,[79]), (-1,[59]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C104

namespace C105
def rel : Relation := Relation.supportPent (3,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C105

namespace C106
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(-1,[146, 179]), (-1,[147, 169]), (1,[149, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.supportPent (9,1,0,7,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(1,[14, 167]), (-1,[16, 147]), (-1,[17, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(1,[37, 579]), (-1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨9,0,2,5,1⟩
def clause : Clause := [[(-1,[29, 159]), (1,[59, 129]), (-1,[19, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [[(-1,[357, 129]), (-1,[579, 123]), (-1,[379, 125]), (1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(-1,[14, 567]), (-1,[147, 56]), (-1,[17, 456]), (1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(-1,[125]), (1,[126]), (-1,[256]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(1,[356, 679]), (-1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (-1,[17, 379]), (1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,3,5,6,9⟩
def clause : Clause := [[(1,[357, 679]), (-1,[367, 579]), (-1,[379, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 0 9 2 3 1 7
def clause : Clause := [[(-1,[123, 79]), (-1,[137, 29]), (1,[127, 39]), (-1,[237, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(1,[37, 259]), (-1,[379, 25]), (-1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 5 6 0 3 1 9
def clause : Clause := [[(-1,[13, 569]), (-1,[139, 56]), (-1,[19, 356]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C54.terms (by
      have h := p.upper_area.1
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,7,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 67, 53], ⟨27, false, (63/125)⟩⟩, ⟨.polynomial 1, [20, 68, 44], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [8, 38, 26], ⟨356, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [9, 47, 39], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [10, 38, 27], ⟨357, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [11, 48, 28], ⟨379, false, (566989/1000000)⟩⟩, ⟨.polynomial 4, [84, 75, 82, 79, 27], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [80, 70, 79, 75, 23], ⟨36, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨36, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨379, false, (566989/1000000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨356, false, (380989/1000000)⟩, ⟨37, false, (138099/200000)⟩, ⟨27, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [70, 61, 67, 65, 21], ⟨247, true, (6027/62500)⟩⟩, ⟨.polynomial 7, [87, 54, 2, 70, 28], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 8, [88, 52, 83, 68, 23], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 9, [84, 50, 4, 52, 18], ⟨39, true, (19703/125000)⟩⟩, ⟨.polynomial 10, [85, 50, 4, 55, 10], ⟨356, true, (6711/62500)⟩⟩, ⟨.polynomial 11, [86, 49, 1, 0, 19], ⟨36, true, (108191/1000000)⟩⟩, ⟨.polynomial 12, [75, 53, 4, 55, 21], ⟨239, true, (57321/500000)⟩⟩, ⟨.polynomial 13, [60, 51, 2, 54, 21], ⟨136, true, (3093/31250)⟩⟩]
def state1 : List Endpoint := [⟨136, true, (3093/31250)⟩, ⟨239, true, (57321/500000)⟩, ⟨36, true, (108191/1000000)⟩, ⟨356, true, (6711/62500)⟩, ⟨39, true, (19703/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (107401/1000000)⟩, ⟨247, true, (6027/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [59, 52, 57, 54, 10], ⟨356, true, (129087/1000000)⟩⟩, ⟨.polynomial 15, [90, 70, 84, 78, 38], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 16, [85, 70, 84, 71, 39], ⟨578, true, (131143/1000000)⟩⟩, ⟨.polynomial 17, [92, 45, 88, 60, 26], ⟨59, true, (147273/1000000)⟩⟩, ⟨.polynomial 18, [87, 61, 0, 2, 39], ⟨579, true, (95671/1000000)⟩⟩, ⟨.polynomial 19, [4, 0, 62, 46, 17], ⟨357, true, (67807/500000)⟩⟩, ⟨.polynomial 20, [15, 48, 86, 67, 27], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 21, [9, 48, 91, 61, 20], ⟨67, true, (94513/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (94513/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67807/500000)⟩, ⟨579, true, (95671/1000000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨578, true, (131143/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨356, true, (129087/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [83, 51, 77, 64, 19], ⟨127, true, (8513/62500)⟩⟩, ⟨.polynomial 23, [14, 55, 91, 71, 42], ⟨358, true, (97719/1000000)⟩⟩, ⟨.polynomial 24, [14, 52, 90, 67, 41], ⟨139, true, (120003/1000000)⟩⟩, ⟨.polynomial 25, [53, 89, 0, 84, 68, 83, 34], ⟨249, true, (388553/1000000)⟩⟩, ⟨.polynomial 26, [12, 19, 66, 84, 68, 83, 42], ⟨167, true, (113581/1000000)⟩⟩, ⟨.polynomial 27, [67, 1, 63, 84, 65, 20, 43], ⟨679, true, (53827/500000)⟩⟩, ⟨.polynomial 28, [103, 81, 71, 106, 10, 20, 40], ⟨39, true, (34801/200000)⟩⟩, ⟨.polynomial 29, [102, 81, 61, 106, 97, 86, 48], ⟨256, true, (131659/1000000)⟩⟩]
def state3 : List Endpoint := [⟨256, true, (131659/1000000)⟩, ⟨39, true, (34801/200000)⟩, ⟨679, true, (53827/500000)⟩, ⟨167, true, (113581/1000000)⟩, ⟨249, true, (388553/1000000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨127, true, (8513/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [81, 7, 65, 91, 80, 85, 39], ⟨247, true, (30607/200000)⟩⟩, ⟨.polynomial 31, [101, 68, 96, 11, 99, 71, 31], ⟨568, true, (74657/500000)⟩⟩, ⟨.polynomial 32, [111, 68, 87, 3, 101, 19, 40], ⟨27, true, (69513/500000)⟩⟩, ⟨.polynomial 33, [113, 67, 108, 90, 112, 82, 48], ⟨46, true, (131659/1000000)⟩⟩, ⟨.polynomial 34, [106, 17, 65, 102, 101, 66, 38], ⟨47, true, (25433/250000)⟩⟩, ⟨.polynomial 35, [2, 104, 90], ⟨25, true, (162513/500000)⟩⟩, ⟨.polynomial 36, [24, 14, 76], ⟨37, true, (36963/125000)⟩⟩, ⟨.polynomial 37, [2, 106, 70], ⟨45, true, (71933/250000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (71933/250000)⟩, ⟨37, true, (36963/125000)⟩, ⟨25, true, (162513/500000)⟩, ⟨47, true, (25433/250000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨27, true, (69513/500000)⟩, ⟨568, true, (74657/500000)⟩, ⟨247, true, (30607/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨45, true, (71933/250000)⟩, ⟨37, true, (36963/125000)⟩, ⟨25, true, (162513/500000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨27, true, (69513/500000)⟩, ⟨568, true, (74657/500000)⟩, ⟨247, true, (30607/200000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨679, true, (53827/500000)⟩, ⟨167, true, (113581/1000000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨127, true, (8513/62500)⟩, ⟨67, true, (94513/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67807/500000)⟩, ⟨579, true, (95671/1000000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨136, true, (3093/31250)⟩, ⟨36, true, (108191/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨27, false, (63/125)⟩, ⟨179, false, (355394835293/862812500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨29, false, (65510259/125500000)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 73, 76, 77, 78, 81, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 106, 107, 113, 114, 116, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [3, 71, 47], ⟨48, true, (317659/1000000)⟩⟩, ⟨.polynomial 39, [75, 14, 45], ⟨56, true, (280513/1000000)⟩⟩, ⟨.polynomial 40, [71, 9, 20], ⟨235, true, (176873/500000)⟩⟩, ⟨.polynomial 41, [66, 15, 49], ⟨125, true, (10069/31250)⟩⟩, ⟨.polynomial 42, [11, 65, 9], ⟨258, true, (373973/1000000)⟩⟩, ⟨.polynomial 43, [34, 60, 29], ⟨139, false, (615901/1000000)⟩⟩, ⟨.polynomial 44, [24, 34, 58], ⟨569, false, (265451/500000)⟩⟩, ⟨.polynomial 45, [22, 35, 23], ⟨379, false, (65213/125000)⟩⟩]
def state5 : List Endpoint := [⟨379, false, (65213/125000)⟩, ⟨569, false, (265451/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨258, true, (373973/1000000)⟩, ⟨125, true, (10069/31250)⟩, ⟨235, true, (176873/500000)⟩, ⟨56, true, (280513/1000000)⟩, ⟨48, true, (317659/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [27, 62, 17], ⟨137, true, (305557/1000000)⟩⟩, ⟨.polynomial 47, [63, 61, 17], ⟨379, true, (146827/500000)⟩⟩, ⟨.polynomial 48, [54, 26, 18], ⟨569, true, (11853/40000)⟩⟩, ⟨.polynomial 49, [79, 3], ⟨239, true, (136717/1000000)⟩⟩, ⟨.polynomial 50, [87, 40], ⟨39, true, (7327/40000)⟩⟩, ⟨.polynomial 51, [68, 39], ⟨349, true, (183719/500000)⟩⟩, ⟨.polynomial 52, [84], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 53, [29], ⟨13, true, (21567/200000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (21567/200000)⟩, ⟨123, true, (279/1000)⟩, ⟨349, true, (183719/500000)⟩, ⟨39, true, (7327/40000)⟩, ⟨239, true, (136717/1000000)⟩, ⟨569, true, (11853/40000)⟩, ⟨379, true, (146827/500000)⟩, ⟨137, true, (305557/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [67], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [59, 80, 91, 21, 95, 57], ⟨37, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,9, false⟩, [60, 81, 92, 22, 59, 55], ⟨79, false, (138109/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,1, false⟩, [61, 82, 93, 23, 96, 51], ⟨127, false, (595727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 83, 94, 24, 95, 17], ⟨357, true, (141217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [63, 84, 95, 25, 5, 6, 50], ⟨137, false, (147021/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,9, false⟩, [64, 85, 96, 26, 9, 10, 50], ⟨379, false, (506893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 86, 97, 27, 22, 87, 72], ⟨478, true, (148349/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (148349/1000000)⟩, ⟨379, false, (506893/1000000)⟩, ⟨137, false, (147021/250000)⟩, ⟨357, true, (141217/1000000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨79, false, (138109/250000)⟩, ⟨37, false, (627687/1000000)⟩, ⟨134, false, (721/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [66, 87, 98, 28, 97, 19], ⟨578, true, (17993/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [65, 4, 99, 26, 42, 80], ⟨579, true, (24341/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [8, 80, 39, 46, 25, 83, 2], ⟨468, true, (67913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [9, 81, 40, 47, 100, 38, 2], ⟨568, true, (194033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [66, 0, 99, 26, 106, 25, 95], ⟨236, true, (60333/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [65, 87, 94, 0, 41, 20, 77], ⟨167, true, (1613/12500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [63, 3, 91, 95, 32, 30, 103], ⟨56, true, (176327/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [64, 4, 92, 96, 94, 81, 6], ⟨567, true, (50089/500000)⟩⟩]
def state8 : List Endpoint := [⟨567, true, (50089/500000)⟩, ⟨56, true, (176327/500000)⟩, ⟨167, true, (1613/12500)⟩, ⟨236, true, (60333/500000)⟩, ⟨568, true, (194033/1000000)⟩, ⟨468, true, (67913/500000)⟩, ⟨579, true, (24341/250000)⟩, ⟨578, true, (17993/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 78, 44, 95, 102, 92, 91], ⟨347, true, (174477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [61, 22, 85, 51, 17, 47, 105], ⟨16, true, (10067/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [62, 23, 86, 52, 19, 30, 96], ⟨126, true, (38901/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [63, 24, 87, 53, 91, 45], ⟨136, true, (53143/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [64, 10, 26, 15, 114, 38, 112], ⟨27, true, (91743/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,5, false⟩, [15, 7, 91, 1, 97, 88, 87], ⟨456, true, (129107/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,9, false⟩, [15, 46, 90, 92, 77, 19], ⟨69, false, (628387/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [16, 47, 91, 93, 6, 25], ⟨346, true, (3977/40000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (3977/40000)⟩, ⟨69, false, (628387/1000000)⟩, ⟨456, true, (129107/1000000)⟩, ⟨27, true, (91743/500000)⟩, ⟨136, true, (53143/500000)⟩, ⟨126, true, (38901/200000)⟩, ⟨16, true, (10067/100000)⟩, ⟨347, true, (174477/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨346, true, (3977/40000)⟩, ⟨69, false, (628387/1000000)⟩, ⟨456, true, (129107/1000000)⟩, ⟨27, true, (91743/500000)⟩, ⟨136, true, (53143/500000)⟩, ⟨126, true, (38901/200000)⟩, ⟨16, true, (10067/100000)⟩, ⟨567, true, (50089/500000)⟩, ⟨56, true, (176327/500000)⟩, ⟨167, true, (1613/12500)⟩, ⟨236, true, (60333/500000)⟩, ⟨568, true, (194033/1000000)⟩, ⟨468, true, (67913/500000)⟩, ⟨579, true, (24341/250000)⟩, ⟨478, true, (148349/1000000)⟩, ⟨379, false, (506893/1000000)⟩, ⟨357, true, (141217/1000000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨39, true, (7327/40000)⟩, ⟨379, true, (146827/500000)⟩, ⟨569, false, (265451/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨45, true, (71933/250000)⟩, ⟨46, true, (131659/1000000)⟩, ⟨247, true, (30607/200000)⟩, ⟨256, true, (131659/1000000)⟩, ⟨679, true, (53827/500000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨358, true, (97719/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨38, true, (243/2500)⟩, ⟨27, false, (63/125)⟩, ⟨179, false, (355394835293/862812500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 25, 27, 30, 33, 34, 40, 43, 46, 47, 48, 50, 51, 54, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 102, 103, 105, 106, 107, 111, 112, 113, 114, 115, 117, 118] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [15, 28, 59, 61, 16, 62], ⟨356, true, (153237/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [16, 29, 60, 62, 24, 35], ⟨169, false, (232737/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 56, 57, 59, 27, 10, 8], ⟨67, true, (146391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [40, 57, 58, 60, 71, 30, 8], ⟨267, true, (115647/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,9, false⟩, [26, 32, 17, 11, 51, 5], ⟨79, false, (264829/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [27, 33, 18, 12, 4, 67], ⟨357, true, (9941/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [28, 34, 19, 13, 41, 4], ⟨179, false, (18557/50000)⟩⟩, ⟨.polynomial 0, [10, 81, 74], ⟨25, true, (184743/500000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (184743/500000)⟩, ⟨179, false, (18557/50000)⟩, ⟨357, true, (9941/62500)⟩, ⟨79, false, (264829/500000)⟩, ⟨267, true, (115647/1000000)⟩, ⟨67, true, (146391/1000000)⟩, ⟨169, false, (232737/500000)⟩, ⟨356, true, (153237/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [33, 79, 20], ⟨48, true, (72097/200000)⟩⟩, ⟨.polynomial 56, [19, 77, 9], ⟨234, true, (313091/1000000)⟩⟩, ⟨.polynomial 57, [20, 37, 9], ⟨235, true, (202781/500000)⟩⟩, ⟨.polynomial 58, [21, 7, 72], ⟨237, true, (329313/1000000)⟩⟩, ⟨.polynomial 2, [50, 11, 71], ⟨569, false, (7918/15625)⟩⟩, ⟨.polynomial 3, [51, 7, 26], ⟨379, false, (496569/1000000)⟩⟩, ⟨.polynomial 59, [18, 75, 23], ⟨137, true, (164163/500000)⟩⟩, ⟨.polynomial 60, [92, 88, 7, 47, 65], ⟨28, true, (114611/1000000)⟩⟩]
def state11 : List Endpoint := [⟨28, true, (114611/1000000)⟩, ⟨137, true, (164163/500000)⟩, ⟨379, false, (496569/1000000)⟩, ⟨569, false, (7918/15625)⟩, ⟨237, true, (329313/1000000)⟩, ⟨235, true, (202781/500000)⟩, ⟨234, true, (313091/1000000)⟩, ⟨48, true, (72097/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [92, 89, 0, 47, 67], ⟨18, true, (2229/20000)⟩⟩, ⟨.polynomial 8, [94, 47, 92, 87, 62], ⟨38, true, (97783/1000000)⟩⟩, ⟨.polynomial 11, [93, 77, 38, 17, 56], ⟨36, true, (122991/1000000)⟩⟩, ⟨.polynomial 62, [38, 49, 89, 82, 64], ⟨138, true, (121921/1000000)⟩⟩, ⟨.polynomial 12, [9, 49, 39, 82, 59], ⟨239, true, (69109/250000)⟩⟩, ⟨.polynomial 63, [86, 1, 85, 84, 39], ⟨358, true, (55201/500000)⟩⟩, ⟨.polynomial 13, [85, 81, 21, 51, 60], ⟨136, true, (22027/200000)⟩⟩, ⟨.polynomial 14, [17, 82, 85, 84, 9], ⟨356, true, (39941/250000)⟩⟩]
def state12 : List Endpoint := [⟨356, true, (39941/250000)⟩, ⟨136, true, (22027/200000)⟩, ⟨358, true, (55201/500000)⟩, ⟨239, true, (69109/250000)⟩, ⟨138, true, (121921/1000000)⟩, ⟨36, true, (122991/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨18, true, (2229/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [14, 82, 93, 89, 42], ⟨245, true, (3029/15625)⟩⟩, ⟨.polynomial 65, [56, 19, 99, 88, 75], ⟨157, true, (18641/200000)⟩⟩, ⟨.polynomial 17, [101, 79, 57, 88, 65], ⟨59, true, (159019/1000000)⟩⟩, ⟨.polynomial 18, [101, 89, 0, 21, 77], ⟨579, true, (102493/1000000)⟩⟩, ⟨.polynomial 19, [4, 0, 90, 35, 15], ⟨357, true, (169507/1000000)⟩⟩, ⟨.polynomial 66, [105, 92, 60, 48, 71], ⟨13, true, (56817/500000)⟩⟩, ⟨.polynomial 20, [0, 83, 102, 93, 53], ⟨15, true, (121951/1000000)⟩⟩, ⟨.polynomial 24, [51, 84, 103, 93, 78], ⟨139, true, (123603/1000000)⟩⟩]
def state13 : List Endpoint := [⟨139, true, (123603/1000000)⟩, ⟨15, true, (121951/1000000)⟩, ⟨13, true, (56817/500000)⟩, ⟨357, true, (169507/1000000)⟩, ⟨579, true, (102493/1000000)⟩, ⟨59, true, (159019/1000000)⟩, ⟨157, true, (18641/200000)⟩, ⟨245, true, (3029/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 67, [51, 106, 17, 24, 20, 1, 82], ⟨127, true, (213827/1000000)⟩⟩, ⟨.polynomial 68, [21, 6, 54, 25, 12, 107, 83], ⟨279, true, (106433/500000)⟩⟩, ⟨.polynomial 25, [87, 24, 2, 9, 96, 103, 73], ⟨249, true, (6197/15625)⟩⟩, ⟨.polynomial 26, [12, 61, 96, 104, 20, 103, 81], ⟨167, true, (131607/1000000)⟩⟩, ⟨.polynomial 27, [97, 1, 57, 104, 95, 62, 82], ⟨679, true, (11883/100000)⟩⟩, ⟨.polynomial 28, [112, 103, 99, 113, 10, 56, 79], ⟨39, true, (6509/31250)⟩⟩, ⟨.polynomial 69, [103, 43, 96, 48, 101, 106, 56], ⟨256, true, (21191/125000)⟩⟩, ⟨.polynomial 70, [108, 15, 44, 104, 107, 102, 84], ⟨146, true, (207667/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (207667/1000000)⟩, ⟨256, true, (21191/125000)⟩, ⟨39, true, (6509/31250)⟩, ⟨679, true, (11883/100000)⟩, ⟨167, true, (131607/1000000)⟩, ⟨249, true, (6197/15625)⟩, ⟨279, true, (106433/500000)⟩, ⟨127, true, (213827/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨146, true, (207667/1000000)⟩, ⟨256, true, (21191/125000)⟩, ⟨39, true, (6509/31250)⟩, ⟨679, true, (11883/100000)⟩, ⟨167, true, (131607/1000000)⟩, ⟨279, true, (106433/500000)⟩, ⟨127, true, (213827/1000000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121951/1000000)⟩, ⟨357, true, (169507/1000000)⟩, ⟨579, true, (102493/1000000)⟩, ⟨59, true, (159019/1000000)⟩, ⟨157, true, (18641/200000)⟩, ⟨356, true, (39941/250000)⟩, ⟨136, true, (22027/200000)⟩, ⟨358, true, (55201/500000)⟩, ⟨239, true, (69109/250000)⟩, ⟨36, true, (122991/1000000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨18, true, (2229/20000)⟩, ⟨235, true, (202781/500000)⟩, ⟨48, true, (72097/200000)⟩, ⟨25, true, (184743/500000)⟩, ⟨179, false, (18557/50000)⟩, ⟨79, false, (264829/500000)⟩, ⟨67, true, (146391/1000000)⟩, ⟨456, true, (129107/1000000)⟩, ⟨567, true, (50089/500000)⟩, ⟨56, true, (176327/500000)⟩, ⟨236, true, (60333/500000)⟩, ⟨568, true, (194033/1000000)⟩, ⟨468, true, (67913/500000)⟩, ⟨478, true, (148349/1000000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨379, true, (146827/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨45, true, (71933/250000)⟩, ⟨27, false, (63/125)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 29, 31, 32, 33, 35, 37, 42, 47, 48, 50, 51, 52, 54, 57, 61, 63, 64, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 71, [36, 60, 57, 17, 21, 13, 50], ⟨346, true, (109287/1000000)⟩⟩, ⟨.polynomial 32, [23, 35, 68, 3, 75, 17, 41], ⟨27, true, (203961/1000000)⟩⟩, ⟨.polynomial 33, [79, 28, 77, 70, 24, 1, 49], ⟨46, true, (77643/500000)⟩⟩, ⟨.polynomial 72, [11, 35, 22, 61, 76, 59, 42], ⟨47, true, (277/2500)⟩⟩, ⟨.polynomial 73, [19, 29, 77, 65, 22, 31, 56], ⟨678, true, (103251/1000000)⟩⟩, ⟨.polynomial 74, [82, 35, 25, 76, 27, 65, 57], ⟨268, true, (102823/1000000)⟩⟩, ⟨.polynomial 35, [4, 80, 73], ⟨25, true, (389961/1000000)⟩⟩, ⟨.polynomial 75, [59, 81, 16], ⟨37, false, (153497/250000)⟩⟩]
def state15 : List Endpoint := [⟨37, false, (153497/250000)⟩, ⟨25, true, (389961/1000000)⟩, ⟨268, true, (102823/1000000)⟩, ⟨678, true, (103251/1000000)⟩, ⟨47, true, (277/2500)⟩, ⟨46, true, (77643/500000)⟩, ⟨27, true, (203961/1000000)⟩, ⟨346, true, (109287/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [25, 33, 69], ⟨37, true, (181191/500000)⟩⟩, ⟨.polynomial 37, [5, 83, 67], ⟨45, true, (371/1250)⟩⟩, ⟨.polynomial 38, [7, 81, 41], ⟨48, true, (24007/62500)⟩⟩, ⟨.polynomial 76, [36, 82, 6], ⟨78, true, (171321/500000)⟩⟩, ⟨.polynomial 77, [41, 80, 11], ⟨234, true, (322953/1000000)⟩⟩, ⟨.polynomial 40, [42, 14, 26], ⟨235, true, (224979/500000)⟩⟩, ⟨.polynomial 78, [82, 8, 45], ⟨248, true, (331649/1000000)⟩⟩, ⟨.polynomial 41, [82, 21, 27], ⟨125, true, (12501/31250)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (12501/31250)⟩, ⟨248, true, (331649/1000000)⟩, ⟨235, true, (224979/500000)⟩, ⟨234, true, (322953/1000000)⟩, ⟨78, true, (171321/500000)⟩, ⟨48, true, (24007/62500)⟩, ⟨45, true, (371/1250)⟩, ⟨37, true, (181191/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [17, 10, 46], ⟨258, true, (29149/62500)⟩⟩, ⟨.polynomial 79, [16, 31, 17], ⟨134, true, (427089/1000000)⟩⟩, ⟨.polynomial 44, [31, 58, 77], ⟨569, false, (20009/40000)⟩⟩, ⟨.polynomial 46, [33, 80, 23], ⟨137, true, (167371/500000)⟩⟩, ⟨.polynomial 47, [81, 79, 23], ⟨379, true, (30483/100000)⟩⟩, ⟨.polynomial 80, [79, 77, 33], ⟨145, true, (55841/200000)⟩⟩, ⟨.polynomial 48, [49, 32, 25], ⟨569, true, (321501/1000000)⟩⟩, ⟨.polynomial 81, [16, 65], ⟨29, true, (51463/500000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (51463/500000)⟩, ⟨569, true, (321501/1000000)⟩, ⟨145, true, (55841/200000)⟩, ⟨379, true, (30483/100000)⟩, ⟨137, true, (167371/500000)⟩, ⟨569, false, (20009/40000)⟩, ⟨134, true, (427089/1000000)⟩, ⟨258, true, (29149/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 82, [52, 5], ⟨69, true, (180213/1000000)⟩⟩, ⟨.polynomial 52, [12], ⟨123, true, (322953/1000000)⟩⟩, ⟨.polynomial 54, [4], ⟨134, false, (144159/200000)⟩⟩, ⟨.polynomial 54, [9], ⟨145, false, (572911/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 95, 102, 26, 17, 13, 85], ⟨478, true, (82201/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [82, 96, 103, 27, 102, 12], ⟨578, true, (156399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [82, 39, 104, 21, 38, 93], ⟨157, true, (4861/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [83, 40, 105, 22, 42, 93], ⟨579, true, (104389/1000000)⟩⟩]
def state18 : List Endpoint := [⟨579, true, (104389/1000000)⟩, ⟨157, true, (4861/50000)⟩, ⟨578, true, (156399/1000000)⟩, ⟨478, true, (82201/500000)⟩, ⟨145, false, (572911/1000000)⟩, ⟨134, false, (144159/200000)⟩, ⟨123, true, (322953/1000000)⟩, ⟨69, true, (180213/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 41, 106, 23, 104, 39, 87], ⟨179, true, (96247/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [25, 94, 58, 50, 23, 98, 91], ⟨456, true, (65571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 95, 59, 51, 23, 98, 5], ⟨468, true, (151397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [27, 96, 60, 52, 108, 50, 5], ⟨568, true, (52003/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 0, 107, 64, 113, 22, 106], ⟨236, true, (65437/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [85, 36, 105, 0, 104, 46, 95], ⟨567, true, (5189/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [86, 37, 106, 1, 44, 18, 94], ⟨167, true, (147071/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [84, 4, 33, 107, 32, 29, 112], ⟨56, true, (18707/50000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (18707/50000)⟩, ⟨167, true, (147071/1000000)⟩, ⟨567, true, (5189/50000)⟩, ⟨236, true, (65437/500000)⟩, ⟨568, true, (52003/250000)⟩, ⟨468, true, (151397/1000000)⟩, ⟨456, true, (65571/500000)⟩, ⟨179, true, (96247/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨56, true, (18707/50000)⟩, ⟨167, true, (147071/1000000)⟩, ⟨567, true, (5189/50000)⟩, ⟨236, true, (65437/500000)⟩, ⟨568, true, (52003/250000)⟩, ⟨468, true, (151397/1000000)⟩, ⟨456, true, (65571/500000)⟩, ⟨179, true, (96247/1000000)⟩, ⟨579, true, (104389/1000000)⟩, ⟨157, true, (4861/50000)⟩, ⟨478, true, (82201/500000)⟩, ⟨145, false, (572911/1000000)⟩, ⟨134, false, (144159/200000)⟩, ⟨123, true, (322953/1000000)⟩, ⟨69, true, (180213/1000000)⟩, ⟨29, true, (51463/500000)⟩, ⟨569, true, (321501/1000000)⟩, ⟨379, true, (30483/100000)⟩, ⟨569, false, (20009/40000)⟩, ⟨125, true, (12501/31250)⟩, ⟨78, true, (171321/500000)⟩, ⟨45, true, (371/1250)⟩, ⟨25, true, (389961/1000000)⟩, ⟨268, true, (102823/1000000)⟩, ⟨47, true, (277/2500)⟩, ⟨46, true, (77643/500000)⟩, ⟨27, true, (203961/1000000)⟩, ⟨256, true, (21191/125000)⟩, ⟨39, true, (6509/31250)⟩, ⟨679, true, (11883/100000)⟩, ⟨279, true, (106433/500000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121951/1000000)⟩, ⟨357, true, (169507/1000000)⟩, ⟨59, true, (159019/1000000)⟩, ⟨356, true, (39941/250000)⟩, ⟨358, true, (55201/500000)⟩, ⟨38, true, (97783/1000000)⟩, ⟨179, false, (18557/50000)⟩, ⟨79, false, (264829/500000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (26224608419/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 28, 30, 33, 34, 36, 37, 38, 41, 42, 43, 45, 47, 48, 49, 51, 53, 55, 58, 63, 64, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 5, 23, 73, 26, 24, 20], ⟨67, true, (164839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [46, 17, 65, 36, 58, 35], ⟨56, false, (137133/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [47, 18, 66, 37, 15, 21, 73], ⟨126, true, (229103/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [48, 19, 67, 38, 71, 34], ⟨136, true, (111939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [49, 20, 68, 39, 50, 64], ⟨156, false, (28127/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [50, 13, 22, 38, 87, 27, 20], ⟨27, true, (53863/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [51, 14, 23, 39, 19, 25, 77], ⟨127, true, (249173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [52, 15, 24, 40, 52], ⟨379, false, (479093/1000000)⟩⟩]
def state20 : List Endpoint := [⟨379, false, (479093/1000000)⟩, ⟨127, true, (249173/1000000)⟩, ⟨27, true, (53863/250000)⟩, ⟨156, false, (28127/50000)⟩, ⟨136, true, (111939/1000000)⟩, ⟨126, true, (229103/1000000)⟩, ⟨56, false, (137133/250000)⟩, ⟨67, true, (164839/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 0,9, false⟩, [0, 37, 72, 74, 64, 47], ⟨69, false, (15303/25000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [1, 38, 73, 75, 42, 76], ⟨356, true, (167621/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [2, 39, 74, 76, 51, 48], ⟨169, false, (448833/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [22, 20, 72, 74, 84, 38, 8], ⟨267, true, (31879/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,9, false⟩, [7, 13, 14, 21, 66, 89, 3], ⟨79, false, (256401/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [31, 42, 21, 15, 3, 80], ⟨357, true, (178961/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [32, 43, 22, 16, 57, 3], ⟨179, false, (352051/1000000)⟩⟩, ⟨.polynomial 0, [9, 94, 87], ⟨25, true, (100363/250000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (100363/250000)⟩, ⟨179, false, (352051/1000000)⟩, ⟨357, true, (178961/1000000)⟩, ⟨79, false, (256401/500000)⟩, ⟨267, true, (31879/250000)⟩, ⟨169, false, (448833/1000000)⟩, ⟨356, true, (167621/1000000)⟩, ⟨69, false, (15303/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 55, [41, 92, 21], ⟨48, true, (399683/1000000)⟩⟩, ⟨.polynomial 57, [20, 44, 7], ⟨235, true, (468023/1000000)⟩⟩, ⟨.polynomial 58, [21, 6, 84], ⟨237, true, (35139/100000)⟩⟩, ⟨.polynomial 83, [91, 12, 28], ⟨125, true, (439393/1000000)⟩⟩, ⟨.polynomial 84, [92, 50, 28], ⟨259, true, (82051/200000)⟩⟩, ⟨.polynomial 2, [66, 11, 85], ⟨569, false, (30773/62500)⟩⟩, ⟨.polynomial 3, [67, 8, 30], ⟨379, false, (469639/1000000)⟩⟩, ⟨.polynomial 59, [19, 89, 24], ⟨137, true, (35201/100000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (35201/100000)⟩, ⟨379, false, (469639/1000000)⟩, ⟨569, false, (30773/62500)⟩, ⟨259, true, (82051/200000)⟩, ⟨125, true, (439393/1000000)⟩, ⟨237, true, (35139/100000)⟩, ⟨235, true, (468023/1000000)⟩, ⟨48, true, (399683/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [106, 102, 8, 61, 81], ⟨28, true, (118423/1000000)⟩⟩, ⟨.polynomial 61, [106, 103, 0, 57, 83], ⟨18, true, (114469/1000000)⟩⟩, ⟨.polynomial 8, [108, 62, 106, 101, 78], ⟨38, true, (1987/20000)⟩⟩, ⟨.polynomial 62, [40, 63, 102, 95, 79], ⟨138, true, (26613/200000)⟩⟩, ⟨.polynomial 12, [10, 59, 41, 95, 74], ⟨239, true, (321711/1000000)⟩⟩, ⟨.polynomial 85, [10, 93, 0, 95, 6], ⟨236, true, (13329/100000)⟩⟩, ⟨.polynomial 63, [100, 2, 99, 98, 42], ⟨358, true, (112343/1000000)⟩⟩, ⟨.polynomial 13, [99, 95, 21, 62, 76], ⟨136, true, (113229/1000000)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (113229/1000000)⟩, ⟨358, true, (112343/1000000)⟩, ⟨236, true, (13329/100000)⟩, ⟨239, true, (321711/1000000)⟩, ⟨138, true, (26613/200000)⟩, ⟨38, true, (1987/20000)⟩, ⟨18, true, (114469/1000000)⟩, ⟨28, true, (118423/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨136, true, (113229/1000000)⟩, ⟨358, true, (112343/1000000)⟩, ⟨236, true, (13329/100000)⟩, ⟨239, true, (321711/1000000)⟩, ⟨38, true, (1987/20000)⟩, ⟨18, true, (114469/1000000)⟩, ⟨28, true, (118423/1000000)⟩, ⟨137, true, (35201/100000)⟩, ⟨379, false, (469639/1000000)⟩, ⟨569, false, (30773/62500)⟩, ⟨259, true, (82051/200000)⟩, ⟨125, true, (439393/1000000)⟩, ⟨235, true, (468023/1000000)⟩, ⟨48, true, (399683/1000000)⟩, ⟨25, true, (100363/250000)⟩, ⟨179, false, (352051/1000000)⟩, ⟨357, true, (178961/1000000)⟩, ⟨79, false, (256401/500000)⟩, ⟨127, true, (249173/1000000)⟩, ⟨126, true, (229103/1000000)⟩, ⟨56, false, (137133/250000)⟩, ⟨67, true, (164839/1000000)⟩, ⟨56, true, (18707/50000)⟩, ⟨567, true, (5189/50000)⟩, ⟨568, true, (52003/250000)⟩, ⟨468, true, (151397/1000000)⟩, ⟨456, true, (65571/500000)⟩, ⟨179, true, (96247/1000000)⟩, ⟨478, true, (82201/500000)⟩, ⟨134, false, (144159/200000)⟩, ⟨123, true, (322953/1000000)⟩, ⟨69, true, (180213/1000000)⟩, ⟨379, true, (30483/100000)⟩, ⟨45, true, (371/1250)⟩, ⟨256, true, (21191/125000)⟩, ⟨39, true, (6509/31250)⟩, ⟨15, true, (121951/1000000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 25, 29, 30, 31, 32, 34, 36, 37, 38, 39, 42, 44, 45, 46, 49, 53, 59, 60, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 14, [16, 60, 63, 62, 8], ⟨356, true, (172867/1000000)⟩⟩, ⟨.polynomial 86, [15, 67, 34, 13, 54], ⟨245, true, (215051/1000000)⟩⟩, ⟨.polynomial 65, [38, 18, 77, 66, 55], ⟨157, true, (12317/125000)⟩⟩, ⟨.polynomial 17, [79, 59, 39, 66, 46], ⟨59, true, (42549/250000)⟩⟩, ⟨.polynomial 18, [79, 67, 0, 20, 57], ⟨579, true, (54193/500000)⟩⟩, ⟨.polynomial 87, [80, 29, 79, 28, 25], ⟨578, true, (166569/1000000)⟩⟩, ⟨.polynomial 19, [5, 1, 69, 29, 15], ⟨357, true, (184333/1000000)⟩⟩, ⟨.polynomial 66, [84, 71, 43, 37, 53], ⟨13, true, (78/625)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (78/625)⟩, ⟨357, true, (184333/1000000)⟩, ⟨578, true, (166569/1000000)⟩, ⟨579, true, (54193/500000)⟩, ⟨59, true, (42549/250000)⟩, ⟨157, true, (12317/125000)⟩, ⟨245, true, (215051/1000000)⟩, ⟨356, true, (172867/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 20, [0, 64, 81, 72, 46], ⟨15, true, (123637/1000000)⟩⟩, ⟨.polynomial 88, [31, 69, 40, 8, 18], ⟨36, true, (6697/50000)⟩⟩, ⟨.polynomial 24, [45, 66, 83, 73, 61], ⟨139, true, (63571/500000)⟩⟩, ⟨.polynomial 89, [11, 79, 73, 22, 18, 45, 60], ⟨167, true, (9219/62500)⟩⟩, ⟨.polynomial 90, [74, 22, 44, 46, 72, 80, 61], ⟨679, true, (26157/200000)⟩⟩, ⟨.polynomial 28, [89, 80, 76, 90, 9, 43, 59], ⟨39, true, (27627/125000)⟩⟩, ⟨.polynomial 70, [84, 13, 33, 80, 83, 78, 63], ⟨146, true, (220727/1000000)⟩⟩, ⟨.polynomial 91, [13, 15, 41, 45, 84, 79, 44], ⟨256, true, (182083/1000000)⟩⟩]
def state25 : List Endpoint := [⟨256, true, (182083/1000000)⟩, ⟨146, true, (220727/1000000)⟩, ⟨39, true, (27627/125000)⟩, ⟨679, true, (26157/200000)⟩, ⟨167, true, (9219/62500)⟩, ⟨139, true, (63571/500000)⟩, ⟨36, true, (6697/50000)⟩, ⟨15, true, (123637/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 71, [49, 77, 74, 6, 29, 15, 68], ⟨346, true, (124531/1000000)⟩⟩, ⟨.polynomial 32, [31, 49, 85, 3, 92, 20, 59], ⟨27, true, (229549/1000000)⟩⟩, ⟨.polynomial 92, [2, 50, 41, 21, 86, 78, 60], ⟨267, true, (129537/1000000)⟩⟩, ⟨.polynomial 93, [33, 44, 93, 88, 25, 45, 64], ⟨46, true, (4209/25000)⟩⟩, ⟨.polynomial 72, [11, 48, 25, 79, 94, 77, 61], ⟨47, true, (113797/1000000)⟩⟩, ⟨.polynomial 73, [22, 42, 95, 83, 25, 44, 74], ⟨678, true, (106527/1000000)⟩⟩, ⟨.polynomial 74, [100, 46, 34, 94, 36, 83, 75], ⟨268, true, (57163/500000)⟩⟩, ⟨.polynomial 94, [35, 50, 34, 55, 53, 18, 66], ⟨279, true, (122071/500000)⟩⟩]
def state26 : List Endpoint := [⟨279, true, (122071/500000)⟩, ⟨268, true, (57163/500000)⟩, ⟨678, true, (106527/1000000)⟩, ⟨47, true, (113797/1000000)⟩, ⟨46, true, (4209/25000)⟩, ⟨267, true, (129537/1000000)⟩, ⟨27, true, (229549/1000000)⟩, ⟨346, true, (124531/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 35, [6, 99, 92], ⟨25, true, (415549/1000000)⟩⟩, ⟨.polynomial 95, [15, 5, 8], ⟨34, true, (426831/1000000)⟩⟩, ⟨.polynomial 75, [79, 101, 19], ⟨37, false, (299581/500000)⟩⟩, ⟨.polynomial 36, [17, 48, 89], ⟨37, true, (391779/1000000)⟩⟩, ⟨.polynomial 96, [1, 45, 60], ⟨39, false, (403567/500000)⟩⟩, ⟨.polynomial 37, [8, 104, 88], ⟨45, true, (299797/1000000)⟩⟩, ⟨.polynomial 38, [10, 102, 55], ⟨48, true, (412757/1000000)⟩⟩, ⟨.polynomial 76, [52, 103, 9], ⟨78, true, (182183/500000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (182183/500000)⟩, ⟨48, true, (412757/1000000)⟩, ⟨45, true, (299797/1000000)⟩, ⟨39, false, (403567/500000)⟩, ⟨37, true, (391779/1000000)⟩, ⟨37, false, (299581/500000)⟩, ⟨34, true, (426831/1000000)⟩, ⟨25, true, (415549/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 77, [34, 101, 15], ⟨234, true, (350821/1000000)⟩⟩, ⟨.polynomial 40, [35, 17, 32], ⟨235, true, (6103/12500)⟩⟩, ⟨.polynomial 97, [36, 15, 96], ⟨237, true, (355827/1000000)⟩⟩, ⟨.polynomial 78, [104, 12, 60], ⟨248, true, (358723/1000000)⟩⟩, ⟨.polynomial 41, [104, 54, 33], ⟨125, true, (440709/1000000)⟩⟩, ⟨.polynomial 79, [20, 37, 22], ⟨134, true, (458487/1000000)⟩⟩, ⟨.polynomial 44, [37, 80, 98], ⟨569, false, (243561/500000)⟩⟩, ⟨.polynomial 46, [39, 101, 27], ⟨137, true, (353733/1000000)⟩⟩]
def state28 : List Endpoint := [⟨137, true, (353733/1000000)⟩, ⟨569, false, (243561/500000)⟩, ⟨134, true, (458487/1000000)⟩, ⟨125, true, (440709/1000000)⟩, ⟨248, true, (358723/1000000)⟩, ⟨237, true, (355827/1000000)⟩, ⟨235, true, (6103/12500)⟩, ⟨234, true, (350821/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨137, true, (353733/1000000)⟩, ⟨569, false, (243561/500000)⟩, ⟨134, true, (458487/1000000)⟩, ⟨125, true, (440709/1000000)⟩, ⟨248, true, (358723/1000000)⟩, ⟨237, true, (355827/1000000)⟩, ⟨235, true, (6103/12500)⟩, ⟨234, true, (350821/1000000)⟩, ⟨78, true, (182183/500000)⟩, ⟨48, true, (412757/1000000)⟩, ⟨45, true, (299797/1000000)⟩, ⟨39, false, (403567/500000)⟩, ⟨37, true, (391779/1000000)⟩, ⟨37, false, (299581/500000)⟩, ⟨34, true, (426831/1000000)⟩, ⟨25, true, (415549/1000000)⟩, ⟨279, true, (122071/500000)⟩, ⟨268, true, (57163/500000)⟩, ⟨47, true, (113797/1000000)⟩, ⟨46, true, (4209/25000)⟩, ⟨27, true, (229549/1000000)⟩, ⟨346, true, (124531/1000000)⟩, ⟨256, true, (182083/1000000)⟩, ⟨39, true, (27627/125000)⟩, ⟨679, true, (26157/200000)⟩, ⟨139, true, (63571/500000)⟩, ⟨36, true, (6697/50000)⟩, ⟨15, true, (123637/1000000)⟩, ⟨13, true, (78/625)⟩, ⟨357, true, (184333/1000000)⟩, ⟨578, true, (166569/1000000)⟩, ⟨579, true, (54193/500000)⟩, ⟨59, true, (42549/250000)⟩, ⟨157, true, (12317/125000)⟩, ⟨356, true, (172867/1000000)⟩, ⟨358, true, (112343/1000000)⟩, ⟨239, true, (321711/1000000)⟩, ⟨179, false, (352051/1000000)⟩, ⟨79, false, (256401/500000)⟩, ⟨127, true, (249173/1000000)⟩, ⟨67, true, (164839/1000000)⟩, ⟨56, true, (18707/50000)⟩, ⟨567, true, (5189/50000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 55, 57, 58, 61, 62, 63, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [66, 64, 24], ⟨379, true, (63357/200000)⟩⟩, ⟨.polynomial 80, [64, 62, 34], ⟨145, true, (35567/125000)⟩⟩, ⟨.polynomial 48, [44, 33, 26], ⟨569, true, (342951/1000000)⟩⟩, ⟨.polynomial 81, [18, 52], ⟨29, true, (1371/12500)⟩⟩, ⟨.polynomial 82, [45, 5], ⟨69, true, (39197/200000)⟩⟩, ⟨.polynomial 52, [12], ⟨123, true, (350821/1000000)⟩⟩, ⟨.polynomial 54, [4], ⟨134, false, (89433/125000)⟩⟩, ⟨.polynomial 54, [9], ⟨145, false, (541513/1000000)⟩⟩]
def state29 : List Endpoint := [⟨145, false, (541513/1000000)⟩, ⟨134, false, (89433/125000)⟩, ⟨123, true, (350821/1000000)⟩, ⟨69, true, (39197/200000)⟩, ⟨29, true, (1371/12500)⟩, ⟨569, true, (342951/1000000)⟩, ⟨145, true, (35567/125000)⟩, ⟨379, true, (63357/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [66, 80, 86, 28, 4, 57], ⟨279, false, (267613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [67, 81, 87, 29, 23, 16, 79], ⟨347, true, (195027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 82, 88, 30, 19, 14, 72], ⟨478, true, (21489/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [68, 40, 89, 23, 39, 59], ⟨137, false, (114583/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [69, 41, 90, 24, 39, 80], ⟨157, true, (49819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [70, 42, 91, 25, 45, 80], ⟨579, true, (109429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 43, 92, 26, 90, 39, 74], ⟨179, true, (48311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [28, 81, 55, 41, 25, 85, 78], ⟨456, true, (133491/1000000)⟩⟩]
def state30 : List Endpoint := [⟨456, true, (133491/1000000)⟩, ⟨179, true, (48311/500000)⟩, ⟨579, true, (109429/1000000)⟩, ⟨157, true, (49819/500000)⟩, ⟨137, false, (114583/200000)⟩, ⟨478, true, (21489/125000)⟩, ⟨347, true, (195027/1000000)⟩, ⟨279, false, (267613/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [29, 82, 56, 42, 25, 85, 5], ⟨468, true, (10017/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [30, 83, 57, 43, 94, 52, 47], ⟨568, true, (214747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 0, 93, 59, 99, 24, 92], ⟨236, true, (16867/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 40, 92, 0, 91, 48, 82], ⟨567, true, (105869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [74, 41, 93, 1, 59, 20, 81], ⟨167, true, (159207/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [72, 4, 38, 94, 36, 31, 98], ⟨56, true, (383453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [73, 5, 39, 95, 42, 40, 30], ⟨67, true, (88607/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [70, 20, 87, 57, 102, 46], ⟨36, true, (68227/500000)⟩⟩]
def state31 : List Endpoint := [⟨36, true, (68227/500000)⟩, ⟨67, true, (88607/500000)⟩, ⟨56, true, (383453/1000000)⟩, ⟨167, true, (159207/1000000)⟩, ⟨567, true, (105869/1000000)⟩, ⟨236, true, (16867/125000)⟩, ⟨568, true, (214747/1000000)⟩, ⟨468, true, (10017/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [71, 21, 88, 58, 81, 56], ⟨56, false, (527947/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [72, 22, 89, 59, 19, 28, 96], ⟨126, true, (25337/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [73, 23, 90, 60, 94, 51], ⟨136, true, (114903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [74, 13, 26, 56, 108, 42, 23], ⟨27, true, (11639/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [75, 14, 27, 57, 22, 31, 99], ⟨127, true, (1107/4000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [76, 15, 28, 58, 76], ⟨379, false, (459227/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,9, false⟩, [0, 54, 94, 96, 41, 68], ⟨69, false, (73009/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [1, 55, 95, 97, 36, 67], ⟨236, true, (137211/1000000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (137211/1000000)⟩, ⟨69, false, (73009/125000)⟩, ⟨379, false, (459227/1000000)⟩, ⟨127, true, (1107/4000)⟩, ⟨27, true, (11639/50000)⟩, ⟨136, true, (114903/1000000)⟩, ⟨126, true, (25337/100000)⟩, ⟨56, false, (527947/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (137211/1000000)⟩, ⟨69, false, (73009/125000)⟩, ⟨379, false, (459227/1000000)⟩, ⟨127, true, (1107/4000)⟩, ⟨27, true, (11639/50000)⟩, ⟨136, true, (114903/1000000)⟩, ⟨126, true, (25337/100000)⟩, ⟨56, false, (527947/1000000)⟩, ⟨36, true, (68227/500000)⟩, ⟨67, true, (88607/500000)⟩, ⟨56, true, (383453/1000000)⟩, ⟨167, true, (159207/1000000)⟩, ⟨567, true, (105869/1000000)⟩, ⟨568, true, (214747/1000000)⟩, ⟨468, true, (10017/62500)⟩, ⟨456, true, (133491/1000000)⟩, ⟨179, true, (48311/500000)⟩, ⟨579, true, (109429/1000000)⟩, ⟨157, true, (49819/500000)⟩, ⟨137, false, (114583/200000)⟩, ⟨347, true, (195027/1000000)⟩, ⟨279, false, (267613/500000)⟩, ⟨145, false, (541513/1000000)⟩, ⟨134, false, (89433/125000)⟩, ⟨123, true, (350821/1000000)⟩, ⟨69, true, (39197/200000)⟩, ⟨379, true, (63357/200000)⟩, ⟨569, false, (243561/500000)⟩, ⟨235, true, (6103/12500)⟩, ⟨234, true, (350821/1000000)⟩, ⟨45, true, (299797/1000000)⟩, ⟨279, true, (122071/500000)⟩, ⟨46, true, (4209/25000)⟩, ⟨256, true, (182083/1000000)⟩, ⟨39, true, (27627/125000)⟩, ⟨679, true, (26157/200000)⟩, ⟨139, true, (63571/500000)⟩, ⟨15, true, (123637/1000000)⟩, ⟨357, true, (184333/1000000)⟩, ⟨358, true, (112343/1000000)⟩, ⟨179, false, (352051/1000000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 31, 33, 38, 39, 42, 48, 51, 54, 55, 56, 57, 59, 61, 67, 69, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 35, 62, 64, 38, 65], ⟨356, true, (88937/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [3, 36, 63, 65, 43, 41], ⟨169, false, (437739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [24, 20, 61, 63, 31, 30, 26], ⟨237, true, (374421/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,9, false⟩, [30, 38, 20, 15, 56, 4], ⟨79, false, (62437/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [31, 39, 21, 16, 3, 69], ⟨357, true, (190789/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [32, 40, 22, 17, 49, 3], ⟨179, false, (1067/3125)⟩⟩, ⟨.polynomial 0, [10, 82, 76], ⟨25, true, (20939/50000)⟩⟩, ⟨.polynomial 98, [15, 17, 6], ⟨35, true, (697781/1000000)⟩⟩]
def state33 : List Endpoint := [⟨35, true, (697781/1000000)⟩, ⟨25, true, (20939/50000)⟩, ⟨179, false, (1067/3125)⟩, ⟨357, true, (190789/1000000)⟩, ⟨79, false, (62437/125000)⟩, ⟨237, true, (374421/1000000)⟩, ⟨169, false, (437739/1000000)⟩, ⟨356, true, (88937/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 55, [40, 81, 22], ⟨48, true, (6588/15625)⟩⟩, ⟨.polynomial 57, [9, 42, 8], ⟨235, true, (31073/62500)⟩⟩, ⟨.polynomial 83, [80, 13, 28], ⟨125, true, (117347/250000)⟩⟩, ⟨.polynomial 84, [81, 42, 28], ⟨259, true, (446571/1000000)⟩⟩, ⟨.polynomial 2, [57, 11, 74], ⟨569, false, (96423/200000)⟩⟩, ⟨.polynomial 3, [58, 8, 30], ⟨379, false, (452771/1000000)⟩⟩, ⟨.polynomial 3, [59, 9, 40], ⟨579, false, (49083/200000)⟩⟩, ⟨.polynomial 59, [20, 79, 26], ⟨137, true, (36711/100000)⟩⟩]
def state34 : List Endpoint := [⟨137, true, (36711/100000)⟩, ⟨579, false, (49083/200000)⟩, ⟨379, false, (452771/1000000)⟩, ⟨569, false, (96423/200000)⟩, ⟨259, true, (446571/1000000)⟩, ⟨125, true, (117347/250000)⟩, ⟨235, true, (31073/62500)⟩, ⟨48, true, (6588/15625)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 99, [77, 75, 34], ⟨145, true, (142819/500000)⟩⟩, ⟨.polynomial 8, [95, 56, 9, 89, 68], ⟨38, true, (12507/125000)⟩⟩, ⟨.polynomial 62, [42, 57, 90, 84, 69], ⟨138, true, (27611/200000)⟩⟩, ⟨.polynomial 12, [9, 55, 43, 84, 65], ⟨239, true, (174947/500000)⟩⟩, ⟨.polynomial 85, [17, 82, 0, 84, 6], ⟨236, true, (5951/40000)⟩⟩, ⟨.polynomial 63, [89, 2, 88, 87, 44], ⟨358, true, (114041/1000000)⟩⟩, ⟨.polynomial 13, [88, 84, 21, 58, 67], ⟨136, true, (28937/250000)⟩⟩, ⟨.polynomial 14, [18, 85, 88, 87, 9], ⟨356, true, (181737/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (181737/1000000)⟩, ⟨136, true, (28937/250000)⟩, ⟨358, true, (114041/1000000)⟩, ⟨236, true, (5951/40000)⟩, ⟨239, true, (174947/500000)⟩, ⟨138, true, (27611/200000)⟩, ⟨38, true, (12507/125000)⟩, ⟨145, true, (142819/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 65, [61, 19, 100, 90, 79], ⟨157, true, (25137/250000)⟩⟩, ⟨.polynomial 17, [17, 83, 62, 90, 71], ⟨59, true, (42983/250000)⟩⟩, ⟨.polynomial 18, [102, 91, 0, 21, 81], ⟨579, true, (111061/1000000)⟩⟩, ⟨.polynomial 87, [103, 40, 102, 39, 34], ⟨578, true, (44249/250000)⟩⟩, ⟨.polynomial 19, [4, 1, 93, 40, 15], ⟨357, true, (97131/500000)⟩⟩, ⟨.polynomial 66, [106, 95, 66, 53, 77], ⟨13, true, (16199/125000)⟩⟩, ⟨.polynomial 20, [0, 88, 104, 96, 72], ⟨15, true, (3109/25000)⟩⟩, ⟨.polynomial 88, [41, 93, 56, 7, 18], ⟨36, true, (73923/500000)⟩⟩]
def state36 : List Endpoint := [⟨36, true, (73923/500000)⟩, ⟨15, true, (3109/25000)⟩, ⟨13, true, (16199/125000)⟩, ⟨357, true, (97131/500000)⟩, ⟨578, true, (44249/250000)⟩, ⟨579, true, (111061/1000000)⟩, ⟨59, true, (42983/250000)⟩, ⟨157, true, (25137/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 24, [66, 90, 106, 97, 85], ⟨139, true, (16117/125000)⟩⟩, ⟨.polynomial 89, [10, 103, 97, 22, 17, 66, 84], ⟨167, true, (161041/1000000)⟩⟩, ⟨.polynomial 90, [98, 22, 60, 67, 96, 104, 85], ⟨679, true, (35811/250000)⟩⟩, ⟨.polynomial 28, [27, 104, 100, 112, 9, 59, 83], ⟨39, true, (113933/500000)⟩⟩, ⟨.polynomial 69, [104, 42, 19, 15, 102, 107, 59], ⟨256, true, (193343/1000000)⟩⟩, ⟨.polynomial 71, [67, 100, 97, 5, 28, 13, 91], ⟨346, true, (3373/25000)⟩⟩, ⟨.polynomial 32, [31, 64, 108, 2, 114, 18, 83], ⟨27, true, (12377/50000)⟩⟩, ⟨.polynomial 92, [2, 65, 51, 19, 109, 101, 84], ⟨267, true, (7101/50000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (7101/50000)⟩, ⟨27, true, (12377/50000)⟩, ⟨346, true, (3373/25000)⟩, ⟨256, true, (193343/1000000)⟩, ⟨39, true, (113933/500000)⟩, ⟨679, true, (35811/250000)⟩, ⟨167, true, (161041/1000000)⟩, ⟨139, true, (16117/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨267, true, (7101/50000)⟩, ⟨27, true, (12377/50000)⟩, ⟨346, true, (3373/25000)⟩, ⟨256, true, (193343/1000000)⟩, ⟨679, true, (35811/250000)⟩, ⟨167, true, (161041/1000000)⟩, ⟨139, true, (16117/125000)⟩, ⟨36, true, (73923/500000)⟩, ⟨15, true, (3109/25000)⟩, ⟨13, true, (16199/125000)⟩, ⟨357, true, (97131/500000)⟩, ⟨578, true, (44249/250000)⟩, ⟨579, true, (111061/1000000)⟩, ⟨157, true, (25137/250000)⟩, ⟨356, true, (181737/1000000)⟩, ⟨136, true, (28937/250000)⟩, ⟨358, true, (114041/1000000)⟩, ⟨236, true, (5951/40000)⟩, ⟨239, true, (174947/500000)⟩, ⟨38, true, (12507/125000)⟩, ⟨579, false, (49083/200000)⟩, ⟨125, true, (117347/250000)⟩, ⟨235, true, (31073/62500)⟩, ⟨35, true, (697781/1000000)⟩, ⟨25, true, (20939/50000)⟩, ⟨179, false, (1067/3125)⟩, ⟨79, false, (62437/125000)⟩, ⟨127, true, (1107/4000)⟩, ⟨56, false, (527947/1000000)⟩, ⟨67, true, (88607/500000)⟩, ⟨56, true, (383453/1000000)⟩, ⟨567, true, (105869/1000000)⟩, ⟨568, true, (214747/1000000)⟩, ⟨468, true, (10017/62500)⟩, ⟨456, true, (133491/1000000)⟩, ⟨179, true, (48311/500000)⟩, ⟨137, false, (114583/200000)⟩, ⟨347, true, (195027/1000000)⟩, ⟨279, false, (267613/500000)⟩, ⟨123, true, (350821/1000000)⟩, ⟨379, true, (63357/200000)⟩, ⟨127, false, (595727/1000000)⟩, ⟨27, false, (63/125)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 25, 29, 30, 32, 33, 34, 36, 43, 47, 49, 50, 52, 53, 54, 55, 56, 59, 60, 61, 64, 66, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 33, [76, 34, 23, 69, 24, 2, 50], ⟨46, true, (35541/200000)⟩⟩, ⟨.polynomial 100, [65, 70, 22, 3, 40, 35, 51], ⟨146, true, (232013/1000000)⟩⟩, ⟨.polynomial 101, [25, 59, 10, 39, 11, 61, 47], ⟨47, true, (115459/1000000)⟩⟩, ⟨.polynomial 73, [19, 32, 76, 65, 22, 34, 56], ⟨678, true, (108779/1000000)⟩⟩, ⟨.polynomial 74, [80, 36, 26, 75, 28, 65, 57], ⟨268, true, (119971/1000000)⟩⟩, ⟨.polynomial 94, [27, 40, 26, 45, 44, 17, 50], ⟨279, true, (134453/500000)⟩⟩, ⟨.polynomial 35, [7, 80, 74], ⟨25, true, (21677/50000)⟩⟩, ⟨.polynomial 95, [14, 6, 9], ⟨34, true, (460471/1000000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (460471/1000000)⟩, ⟨25, true, (21677/50000)⟩, ⟨279, true, (134453/500000)⟩, ⟨268, true, (119971/1000000)⟩, ⟨678, true, (108779/1000000)⟩, ⟨47, true, (115459/1000000)⟩, ⟨146, true, (232013/1000000)⟩, ⟨46, true, (35541/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 75, [61, 82, 18], ⟨37, false, (589233/1000000)⟩⟩, ⟨.polynomial 36, [16, 38, 71], ⟨37, true, (20903/50000)⟩⟩, ⟨.polynomial 37, [7, 84, 69], ⟨45, true, (301459/1000000)⟩⟩, ⟨.polynomial 38, [10, 82, 44], ⟨48, true, (430977/1000000)⟩⟩, ⟨.polynomial 102, [86, 38, 32], ⟨59, false, (651911/1000000)⟩⟩, ⟨.polynomial 76, [42, 84, 9], ⟨78, true, (378993/1000000)⟩⟩, ⟨.polynomial 77, [31, 83, 16], ⟨234, true, (75339/200000)⟩⟩, ⟨.polynomial 40, [32, 18, 29], ⟨235, true, (104771/200000)⟩⟩]
def state39 : List Endpoint := [⟨235, true, (104771/200000)⟩, ⟨234, true, (75339/200000)⟩, ⟨78, true, (378993/1000000)⟩, ⟨59, false, (651911/1000000)⟩, ⟨48, true, (430977/1000000)⟩, ⟨45, true, (301459/1000000)⟩, ⟨37, true, (20903/50000)⟩, ⟨37, false, (589233/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 97, [33, 16, 78], ⟨237, true, (76759/200000)⟩⟩, ⟨.polynomial 78, [86, 12, 50], ⟨248, true, (373243/1000000)⟩⟩, ⟨.polynomial 41, [86, 45, 31], ⟨125, true, (235149/500000)⟩⟩, ⟨.polynomial 79, [21, 34, 17], ⟨134, true, (482681/1000000)⟩⟩, ⟨.polynomial 44, [34, 64, 80], ⟨569, false, (119563/250000)⟩⟩, ⟨.polynomial 45, [31, 65, 33], ⟨379, false, (223833/500000)⟩⟩, ⟨.polynomial 46, [37, 84, 27], ⟨137, true, (369789/1000000)⟩⟩, ⟨.polynomial 103, [59, 63, 48], ⟨139, false, (59757/100000)⟩⟩]
def state40 : List Endpoint := [⟨139, false, (59757/100000)⟩, ⟨137, true, (369789/1000000)⟩, ⟨379, false, (223833/500000)⟩, ⟨569, false, (119563/250000)⟩, ⟨134, true, (482681/1000000)⟩, ⟨125, true, (235149/500000)⟩, ⟨248, true, (373243/1000000)⟩, ⟨237, true, (76759/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 47, [86, 84, 28], ⟨379, true, (82311/250000)⟩⟩, ⟨.polynomial 80, [84, 82, 38], ⟨145, true, (71637/250000)⟩⟩, ⟨.polynomial 48, [57, 38, 30], ⟨569, true, (180087/500000)⟩⟩, ⟨.polynomial 104, [28, 65], ⟨29, true, (29507/250000)⟩⟩, ⟨.polynomial 105, [18, 6], ⟨39, true, (58779/250000)⟩⟩, ⟨.polynomial 106, [2, 57], ⟨59, true, (21787/125000)⟩⟩, ⟨.polynomial 82, [60, 9], ⟨69, true, (51047/250000)⟩⟩, ⟨.polynomial 52, [16], ⟨123, true, (75339/200000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (75339/200000)⟩, ⟨69, true, (51047/250000)⟩, ⟨59, true, (21787/125000)⟩, ⟨39, true, (58779/250000)⟩, ⟨29, true, (29507/250000)⟩, ⟨569, true, (180087/500000)⟩, ⟨145, true, (71637/250000)⟩, ⟨379, true, (82311/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [6], ⟨134, false, (178363/250000)⟩⟩, ⟨.polynomial 54, [13], ⟨145, false, (517319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [88, 102, 108, 35, 6, 80], ⟨279, false, (534101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [89, 103, 109, 36, 27, 20, 101], ⟨347, true, (25381/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 104, 110, 37, 24, 18, 94], ⟨478, true, (7053/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 51, 67, 44, 109, 43, 93], ⟨169, true, (108721/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [91, 48, 112, 28, 47, 83], ⟨137, false, (56051/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [92, 49, 113, 29, 47, 103], ⟨157, true, (101199/1000000)⟩⟩]
def state42 : List Endpoint := [⟨157, true, (101199/1000000)⟩, ⟨137, false, (56051/100000)⟩, ⟨169, true, (108721/1000000)⟩, ⟨478, true, (7053/40000)⟩, ⟨347, true, (25381/125000)⟩, ⟨279, false, (534101/1000000)⟩, ⟨145, false, (517319/1000000)⟩, ⟨134, false, (178363/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [93, 50, 114, 30, 10, 103], ⟨579, true, (56133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [94, 51, 115, 31, 113, 47, 97], ⟨179, true, (24203/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,2, true⟩, [33, 104, 71, 49, 97, 84], ⟨26, false, (201611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,1, false⟩, [34, 105, 72, 50, 118, 92, 84], ⟨126, false, (26251/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [35, 106, 73, 51, 33, 110, 103], ⟨456, true, (33769/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 107, 74, 52, 33, 110, 8], ⟨468, true, (669/4000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [37, 108, 75, 53, 119, 62, 57], ⟨568, true, (221373/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,2, true⟩, [75, 78, 76, 121, 101, 4], ⟨27, false, (250559/500000)⟩⟩]
def state43 : List Endpoint := [⟨27, false, (250559/500000)⟩, ⟨568, true, (221373/1000000)⟩, ⟨468, true, (669/4000)⟩, ⟨456, true, (33769/250000)⟩, ⟨126, false, (26251/50000)⟩, ⟨26, false, (201611/500000)⟩, ⟨179, true, (24203/250000)⟩, ⟨579, true, (56133/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨27, false, (250559/500000)⟩, ⟨568, true, (221373/1000000)⟩, ⟨468, true, (669/4000)⟩, ⟨456, true, (33769/250000)⟩, ⟨126, false, (26251/50000)⟩, ⟨179, true, (24203/250000)⟩, ⟨579, true, (56133/500000)⟩, ⟨157, true, (101199/1000000)⟩, ⟨137, false, (56051/100000)⟩, ⟨169, true, (108721/1000000)⟩, ⟨347, true, (25381/125000)⟩, ⟨279, false, (534101/1000000)⟩, ⟨145, false, (517319/1000000)⟩, ⟨134, false, (178363/250000)⟩, ⟨123, true, (75339/200000)⟩, ⟨69, true, (51047/250000)⟩, ⟨59, true, (21787/125000)⟩, ⟨39, true, (58779/250000)⟩, ⟨29, true, (29507/250000)⟩, ⟨569, true, (180087/500000)⟩, ⟨145, true, (71637/250000)⟩, ⟨379, true, (82311/250000)⟩, ⟨139, false, (59757/100000)⟩, ⟨137, true, (369789/1000000)⟩, ⟨569, false, (119563/250000)⟩, ⟨125, true, (235149/500000)⟩, ⟨237, true, (76759/200000)⟩, ⟨235, true, (104771/200000)⟩, ⟨234, true, (75339/200000)⟩, ⟨78, true, (378993/1000000)⟩, ⟨59, false, (651911/1000000)⟩, ⟨45, true, (301459/1000000)⟩, ⟨25, true, (21677/50000)⟩, ⟨279, true, (134453/500000)⟩, ⟨268, true, (119971/1000000)⟩, ⟨47, true, (115459/1000000)⟩, ⟨146, true, (232013/1000000)⟩, ⟨46, true, (35541/200000)⟩, ⟨27, true, (12377/50000)⟩, ⟨346, true, (3373/25000)⟩, ⟨256, true, (193343/1000000)⟩, ⟨679, true, (35811/250000)⟩, ⟨139, true, (16117/125000)⟩, ⟨36, true, (73923/500000)⟩, ⟨15, true, (3109/25000)⟩, ⟨357, true, (97131/500000)⟩, ⟨356, true, (181737/1000000)⟩, ⟨358, true, (114041/1000000)⟩, ⟨236, true, (5951/40000)⟩, ⟨239, true, (174947/500000)⟩, ⟨179, false, (1067/3125)⟩, ⟨127, true, (1107/4000)⟩, ⟨56, false, (527947/1000000)⟩, ⟨67, true, (88607/500000)⟩, ⟨567, true, (105869/1000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 32, 33, 34, 35, 37, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 54, 55, 56, 58, 62, 64, 65, 66, 73, 75, 76, 77, 79, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 2,1, false⟩, [52, 54, 53, 85, 86, 58, 4], ⟨127, false, (118579/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [63, 40, 81, 49, 26, 76, 21], ⟨156, true, (190763/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [64, 41, 82, 50, 81, 47, 72], ⟨567, true, (26817/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [65, 42, 83, 51, 54, 26, 71], ⟨167, true, (84783/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [63, 6, 38, 84, 36, 35, 88], ⟨56, true, (390243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [64, 7, 39, 85, 43, 40, 34], ⟨67, true, (11629/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [62, 25, 77, 52, 70, 22], ⟨56, false, (128657/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [63, 26, 78, 53, 21, 32, 85], ⟨126, true, (137649/500000)⟩⟩]
def state44 : List Endpoint := [⟨126, true, (137649/500000)⟩, ⟨56, false, (128657/250000)⟩, ⟨67, true, (11629/62500)⟩, ⟨56, true, (390243/1000000)⟩, ⟨167, true, (84783/500000)⟩, ⟨567, true, (26817/250000)⟩, ⟨156, true, (190763/500000)⟩, ⟨127, false, (118579/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [64, 27, 79, 54, 83, 50], ⟨136, true, (116833/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [65, 15, 30, 54, 96, 41, 27], ⟨27, true, (124179/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [66, 16, 31, 55, 24, 35, 88], ⟨127, true, (30027/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [67, 17, 32, 56, 67], ⟨379, false, (446461/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [0, 53, 83, 85, 38, 61], ⟨236, true, (15283/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [1, 54, 84, 86, 58, 87], ⟨356, true, (185029/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,7, false⟩, [2, 55, 85, 87, 22, 19], ⟨167, false, (30683/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [3, 56, 86, 88, 37, 65], ⟨169, false, (419741/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, false, (419741/1000000)⟩, ⟨167, false, (30683/100000)⟩, ⟨356, true, (185029/1000000)⟩, ⟨236, true, (15283/100000)⟩, ⟨379, false, (446461/1000000)⟩, ⟨127, true, (30027/100000)⟩, ⟨27, true, (124179/500000)⟩, ⟨136, true, (116833/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [28, 23, 84, 86, 44, 43, 30], ⟨237, true, (8063/20000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [41, 58, 23, 14, 3, 91], ⟨357, true, (49773/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [42, 59, 24, 15, 73, 2], ⟨179, false, (332989/1000000)⟩⟩, ⟨.polynomial 0, [9, 104, 98], ⟨25, true, (217179/500000)⟩⟩, ⟨.polynomial 98, [63, 15, 6], ⟨35, true, (361559/500000)⟩⟩, ⟨.polynomial 55, [58, 103, 23], ⟨48, true, (87591/200000)⟩⟩, ⟨.polynomial 107, [17, 104, 23], ⟨58, true, (88077/125000)⟩⟩, ⟨.polynomial 57, [10, 63, 9], ⟨235, true, (265601/500000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (265601/500000)⟩, ⟨58, true, (88077/125000)⟩, ⟨48, true, (87591/200000)⟩, ⟨35, true, (361559/500000)⟩, ⟨25, true, (217179/500000)⟩, ⟨179, false, (332989/1000000)⟩, ⟨357, true, (49773/250000)⟩, ⟨237, true, (8063/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨235, true, (265601/500000)⟩, ⟨58, true, (88077/125000)⟩, ⟨48, true, (87591/200000)⟩, ⟨35, true, (361559/500000)⟩, ⟨25, true, (217179/500000)⟩, ⟨179, false, (332989/1000000)⟩, ⟨357, true, (49773/250000)⟩, ⟨237, true, (8063/20000)⟩, ⟨167, false, (30683/100000)⟩, ⟨356, true, (185029/1000000)⟩, ⟨127, true, (30027/100000)⟩, ⟨136, true, (116833/1000000)⟩, ⟨126, true, (137649/500000)⟩, ⟨56, false, (128657/250000)⟩, ⟨67, true, (11629/62500)⟩, ⟨56, true, (390243/1000000)⟩, ⟨167, true, (84783/500000)⟩, ⟨567, true, (26817/250000)⟩, ⟨156, true, (190763/500000)⟩, ⟨127, false, (118579/200000)⟩, ⟨27, false, (250559/500000)⟩, ⟨568, true, (221373/1000000)⟩, ⟨468, true, (669/4000)⟩, ⟨456, true, (33769/250000)⟩, ⟨179, true, (24203/250000)⟩, ⟨579, true, (56133/500000)⟩, ⟨157, true, (101199/1000000)⟩, ⟨137, false, (56051/100000)⟩, ⟨169, true, (108721/1000000)⟩, ⟨347, true, (25381/125000)⟩, ⟨279, false, (534101/1000000)⟩, ⟨134, false, (178363/250000)⟩, ⟨123, true, (75339/200000)⟩, ⟨69, true, (51047/250000)⟩, ⟨39, true, (58779/250000)⟩, ⟨379, true, (82311/250000)⟩, ⟨139, false, (59757/100000)⟩, ⟨59, false, (651911/1000000)⟩, ⟨45, true, (301459/1000000)⟩, ⟨279, true, (134453/500000)⟩, ⟨146, true, (232013/1000000)⟩, ⟨256, true, (193343/1000000)⟩, ⟨139, true, (16117/125000)⟩, ⟨15, true, (3109/25000)⟩, ⟨358, true, (114041/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 45, 46, 54, 55, 57, 60, 64, 66, 68, 71, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 83, [68, 10, 26], ⟨125, true, (494469/1000000)⟩⟩, ⟨.polynomial 84, [69, 40, 26], ⟨259, true, (118543/250000)⟩⟩, ⟨.polynomial 2, [47, 11, 62], ⟨569, false, (5937/12500)⟩⟩, ⟨.polynomial 3, [48, 9, 28], ⟨379, false, (441631/1000000)⟩⟩, ⟨.polynomial 59, [15, 66, 20], ⟨137, true, (379399/1000000)⟩⟩, ⟨.polynomial 99, [64, 62, 31], ⟨145, true, (287199/1000000)⟩⟩, ⟨.polynomial 8, [81, 50, 9, 76, 56], ⟨38, true, (20679/200000)⟩⟩, ⟨.polynomial 62, [39, 51, 77, 71, 57], ⟨138, true, (28553/200000)⟩⟩]
def state47 : List Endpoint := [⟨138, true, (28553/200000)⟩, ⟨38, true, (20679/200000)⟩, ⟨145, true, (287199/1000000)⟩, ⟨137, true, (379399/1000000)⟩, ⟨379, false, (441631/1000000)⟩, ⟨569, false, (5937/12500)⟩, ⟨259, true, (118543/250000)⟩, ⟨125, true, (494469/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 12, [8, 50, 40, 71, 54], ⟨239, true, (75281/200000)⟩⟩, ⟨.polynomial 85, [16, 69, 0, 71, 5], ⟨236, true, (164161/1000000)⟩⟩, ⟨.polynomial 63, [76, 2, 75, 74, 41], ⟨358, true, (57589/500000)⟩⟩, ⟨.polynomial 14, [17, 71, 74, 73, 7], ⟨356, true, (18807/100000)⟩⟩, ⟨.polynomial 65, [55, 18, 85, 76, 65], ⟨157, true, (25471/250000)⟩⟩, ⟨.polynomial 17, [16, 69, 56, 76, 59], ⟨59, true, (175193/1000000)⟩⟩, ⟨.polynomial 18, [87, 77, 0, 20, 67], ⟨579, true, (11343/100000)⟩⟩, ⟨.polynomial 87, [88, 36, 16, 32, 28], ⟨578, true, (186873/1000000)⟩⟩]
def state48 : List Endpoint := [⟨578, true, (186873/1000000)⟩, ⟨579, true, (11343/100000)⟩, ⟨59, true, (175193/1000000)⟩, ⟨157, true, (25471/250000)⟩, ⟨356, true, (18807/100000)⟩, ⟨358, true, (57589/500000)⟩, ⟨236, true, (164161/1000000)⟩, ⟨239, true, (75281/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 19, [4, 1, 79, 33, 13], ⟨357, true, (50413/250000)⟩⟩, ⟨.polynomial 66, [91, 81, 60, 49, 64], ⟨13, true, (418/3125)⟩⟩, ⟨.polynomial 20, [0, 74, 90, 82, 54], ⟨15, true, (16103/125000)⟩⟩, ⟨.polynomial 108, [59, 43, 76, 47, 27], ⟨149, true, (53079/500000)⟩⟩, ⟨.polynomial 88, [35, 80, 53, 8, 17], ⟨36, true, (9829/62500)⟩⟩, ⟨.polynomial 109, [9, 49, 81, 39, 18], ⟨136, true, (23551/200000)⟩⟩, ⟨.polynomial 24, [56, 78, 94, 85, 59], ⟨139, true, (26509/200000)⟩⟩, ⟨.polynomial 89, [1, 91, 85, 22, 18, 64, 73], ⟨167, true, (173031/1000000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (173031/1000000)⟩, ⟨139, true, (26509/200000)⟩, ⟨136, true, (23551/200000)⟩, ⟨36, true, (9829/62500)⟩, ⟨149, true, (53079/500000)⟩, ⟨15, true, (16103/125000)⟩, ⟨13, true, (418/3125)⟩, ⟨357, true, (50413/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 90, [86, 22, 59, 65, 84, 92, 74], ⟨679, true, (154589/1000000)⟩⟩, ⟨.polynomial 28, [28, 92, 88, 99, 11, 57, 72], ⟨39, true, (29689/125000)⟩⟩, ⟨.polynomial 69, [92, 38, 20, 16, 90, 95, 57], ⟨256, true, (51051/250000)⟩⟩, ⟨.polynomial 71, [65, 88, 85, 6, 29, 15, 79], ⟨346, true, (35661/250000)⟩⟩, ⟨.polynomial 32, [32, 63, 96, 2, 101, 19, 73], ⟨27, true, (132873/500000)⟩⟩, ⟨.polynomial 92, [2, 64, 46, 20, 97, 89, 74], ⟨267, true, (30879/200000)⟩⟩, ⟨.polynomial 33, [105, 53, 33, 99, 34, 2, 80], ⟨46, true, (188277/1000000)⟩⟩, ⟨.polynomial 100, [95, 100, 30, 3, 63, 54, 81], ⟨146, true, (246959/1000000)⟩⟩]
def state50 : List Endpoint := [⟨146, true, (246959/1000000)⟩, ⟨46, true, (188277/1000000)⟩, ⟨267, true, (30879/200000)⟩, ⟨27, true, (132873/500000)⟩, ⟨346, true, (35661/250000)⟩, ⟨256, true, (51051/250000)⟩, ⟨39, true, (29689/125000)⟩, ⟨679, true, (154589/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨146, true, (246959/1000000)⟩, ⟨46, true, (188277/1000000)⟩, ⟨267, true, (30879/200000)⟩, ⟨27, true, (132873/500000)⟩, ⟨346, true, (35661/250000)⟩, ⟨256, true, (51051/250000)⟩, ⟨679, true, (154589/1000000)⟩, ⟨167, true, (173031/1000000)⟩, ⟨139, true, (26509/200000)⟩, ⟨136, true, (23551/200000)⟩, ⟨36, true, (9829/62500)⟩, ⟨149, true, (53079/500000)⟩, ⟨15, true, (16103/125000)⟩, ⟨13, true, (418/3125)⟩, ⟨357, true, (50413/250000)⟩, ⟨578, true, (186873/1000000)⟩, ⟨579, true, (11343/100000)⟩, ⟨157, true, (25471/250000)⟩, ⟨356, true, (18807/100000)⟩, ⟨358, true, (57589/500000)⟩, ⟨236, true, (164161/1000000)⟩, ⟨239, true, (75281/200000)⟩, ⟨38, true, (20679/200000)⟩, ⟨125, true, (494469/1000000)⟩, ⟨235, true, (265601/500000)⟩, ⟨58, true, (88077/125000)⟩, ⟨35, true, (361559/500000)⟩, ⟨25, true, (217179/500000)⟩, ⟨179, false, (332989/1000000)⟩, ⟨127, true, (30027/100000)⟩, ⟨56, false, (128657/250000)⟩, ⟨67, true, (11629/62500)⟩, ⟨56, true, (390243/1000000)⟩, ⟨567, true, (26817/250000)⟩, ⟨127, false, (118579/200000)⟩, ⟨27, false, (250559/500000)⟩, ⟨568, true, (221373/1000000)⟩, ⟨468, true, (669/4000)⟩, ⟨179, true, (24203/250000)⟩, ⟨137, false, (56051/100000)⟩, ⟨347, true, (25381/125000)⟩, ⟨279, false, (534101/1000000)⟩, ⟨123, true, (75339/200000)⟩, ⟨379, true, (82311/250000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 31, 32, 33, 35, 36, 37, 42, 45, 46, 47, 49, 51, 52, 53, 54, 56, 59, 61, 62, 64, 67, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 101, [26, 56, 12, 40, 13, 58, 45], ⟨47, true, (120761/1000000)⟩⟩, ⟨.polynomial 73, [20, 32, 26, 62, 23, 34, 53], ⟨678, true, (55933/500000)⟩⟩, ⟨.polynomial 74, [76, 38, 26, 72, 29, 62, 54], ⟨268, true, (62969/500000)⟩⟩, ⟨.polynomial 94, [27, 41, 26, 46, 45, 19, 48], ⟨279, true, (293163/1000000)⟩⟩, ⟨.polynomial 35, [7, 76, 71], ⟨25, true, (225873/500000)⟩⟩, ⟨.polynomial 75, [57, 77, 19], ⟨37, false, (581843/1000000)⟩⟩, ⟨.polynomial 36, [16, 37, 67], ⟨37, true, (54541/125000)⟩⟩, ⟨.polynomial 37, [6, 79, 65], ⟨45, true, (306761/1000000)⟩⟩]
def state51 : List Endpoint := [⟨45, true, (306761/1000000)⟩, ⟨37, true, (54541/125000)⟩, ⟨37, false, (581843/1000000)⟩, ⟨25, true, (225873/500000)⟩, ⟨279, true, (293163/1000000)⟩, ⟨268, true, (62969/500000)⟩, ⟨678, true, (55933/500000)⟩, ⟨47, true, (120761/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [9, 78, 45], ⟨48, true, (448527/1000000)⟩⟩, ⟨.polynomial 76, [40, 79, 7], ⟨78, true, (39093/100000)⟩⟩, ⟨.polynomial 77, [30, 78, 14], ⟨234, true, (79961/200000)⟩⟩, ⟨.polynomial 40, [31, 16, 29], ⟨235, true, (111287/200000)⟩⟩, ⟨.polynomial 97, [32, 14, 73], ⟨237, true, (102889/250000)⟩⟩, ⟨.polynomial 78, [81, 10, 50], ⟨248, true, (96547/250000)⟩⟩, ⟨.polynomial 41, [81, 43, 31], ⟨125, true, (247577/500000)⟩⟩, ⟨.polynomial 79, [19, 24, 15], ⟨134, true, (253679/500000)⟩⟩]
def state52 : List Endpoint := [⟨134, true, (253679/500000)⟩, ⟨125, true, (247577/500000)⟩, ⟨248, true, (96547/250000)⟩, ⟨237, true, (102889/250000)⟩, ⟨235, true, (111287/200000)⟩, ⟨234, true, (79961/200000)⟩, ⟨78, true, (39093/100000)⟩, ⟨48, true, (448527/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [34, 60, 75], ⟨569, false, (471919/1000000)⟩⟩, ⟨.polynomial 45, [31, 61, 33], ⟨379, false, (437907/1000000)⟩⟩, ⟨.polynomial 46, [27, 79, 25], ⟨137, true, (191893/500000)⟩⟩, ⟨.polynomial 103, [58, 62, 47], ⟨139, false, (112851/200000)⟩⟩, ⟨.polynomial 47, [81, 79, 26], ⟨379, true, (340589/1000000)⟩⟩, ⟨.polynomial 80, [79, 77, 38], ⟨145, true, (71971/250000)⟩⟩, ⟨.polynomial 48, [55, 5, 28], ⟨579, false, (105031/500000)⟩⟩, ⟨.polynomial 48, [56, 39, 29], ⟨569, true, (375287/1000000)⟩⟩]
def state53 : List Endpoint := [⟨569, true, (375287/1000000)⟩, ⟨579, false, (105031/500000)⟩, ⟨145, true, (71971/250000)⟩, ⟨379, true, (340589/1000000)⟩, ⟨139, false, (112851/200000)⟩, ⟨137, true, (191893/500000)⟩, ⟨379, false, (437907/1000000)⟩, ⟨569, false, (471919/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 104, [27, 65], ⟨29, true, (127001/1000000)⟩⟩, ⟨.polynomial 105, [18, 7], ⟨39, true, (15597/62500)⟩⟩, ⟨.polynomial 106, [2, 56], ⟨59, true, (37299/200000)⟩⟩, ⟨.polynomial 82, [59, 10], ⟨69, true, (10511/50000)⟩⟩, ⟨.polynomial 110, [56, 5], ⟨159, false, (419033/1000000)⟩⟩, ⟨.polynomial 52, [18], ⟨123, true, (79961/200000)⟩⟩, ⟨.polynomial 54, [8], ⟨134, false, (178029/250000)⟩⟩, ⟨.polynomial 54, [15], ⟨145, false, (246321/500000)⟩⟩]
def state54 : List Endpoint := [⟨145, false, (246321/500000)⟩, ⟨134, false, (178029/250000)⟩, ⟨123, true, (79961/200000)⟩, ⟨159, false, (419033/1000000)⟩, ⟨69, true, (10511/50000)⟩, ⟨59, true, (37299/200000)⟩, ⟨39, true, (15597/62500)⟩, ⟨29, true, (127001/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 99, 104, 35, 23, 18, 89], ⟨478, true, (36087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 51, 65, 43, 104, 41, 88], ⟨169, true, (55303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [86, 48, 106, 27, 47, 79], ⟨137, false, (551069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 49, 107, 28, 47, 98], ⟨157, true, (51637/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [88, 50, 108, 29, 9, 98], ⟨579, true, (58271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [89, 51, 109, 30, 108, 45, 92], ⟨179, true, (19439/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,2, true⟩, [32, 99, 69, 48, 92, 73], ⟨26, false, (49921/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,1, false⟩, [33, 100, 70, 49, 112, 87, 73], ⟨126, false, (1043/2000)⟩⟩]
def state55 : List Endpoint := [⟨126, false, (1043/2000)⟩, ⟨26, false, (49921/125000)⟩, ⟨179, true, (19439/200000)⟩, ⟨579, true, (58271/500000)⟩, ⟨157, true, (51637/500000)⟩, ⟨137, false, (551069/1000000)⟩, ⟨169, true, (55303/500000)⟩, ⟨478, true, (36087/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [34, 101, 71, 50, 32, 105, 98], ⟨456, true, (68461/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 102, 72, 51, 32, 105, 8], ⟨468, true, (86729/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 103, 73, 52, 67, 61, 57], ⟨568, true, (22877/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,1, false⟩, [73, 76, 74, 115, 116, 89, 3], ⟨127, false, (116707/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [94, 48, 112, 64, 29, 107, 22], ⟨156, true, (389907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [95, 49, 113, 65, 112, 59, 103], ⟨567, true, (10831/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [96, 50, 114, 66, 75, 27, 102], ⟨167, true, (44693/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [94, 5, 44, 115, 42, 39, 72], ⟨56, true, (12529/31250)⟩⟩]
def state56 : List Endpoint := [⟨56, true, (12529/31250)⟩, ⟨167, true, (44693/250000)⟩, ⟨567, true, (10831/100000)⟩, ⟨156, true, (389907/1000000)⟩, ⟨127, false, (116707/200000)⟩, ⟨568, true, (22877/100000)⟩, ⟨468, true, (86729/500000)⟩, ⟨456, true, (68461/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨56, true, (12529/31250)⟩, ⟨167, true, (44693/250000)⟩, ⟨567, true, (10831/100000)⟩, ⟨156, true, (389907/1000000)⟩, ⟨127, false, (116707/200000)⟩, ⟨568, true, (22877/100000)⟩, ⟨468, true, (86729/500000)⟩, ⟨456, true, (68461/500000)⟩, ⟨126, false, (1043/2000)⟩, ⟨26, false, (49921/125000)⟩, ⟨179, true, (19439/200000)⟩, ⟨579, true, (58271/500000)⟩, ⟨157, true, (51637/500000)⟩, ⟨137, false, (551069/1000000)⟩, ⟨169, true, (55303/500000)⟩, ⟨145, false, (246321/500000)⟩, ⟨134, false, (178029/250000)⟩, ⟨123, true, (79961/200000)⟩, ⟨159, false, (419033/1000000)⟩, ⟨69, true, (10511/50000)⟩, ⟨59, true, (37299/200000)⟩, ⟨39, true, (15597/62500)⟩, ⟨29, true, (127001/1000000)⟩, ⟨569, true, (375287/1000000)⟩, ⟨379, true, (340589/1000000)⟩, ⟨139, false, (112851/200000)⟩, ⟨569, false, (471919/1000000)⟩, ⟨125, true, (247577/500000)⟩, ⟨237, true, (102889/250000)⟩, ⟨235, true, (111287/200000)⟩, ⟨234, true, (79961/200000)⟩, ⟨78, true, (39093/100000)⟩, ⟨45, true, (306761/1000000)⟩, ⟨25, true, (225873/500000)⟩, ⟨279, true, (293163/1000000)⟩, ⟨268, true, (62969/500000)⟩, ⟨47, true, (120761/1000000)⟩, ⟨146, true, (246959/1000000)⟩, ⟨46, true, (188277/1000000)⟩, ⟨27, true, (132873/500000)⟩, ⟨256, true, (51051/250000)⟩, ⟨679, true, (154589/1000000)⟩, ⟨139, true, (26509/200000)⟩, ⟨36, true, (9829/62500)⟩, ⟨149, true, (53079/500000)⟩, ⟨15, true, (16103/125000)⟩, ⟨13, true, (418/3125)⟩, ⟨357, true, (50413/250000)⟩, ⟨356, true, (18807/100000)⟩, ⟨358, true, (57589/500000)⟩, ⟨239, true, (75281/200000)⟩, ⟨179, false, (332989/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 31, 33, 35, 36, 37, 38, 40, 43, 44, 45, 47, 48, 49, 51, 53, 54, 56, 58, 59, 60, 61, 62, 66, 67, 69, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [55, 6, 35, 74, 39, 36, 31], ⟨67, true, (39387/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,5, false⟩, [53, 24, 66, 49, 61, 21], ⟨56, false, (502743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [54, 25, 67, 50, 48, 47, 79], ⟨16, true, (117739/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [55, 26, 68, 51, 20, 30, 75], ⟨126, true, (295579/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [56, 27, 69, 52, 73, 46], ⟨136, true, (118819/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [57, 28, 70, 53, 58, 66], ⟨156, false, (105219/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [58, 17, 30, 53, 52, 51, 83], ⟨17, true, (14439/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [59, 18, 31, 54, 24, 34, 79], ⟨127, true, (64477/200000)⟩⟩]
def state57 : List Endpoint := [⟨127, true, (64477/200000)⟩, ⟨17, true, (14439/125000)⟩, ⟨156, false, (105219/200000)⟩, ⟨136, true, (118819/1000000)⟩, ⟨126, true, (295579/1000000)⟩, ⟨16, true, (117739/1000000)⟩, ⟨56, false, (502743/1000000)⟩, ⟨67, true, (39387/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [60, 19, 32, 55, 60], ⟨379, false, (86959/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 2,3, false⟩, [0, 50, 74, 76, 37, 59], ⟨236, true, (8427/50000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [1, 51, 75, 77, 57, 78], ⟨356, true, (95787/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [2, 52, 76, 78, 27, 73, 55], ⟨146, false, (364883/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,7, false⟩, [3, 53, 77, 79, 25, 22], ⟨167, false, (294539/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 1,9, false⟩, [4, 54, 78, 80, 38, 64], ⟨169, false, (197049/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [29, 26, 76, 78, 44, 43, 31], ⟨237, true, (429373/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [41, 56, 26, 17, 4, 83], ⟨357, true, (206589/1000000)⟩⟩]
def state58 : List Endpoint := [⟨357, true, (206589/1000000)⟩, ⟨237, true, (429373/1000000)⟩, ⟨169, false, (197049/500000)⟩, ⟨167, false, (294539/1000000)⟩, ⟨146, false, (364883/1000000)⟩, ⟨356, true, (95787/500000)⟩, ⟨236, true, (8427/50000)⟩, ⟨379, false, (86959/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 5,1, true⟩, [42, 57, 27, 18, 10, 77], ⟨157, false, (211671/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 1,9, false⟩, [43, 58, 28, 19, 35, 3], ⟨179, false, (9897/31250)⟩⟩, ⟨.polynomial 98, [61, 18, 7], ⟨35, true, (374883/500000)⟩⟩, ⟨.polynomial 1, [79, 97, 3], ⟨37, false, (288453/500000)⟩⟩, ⟨.polynomial 111, [63, 19, 87], ⟨37, true, (447199/1000000)⟩⟩, ⟨.polynomial 55, [59, 97, 27], ⟨48, true, (90947/200000)⟩⟩, ⟨.polynomial 107, [22, 98, 27], ⟨58, true, (361349/500000)⟩⟩, ⟨.polynomial 57, [13, 63, 12], ⟨235, true, (282159/500000)⟩⟩]
def state59 : List Endpoint := [⟨235, true, (282159/500000)⟩, ⟨58, true, (361349/500000)⟩, ⟨48, true, (90947/200000)⟩, ⟨37, true, (447199/1000000)⟩, ⟨37, false, (288453/500000)⟩, ⟨35, true, (374883/500000)⟩, ⟨179, false, (9897/31250)⟩, ⟨157, false, (211671/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 83, [97, 16, 36], ⟨125, true, (518659/1000000)⟩⟩, ⟨.polynomial 84, [98, 59, 36], ⟨259, true, (100541/200000)⟩⟩, ⟨.polynomial 112, [15, 21, 29], ⟨135, true, (7003/10000)⟩⟩, ⟨.polynomial 2, [79, 16, 92], ⟨569, false, (93683/200000)⟩⟩, ⟨.polynomial 3, [80, 12, 39], ⟨379, false, (214929/500000)⟩⟩, ⟨.polynomial 59, [24, 96, 30], ⟨137, true, (390591/1000000)⟩⟩, ⟨.polynomial 99, [94, 92, 42], ⟨145, true, (144637/500000)⟩⟩, ⟨.polynomial 113, [43, 33, 32], ⟨156, true, (97589/250000)⟩⟩]
def state60 : List Endpoint := [⟨156, true, (97589/250000)⟩, ⟨145, true, (144637/500000)⟩, ⟨137, true, (390591/1000000)⟩, ⟨379, false, (214929/500000)⟩, ⟨569, false, (93683/200000)⟩, ⟨135, true, (7003/10000)⟩, ⟨259, true, (100541/200000)⟩, ⟨125, true, (518659/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨156, true, (97589/250000)⟩, ⟨145, true, (144637/500000)⟩, ⟨137, true, (390591/1000000)⟩, ⟨379, false, (214929/500000)⟩, ⟨569, false, (93683/200000)⟩, ⟨135, true, (7003/10000)⟩, ⟨259, true, (100541/200000)⟩, ⟨125, true, (518659/1000000)⟩, ⟨235, true, (282159/500000)⟩, ⟨58, true, (361349/500000)⟩, ⟨48, true, (90947/200000)⟩, ⟨37, true, (447199/1000000)⟩, ⟨37, false, (288453/500000)⟩, ⟨35, true, (374883/500000)⟩, ⟨179, false, (9897/31250)⟩, ⟨157, false, (211671/1000000)⟩, ⟨357, true, (206589/1000000)⟩, ⟨237, true, (429373/1000000)⟩, ⟨167, false, (294539/1000000)⟩, ⟨146, false, (364883/1000000)⟩, ⟨17, true, (14439/125000)⟩, ⟨156, false, (105219/200000)⟩, ⟨126, true, (295579/1000000)⟩, ⟨16, true, (117739/1000000)⟩, ⟨56, false, (502743/1000000)⟩, ⟨56, true, (12529/31250)⟩, ⟨567, true, (10831/100000)⟩, ⟨127, false, (116707/200000)⟩, ⟨568, true, (22877/100000)⟩, ⟨468, true, (86729/500000)⟩, ⟨456, true, (68461/500000)⟩, ⟨126, false, (1043/2000)⟩, ⟨26, false, (49921/125000)⟩, ⟨179, true, (19439/200000)⟩, ⟨137, false, (551069/1000000)⟩, ⟨169, true, (55303/500000)⟩, ⟨134, false, (178029/250000)⟩, ⟨123, true, (79961/200000)⟩, ⟨69, true, (10511/50000)⟩, ⟨59, true, (37299/200000)⟩, ⟨39, true, (15597/62500)⟩, ⟨29, true, (127001/1000000)⟩, ⟨379, true, (340589/1000000)⟩, ⟨139, false, (112851/200000)⟩, ⟨45, true, (306761/1000000)⟩, ⟨25, true, (225873/500000)⟩, ⟨146, true, (246959/1000000)⟩, ⟨679, true, (154589/1000000)⟩, ⟨139, true, (26509/200000)⟩, ⟨358, true, (57589/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (52463386039/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 25, 26, 28, 29, 30, 32, 34, 36, 37, 38, 39, 40, 41, 42, 45, 46, 48, 49, 51, 52, 53, 54, 56, 57, 64, 65, 69, 73, 74, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 114, [4, 26, 47], ⟨579, false, (51379/250000)⟩⟩, ⟨.polynomial 8, [77, 50, 14, 72, 56], ⟨38, true, (106827/1000000)⟩⟩, ⟨.polynomial 62, [39, 51, 73, 7, 57], ⟨138, true, (147647/1000000)⟩⟩, ⟨.polynomial 12, [11, 51, 40, 69, 54], ⟨239, true, (401899/1000000)⟩⟩, ⟨.polynomial 85, [21, 67, 0, 69, 7], ⟨236, true, (89923/500000)⟩⟩, ⟨.polynomial 63, [73, 2, 72, 10, 41], ⟨358, true, (14633/125000)⟩⟩, ⟨.polynomial 14, [22, 69, 72, 71, 9], ⟨356, true, (97421/500000)⟩⟩, ⟨.polynomial 18, [81, 73, 46, 23, 65], ⟨579, true, (117593/1000000)⟩⟩]
def state61 : List Endpoint := [⟨579, true, (117593/1000000)⟩, ⟨356, true, (97421/500000)⟩, ⟨358, true, (14633/125000)⟩, ⟨236, true, (89923/500000)⟩, ⟨239, true, (401899/1000000)⟩, ⟨138, true, (147647/1000000)⟩, ⟨38, true, (106827/1000000)⟩, ⟨579, false, (51379/250000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 18, [66, 7, 82, 74, 24], ⟨59, false, (22381/40000)⟩⟩, ⟨.polynomial 19, [2, 1, 75, 35, 13], ⟨357, true, (41877/200000)⟩⟩, ⟨.polynomial 115, [85, 12, 30, 47, 37], ⟨13, true, (8837/62500)⟩⟩, ⟨.polynomial 20, [0, 70, 84, 16, 54], ⟨15, true, (69363/500000)⟩⟩, ⟨.polynomial 116, [35, 72, 32, 58, 30], ⟨14, true, (134027/1000000)⟩⟩, ⟨.polynomial 108, [59, 46, 73, 48, 31], ⟨149, true, (116417/1000000)⟩⟩, ⟨.polynomial 88, [39, 77, 52, 7, 18], ⟨36, true, (41761/250000)⟩⟩, ⟨.polynomial 117, [85, 15, 37, 45, 34], ⟨256, true, (26301/125000)⟩⟩]
def state62 : List Endpoint := [⟨256, true, (26301/125000)⟩, ⟨36, true, (41761/250000)⟩, ⟨149, true, (116417/1000000)⟩, ⟨14, true, (134027/1000000)⟩, ⟨15, true, (69363/500000)⟩, ⟨13, true, (8837/62500)⟩, ⟨357, true, (41877/200000)⟩, ⟨59, false, (22381/40000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 109, [9, 51, 79, 16, 20], ⟨136, true, (123509/1000000)⟩⟩, ⟨.polynomial 118, [91, 19, 37, 7, 29], ⟨157, true, (104889/1000000)⟩⟩, ⟨.polynomial 119, [30, 17, 92, 60, 8], ⟨79, false, (414971/1000000)⟩⟩, ⟨.polynomial 120, [60, 78, 92, 25, 10], ⟨129, true, (13083/125000)⟩⟩, ⟨.polynomial 24, [60, 79, 93, 86, 11], ⟨139, true, (15683/100000)⟩⟩, ⟨.polynomial 121, [6, 90, 86, 66, 32, 5, 76], ⟨67, true, (100693/500000)⟩⟩, ⟨.polynomial 89, [5, 91, 87, 29, 24, 6, 77], ⟨167, true, (37691/200000)⟩⟩, ⟨.polynomial 90, [88, 29, 65, 7, 86, 92, 78], ⟨679, true, (33749/200000)⟩⟩]
def state63 : List Endpoint := [⟨679, true, (33749/200000)⟩, ⟨167, true, (37691/200000)⟩, ⟨67, true, (100693/500000)⟩, ⟨139, true, (15683/100000)⟩, ⟨129, true, (13083/125000)⟩, ⟨79, false, (414971/1000000)⟩, ⟨157, true, (104889/1000000)⟩, ⟨136, true, (123509/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 28, [37, 4, 90, 99, 63, 61, 76], ⟨39, true, (130639/500000)⟩⟩, ⟨.polynomial 122, [15, 5, 17, 62, 67, 32, 75], ⟨127, true, (326139/1000000)⟩⟩, ⟨.polynomial 69, [94, 48, 27, 21, 31, 96, 62], ⟨256, true, (215777/1000000)⟩⟩, ⟨.polynomial 71, [71, 91, 88, 12, 37, 20, 84], ⟨346, true, (151359/1000000)⟩⟩, ⟨.polynomial 32, [73, 70, 97, 3, 102, 24, 78], ⟨27, true, (286239/1000000)⟩⟩, ⟨.polynomial 33, [105, 59, 42, 99, 74, 1, 84], ⟨46, true, (100159/500000)⟩⟩, ⟨.polynomial 100, [35, 100, 37, 2, 67, 60, 85], ⟨146, true, (32931/125000)⟩⟩, ⟨.polynomial 123, [18, 57, 91, 56, 51, 61, 52], ⟨47, true, (128529/1000000)⟩⟩]
def state64 : List Endpoint := [⟨47, true, (128529/1000000)⟩, ⟨146, true, (32931/125000)⟩, ⟨46, true, (100159/500000)⟩, ⟨27, true, (286239/1000000)⟩, ⟨346, true, (151359/1000000)⟩, ⟨256, true, (215777/1000000)⟩, ⟨127, true, (326139/1000000)⟩, ⟨39, true, (130639/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨47, true, (128529/1000000)⟩, ⟨146, true, (32931/125000)⟩, ⟨46, true, (100159/500000)⟩, ⟨27, true, (286239/1000000)⟩, ⟨346, true, (151359/1000000)⟩, ⟨256, true, (215777/1000000)⟩, ⟨127, true, (326139/1000000)⟩, ⟨679, true, (33749/200000)⟩, ⟨167, true, (37691/200000)⟩, ⟨67, true, (100693/500000)⟩, ⟨139, true, (15683/100000)⟩, ⟨129, true, (13083/125000)⟩, ⟨79, false, (414971/1000000)⟩, ⟨157, true, (104889/1000000)⟩, ⟨136, true, (123509/1000000)⟩, ⟨36, true, (41761/250000)⟩, ⟨149, true, (116417/1000000)⟩, ⟨15, true, (69363/500000)⟩, ⟨13, true, (8837/62500)⟩, ⟨357, true, (41877/200000)⟩, ⟨579, true, (117593/1000000)⟩, ⟨356, true, (97421/500000)⟩, ⟨358, true, (14633/125000)⟩, ⟨236, true, (89923/500000)⟩, ⟨38, true, (106827/1000000)⟩, ⟨156, true, (97589/250000)⟩, ⟨235, true, (282159/500000)⟩, ⟨58, true, (361349/500000)⟩, ⟨37, false, (288453/500000)⟩, ⟨179, false, (9897/31250)⟩, ⟨157, false, (211671/1000000)⟩, ⟨237, true, (429373/1000000)⟩, ⟨156, false, (105219/200000)⟩, ⟨56, false, (502743/1000000)⟩, ⟨567, true, (10831/100000)⟩, ⟨127, false, (116707/200000)⟩, ⟨568, true, (22877/100000)⟩, ⟨468, true, (86729/500000)⟩, ⟨126, false, (1043/2000)⟩, ⟨26, false, (49921/125000)⟩, ⟨137, false, (551069/1000000)⟩, ⟨379, true, (340589/1000000)⟩, ⟨25, true, (225873/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 27, 30, 32, 40, 41, 44, 46, 47, 49, 53, 56, 58, 59, 60, 61, 63, 64, 66, 74, 77, 82, 83, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 124, [65, 20, 11, 64, 63, 60, 30], ⟨29, true, (138511/1000000)⟩⟩, ⟨.polynomial 73, [23, 10, 28, 57, 25, 35, 50], ⟨678, true, (116779/1000000)⟩⟩, ⟨.polynomial 125, [68, 0, 33, 64, 5, 57, 30], ⟨268, true, (26837/200000)⟩⟩, ⟨.polynomial 126, [45, 52, 29], ⟨23, true, (139569/1000000)⟩⟩, ⟨.polynomial 127, [43, 37, 9], ⟨25, false, (343167/500000)⟩⟩, ⟨.polynomial 35, [8, 69, 65], ⟨25, true, (472239/1000000)⟩⟩, ⟨.polynomial 75, [55, 70, 25], ⟨37, false, (57411/100000)⟩⟩, ⟨.polynomial 36, [22, 16, 63], ⟨37, true, (46143/100000)⟩⟩]
def state65 : List Endpoint := [⟨37, true, (46143/100000)⟩, ⟨37, false, (57411/100000)⟩, ⟨25, true, (472239/1000000)⟩, ⟨25, false, (343167/500000)⟩, ⟨23, true, (139569/1000000)⟩, ⟨268, true, (26837/200000)⟩, ⟨678, true, (116779/1000000)⟩, ⟨29, true, (138511/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 96, [1, 20, 49], ⟨39, false, (162123/250000)⟩⟩, ⟨.polynomial 37, [9, 73, 62], ⟨45, true, (314529/1000000)⟩⟩, ⟨.polynomial 38, [12, 72, 47], ⟨48, true, (58347/125000)⟩⟩, ⟨.polynomial 39, [75, 20, 45], ⟨56, true, (50337/125000)⟩⟩, ⟨.polynomial 128, [0, 74, 48], ⟨58, true, (362233/500000)⟩⟩, ⟨.polynomial 77, [36, 74, 17], ⟨234, true, (84841/200000)⟩⟩, ⟨.polynomial 40, [37, 19, 35], ⟨235, true, (118093/200000)⟩⟩, ⟨.polynomial 78, [76, 12, 52], ⟨248, true, (400643/1000000)⟩⟩]
def state66 : List Endpoint := [⟨248, true, (400643/1000000)⟩, ⟨235, true, (118093/200000)⟩, ⟨234, true, (84841/200000)⟩, ⟨58, true, (362233/500000)⟩, ⟨56, true, (50337/125000)⟩, ⟨48, true, (58347/125000)⟩, ⟨45, true, (314529/1000000)⟩, ⟨39, false, (162123/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 129, [21, 54, 48], ⟨125, false, (415909/500000)⟩⟩, ⟨.polynomial 41, [77, 23, 30], ⟨125, true, (131007/250000)⟩⟩, ⟨.polynomial 79, [22, 32, 19], ⟨134, true, (134579/250000)⟩⟩, ⟨.polynomial 130, [40, 33, 44], ⟨135, true, (708707/1000000)⟩⟩, ⟨.polynomial 44, [41, 63, 74], ⟨569, false, (465147/1000000)⟩⟩, ⟨.polynomial 45, [40, 64, 41], ⟨379, false, (426011/1000000)⟩⟩, ⟨.polynomial 46, [36, 78, 30], ⟨137, true, (101241/250000)⟩⟩, ⟨.polynomial 103, [63, 64, 52], ⟨139, false, (32949/62500)⟩⟩]
def state67 : List Endpoint := [⟨139, false, (32949/62500)⟩, ⟨137, true, (101241/250000)⟩, ⟨379, false, (426011/1000000)⟩, ⟨569, false, (465147/1000000)⟩, ⟨135, true, (708707/1000000)⟩, ⟨134, true, (134579/250000)⟩, ⟨125, true, (131007/250000)⟩, ⟨125, false, (415909/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 47, [80, 78, 31], ⟨379, true, (70949/200000)⟩⟩, ⟨.polynomial 80, [78, 76, 38], ⟨145, true, (290889/1000000)⟩⟩, ⟨.polynomial 48, [60, 5, 33], ⟨579, false, (47023/250000)⟩⟩, ⟨.polynomial 48, [61, 47, 34], ⟨569, true, (49331/125000)⟩⟩, ⟨.polynomial 105, [20, 6], ⟨39, true, (10771/40000)⟩⟩, ⟨.polynomial 106, [1, 62], ⟨59, true, (100351/500000)⟩⟩, ⟨.polynomial 82, [18, 9], ⟨69, true, (109797/500000)⟩⟩, ⟨.polynomial 52, [17], ⟨123, true, (84841/200000)⟩⟩]
def state68 : List Endpoint := [⟨123, true, (84841/200000)⟩, ⟨69, true, (109797/500000)⟩, ⟨59, true, (100351/500000)⟩, ⟨39, true, (10771/40000)⟩, ⟨569, true, (49331/125000)⟩, ⟨579, false, (47023/250000)⟩, ⟨145, true, (290889/1000000)⟩, ⟨379, true, (70949/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨123, true, (84841/200000)⟩, ⟨69, true, (109797/500000)⟩, ⟨59, true, (100351/500000)⟩, ⟨39, true, (10771/40000)⟩, ⟨569, true, (49331/125000)⟩, ⟨579, false, (47023/250000)⟩, ⟨145, true, (290889/1000000)⟩, ⟨379, true, (70949/200000)⟩, ⟨139, false, (32949/62500)⟩, ⟨137, true, (101241/250000)⟩, ⟨135, true, (708707/1000000)⟩, ⟨134, true, (134579/250000)⟩, ⟨125, true, (131007/250000)⟩, ⟨125, false, (415909/500000)⟩, ⟨248, true, (400643/1000000)⟩, ⟨235, true, (118093/200000)⟩, ⟨234, true, (84841/200000)⟩, ⟨58, true, (362233/500000)⟩, ⟨48, true, (58347/125000)⟩, ⟨45, true, (314529/1000000)⟩, ⟨39, false, (162123/250000)⟩, ⟨37, true, (46143/100000)⟩, ⟨37, false, (57411/100000)⟩, ⟨25, true, (472239/1000000)⟩, ⟨25, false, (343167/500000)⟩, ⟨23, true, (139569/1000000)⟩, ⟨268, true, (26837/200000)⟩, ⟨29, true, (138511/1000000)⟩, ⟨47, true, (128529/1000000)⟩, ⟨27, true, (286239/1000000)⟩, ⟨346, true, (151359/1000000)⟩, ⟨127, true, (326139/1000000)⟩, ⟨679, true, (33749/200000)⟩, ⟨67, true, (100693/500000)⟩, ⟨139, true, (15683/100000)⟩, ⟨129, true, (13083/125000)⟩, ⟨36, true, (41761/250000)⟩, ⟨149, true, (116417/1000000)⟩, ⟨15, true, (69363/500000)⟩, ⟨13, true, (8837/62500)⟩, ⟨357, true, (41877/200000)⟩, ⟨356, true, (97421/500000)⟩, ⟨236, true, (89923/500000)⟩, ⟨56, false, (502743/1000000)⟩, ⟨567, true, (10831/100000)⟩, ⟨127, false, (116707/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 35, 36, 38, 39, 41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 65, 66, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 54, [6], ⟨134, false, (709111/1000000)⟩⟩, ⟨.polynomial 54, [12], ⟨145, false, (115421/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [26, 64, 67, 31, 20, 16, 57], ⟨478, true, (92667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [55, 43, 68, 24, 42, 50], ⟨137, false, (135083/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [56, 44, 69, 25, 42, 14], ⟨157, true, (108337/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [57, 45, 70, 26, 7, 64], ⟨579, true, (60791/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 46, 71, 27, 70, 40, 59], ⟨179, true, (24943/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,1, false⟩, [29, 65, 40, 43, 73, 56, 52], ⟨126, false, (64471/125000)⟩⟩]
def state69 : List Endpoint := [⟨126, false, (64471/125000)⟩, ⟨179, true, (24943/250000)⟩, ⟨579, true, (60791/500000)⟩, ⟨157, true, (108337/1000000)⟩, ⟨137, false, (135083/250000)⟩, ⟨478, true, (92667/500000)⟩, ⟨145, false, (115421/250000)⟩, ⟨134, false, (709111/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [30, 66, 41, 44, 47, 4], ⟨136, false, (240363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [31, 67, 42, 45, 28, 70, 65], ⟨456, true, (69793/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 68, 43, 46, 28, 70, 7], ⟨468, true, (180413/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,1, false⟩, [54, 55, 44, 76, 77, 24, 3], ⟨127, false, (574113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [55, 56, 45, 77, 51, 59, 3], ⟨137, false, (67441/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [56, 57, 46, 78, 32, 3], ⟨457, true, (46791/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [65, 44, 77, 56, 43, 35, 42], ⟨67, true, (211607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [66, 45, 78, 57, 27, 25, 21], ⟨156, true, (403231/1000000)⟩⟩]
def state70 : List Endpoint := [⟨156, true, (403231/1000000)⟩, ⟨67, true, (211607/1000000)⟩, ⟨457, true, (46791/500000)⟩, ⟨137, false, (67441/125000)⟩, ⟨127, false, (574113/1000000)⟩, ⟨468, true, (180413/1000000)⟩, ⟨456, true, (69793/500000)⟩, ⟨136, false, (240363/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 46, 79, 58, 78, 56, 2], ⟨567, true, (54779/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [68, 47, 80, 59, 48, 26, 71], ⟨167, true, (95213/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [66, 7, 44, 81, 41, 37, 35], ⟨56, true, (103851/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,1, true⟩, [65, 23, 76, 60, 19, 31, 54], ⟨126, true, (323933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,5, true⟩, [66, 24, 77, 61, 66], ⟨356, false, (265341/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [67, 25, 78, 62, 31, 55], ⟨136, true, (8007/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [68, 16, 29, 62, 47, 45, 49], ⟨27, true, (147953/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,5, false⟩, [69, 17, 30, 63, 75, 25], ⟨57, false, (82013/500000)⟩⟩]
def state71 : List Endpoint := [⟨57, false, (82013/500000)⟩, ⟨27, true, (147953/500000)⟩, ⟨136, true, (8007/62500)⟩, ⟨356, false, (265341/1000000)⟩, ⟨126, true, (323933/1000000)⟩, ⟨56, true, (103851/250000)⟩, ⟨167, true, (95213/500000)⟩, ⟨567, true, (54779/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨57, false, (82013/500000)⟩, ⟨27, true, (147953/500000)⟩, ⟨136, true, (8007/62500)⟩, ⟨356, false, (265341/1000000)⟩, ⟨126, true, (323933/1000000)⟩, ⟨56, true, (103851/250000)⟩, ⟨167, true, (95213/500000)⟩, ⟨567, true, (54779/500000)⟩, ⟨156, true, (403231/1000000)⟩, ⟨67, true, (211607/1000000)⟩, ⟨457, true, (46791/500000)⟩, ⟨137, false, (67441/125000)⟩, ⟨127, false, (574113/1000000)⟩, ⟨456, true, (69793/500000)⟩, ⟨179, true, (24943/250000)⟩, ⟨579, true, (60791/500000)⟩, ⟨157, true, (108337/1000000)⟩, ⟨145, false, (115421/250000)⟩, ⟨134, false, (709111/1000000)⟩, ⟨123, true, (84841/200000)⟩, ⟨69, true, (109797/500000)⟩, ⟨59, true, (100351/500000)⟩, ⟨39, true, (10771/40000)⟩, ⟨579, false, (47023/250000)⟩, ⟨379, true, (70949/200000)⟩, ⟨139, false, (32949/62500)⟩, ⟨125, false, (415909/500000)⟩, ⟨235, true, (118093/200000)⟩, ⟨234, true, (84841/200000)⟩, ⟨39, false, (162123/250000)⟩, ⟨29, true, (138511/1000000)⟩, ⟨679, true, (33749/200000)⟩, ⟨36, true, (41761/250000)⟩, ⟨149, true, (116417/1000000)⟩, ⟨15, true, (69363/500000)⟩, ⟨13, true, (8837/62500)⟩, ⟨357, true, (41877/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 31, 32, 37, 39, 40, 44, 51, 56, 60, 61, 62, 63, 64, 70, 71, 74, 76, 77, 78, 81, 82, 83, 86, 87, 88, 89, 90] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 15, 24, 36, 35, 34, 48], ⟨17, true, (24471/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [38, 16, 25, 37, 38], ⟨379, false, (211011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 5,1, true⟩, [39, 17, 26, 38, 40, 43], ⟨157, false, (7759/40000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,5, false⟩, [1, 34, 46, 47, 43, 3, 24], ⟨56, false, (48211/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 35, 47, 48, 40, 49], ⟨356, true, (49769/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,1, true⟩, [3, 36, 48, 49, 23, 47, 38], ⟨146, false, (350433/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,1, true⟩, [4, 37, 49, 50, 44, 3, 47], ⟨156, false, (128111/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,9, true⟩, [5, 38, 50, 51, 44, 30], ⟨569, false, (46257/100000)⟩⟩]
def state72 : List Endpoint := [⟨569, false, (46257/100000)⟩, ⟨156, false, (128111/250000)⟩, ⟨146, false, (350433/1000000)⟩, ⟨356, true, (49769/250000)⟩, ⟨56, false, (48211/100000)⟩, ⟨157, false, (7759/40000)⟩, ⟨379, false, (211011/500000)⟩, ⟨17, true, (24471/200000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [25, 24, 50, 18, 36, 35, 27], ⟨237, true, (91539/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [1, 40, 24, 16, 4, 54], ⟨357, true, (27087/125000)⟩⟩, ⟨.polynomial 0, [11, 59, 56], ⟨25, true, (240953/500000)⟩⟩, ⟨.polynomial 98, [43, 16, 6], ⟨35, true, (195381/250000)⟩⟩, ⟨.polynomial 1, [52, 61, 2], ⟨37, false, (566799/1000000)⟩⟩, ⟨.polynomial 111, [45, 22, 57], ⟨37, true, (471651/1000000)⟩⟩, ⟨.polynomial 131, [10, 63, 21], ⟨67, false, (4368/15625)⟩⟩, ⟨.polynomial 112, [10, 17, 23], ⟨135, true, (730419/1000000)⟩⟩]
def state73 : List Endpoint := [⟨135, true, (730419/1000000)⟩, ⟨67, false, (4368/15625)⟩, ⟨37, true, (471651/1000000)⟩, ⟨37, false, (566799/1000000)⟩, ⟨35, true, (195381/250000)⟩, ⟨25, true, (240953/500000)⟩, ⟨357, true, (27087/125000)⟩, ⟨237, true, (91539/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 2, [53, 11, 59], ⟨569, false, (460913/1000000)⟩⟩, ⟨.polynomial 3, [54, 7, 32], ⟨379, false, (414711/1000000)⟩⟩, ⟨.polynomial 3, [55, 8, 42], ⟨579, false, (45387/250000)⟩⟩, ⟨.polynomial 59, [21, 63, 25], ⟨137, true, (205769/500000)⟩⟩, ⟨.polynomial 132, [2, 64, 63], ⟨679, false, (228711/1000000)⟩⟩, ⟨.polynomial 113, [37, 28, 27], ⟨156, true, (408321/1000000)⟩⟩, ⟨.polynomial 114, [29, 37, 53], ⟨569, true, (79977/200000)⟩⟩, ⟨.polynomial 133, [11, 71, 58, 44, 52], ⟨15, true, (155837/1000000)⟩⟩]
def state74 : List Endpoint := [⟨15, true, (155837/1000000)⟩, ⟨569, true, (79977/200000)⟩, ⟨156, true, (408321/1000000)⟩, ⟨679, false, (228711/1000000)⟩, ⟨137, true, (205769/500000)⟩, ⟨579, false, (45387/250000)⟩, ⟨379, false, (414711/1000000)⟩, ⟨569, false, (460913/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 14, [14, 67, 69, 68, 6], ⟨356, true, (8169/40000)⟩⟩, ⟨.polynomial 134, [13, 32, 74, 0, 21], ⟨357, true, (108497/500000)⟩⟩, ⟨.polynomial 18, [66, 7, 75, 71, 0], ⟨59, false, (217941/500000)⟩⟩, ⟨.polynomial 66, [77, 11, 3, 46, 53], ⟨13, true, (32227/200000)⟩⟩, ⟨.polynomial 20, [0, 69, 76, 12, 53], ⟨15, true, (78639/500000)⟩⟩, ⟨.polynomial 88, [34, 72, 49, 4, 12], ⟨36, true, (45279/250000)⟩⟩, ⟨.polynomial 117, [77, 8, 34, 43, 24], ⟨256, true, (237393/1000000)⟩⟩, ⟨.polynomial 135, [75, 8, 74, 38, 10], ⟨356, true, (207153/1000000)⟩⟩]
def state75 : List Endpoint := [⟨356, true, (207153/1000000)⟩, ⟨256, true, (237393/1000000)⟩, ⟨36, true, (45279/250000)⟩, ⟨15, true, (78639/500000)⟩, ⟨13, true, (32227/200000)⟩, ⟨59, false, (217941/500000)⟩, ⟨357, true, (108497/500000)⟩, ⟨356, true, (8169/40000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨356, true, (207153/1000000)⟩, ⟨256, true, (237393/1000000)⟩, ⟨36, true, (45279/250000)⟩, ⟨15, true, (78639/500000)⟩, ⟨13, true, (32227/200000)⟩, ⟨59, false, (217941/500000)⟩, ⟨569, true, (79977/200000)⟩, ⟨679, false, (228711/1000000)⟩, ⟨137, true, (205769/500000)⟩, ⟨67, false, (4368/15625)⟩, ⟨37, true, (471651/1000000)⟩, ⟨37, false, (566799/1000000)⟩, ⟨25, true, (240953/500000)⟩, ⟨237, true, (91539/200000)⟩, ⟨156, false, (128111/250000)⟩, ⟨56, false, (48211/100000)⟩, ⟨17, true, (24471/200000)⟩, ⟨356, false, (265341/1000000)⟩, ⟨56, true, (103851/250000)⟩, ⟨567, true, (54779/500000)⟩, ⟨137, false, (67441/125000)⟩, ⟨127, false, (574113/1000000)⟩, ⟨179, true, (24943/250000)⟩, ⟨123, true, (84841/200000)⟩, ⟨39, true, (10771/40000)⟩, ⟨379, true, (70949/200000)⟩, ⟨29, true, (138511/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 9, 11, 12, 17, 18, 19, 21, 23, 25, 28, 31, 35, 37, 39, 43, 44, 46, 51, 54, 56, 62, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 135, [33, 6, 32, 19, 17], ⟨679, true, (35711/200000)⟩⟩, ⟨.polynomial 136, [11, 23, 17, 26, 21], ⟨79, true, (167669/1000000)⟩⟩, ⟨.polynomial 137, [39, 1, 0, 21, 11], ⟨579, true, (125111/1000000)⟩⟩, ⟨.polynomial 138, [36, 0, 28, 22, 10], ⟨357, true, (55201/250000)⟩⟩, ⟨.polynomial 24, [28, 35, 40, 38, 9], ⟨139, true, (51381/250000)⟩⟩, ⟨.polynomial 139, [1, 41, 2, 9, 30, 8, 32], ⟨17, true, (6407/50000)⟩⟩, ⟨.polynomial 140, [37, 16, 1, 43, 40, 0, 34], ⟨79, true, (173311/1000000)⟩⟩, ⟨.polynomial 141, [30, 0, 15, 33, 20, 43, 28], ⟨39, true, (150743/500000)⟩⟩]
def state76 : List Endpoint := [⟨39, true, (150743/500000)⟩, ⟨79, true, (173311/1000000)⟩, ⟨17, true, (6407/50000)⟩, ⟨139, true, (51381/250000)⟩, ⟨357, true, (55201/250000)⟩, ⟨579, true, (125111/1000000)⟩, ⟨79, true, (167669/1000000)⟩, ⟨679, true, (35711/200000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 121, [10, 43, 41, 20, 18, 9, 37], ⟨67, true, (28823/125000)⟩⟩, ⟨.polynomial 121, [11, 44, 42, 21, 19, 10, 18], ⟨235, true, (155273/250000)⟩⟩, ⟨.polynomial 142, [35, 22, 3, 0, 2, 45, 21], ⟨259, true, (8453/15625)⟩⟩, ⟨.polynomial 90, [44, 0, 36, 12, 43, 46, 40], ⟨679, true, (95071/500000)⟩⟩, ⟨.polynomial 143, [16, 18, 7, 30, 48, 12, 26], ⟨39, true, (16497/50000)⟩⟩, ⟨.polynomial 144, [15, 31, 13], ⟨35, true, (803673/1000000)⟩⟩, ⟨.polynomial 75, [44, 51, 10], ⟨37, false, (562691/1000000)⟩⟩, ⟨.polynomial 36, [17, 6, 48], ⟨37, true, (5047/10000)⟩⟩]
def state77 : List Endpoint := [⟨37, true, (5047/10000)⟩, ⟨37, false, (562691/1000000)⟩, ⟨35, true, (803673/1000000)⟩, ⟨39, true, (16497/50000)⟩, ⟨679, true, (95071/500000)⟩, ⟨259, true, (8453/15625)⟩, ⟨235, true, (155273/250000)⟩, ⟨67, true, (28823/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨37, true, (5047/10000)⟩, ⟨37, false, (562691/1000000)⟩, ⟨35, true, (803673/1000000)⟩, ⟨39, true, (16497/50000)⟩, ⟨679, true, (95071/500000)⟩, ⟨67, true, (28823/125000)⟩, ⟨357, true, (55201/250000)⟩, ⟨579, true, (125111/1000000)⟩, ⟨356, true, (207153/1000000)⟩, ⟨36, true, (45279/250000)⟩, ⟨56, false, (48211/100000)⟩, ⟨567, true, (54779/500000)⟩, ⟨359, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 7, 12, 13, 16, 18, 31, 35, 43, 46, 48, 49, 53] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 48, [11, 7, 4], ⟨569, true, (424811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, false⟩, [14, 7, 17, 1, 4, 13], ⟨379, false, (80057/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [3, 17, 7, 11, 5, 0], ⟨369, false, (28891/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [13, 14, 8, 19, 5, 11], ⟨357, true, (3478/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,9, false⟩, [14, 15, 9, 20, 7, 16, 1], ⟨379, false, (5999/15625)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,7, true⟩, [17, 4, 19, 13, 1, 0], ⟨367, false, (92421/1000000)⟩⟩]
def state78 : List Endpoint := [⟨367, false, (92421/1000000)⟩, ⟨379, false, (5999/15625)⟩, ⟨357, true, (3478/15625)⟩, ⟨369, false, (28891/250000)⟩, ⟨379, false, (80057/200000)⟩, ⟨569, true, (424811/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 21) (u := 0) (low := (93/1000)) (high := (92421/1000000))
    hstate78 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmmpp
