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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmm

/-! The scalar contradiction of the BC/FS route Rpmmmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,3,9) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmppmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-168331396393/2761000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((10863051806097/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((4740025864857/55220000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((33989989/393756250))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((354444092981/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((462265574987/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((3956425693903/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,3,9) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩]) ht7 (by rfl)
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: tb15
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (13892417/25100000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (5270608321/6300100000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (44601930313/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((44601930313/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 4 5 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (13892417/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((13892417/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (55341/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((55341/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (5270608321/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((5270608321/6300100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 1 9
def clause : Clause := [[(-1,[14, 359]), (-1,[149, 35]), (-1,[19, 345]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (1,[346, 28]), (-1,[246, 38]), (-1,[236, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 1 9 0 2 3 5
def clause : Clause := [[(1,[23, 159]), (-1,[235, 19]), (1,[35, 129]), (-1,[25, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [[(1,[345, 789]), (-1,[458, 379]), (-1,[358, 479]), (-1,[348, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(1,[46, 258]), (-1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 1 0 5 8 9
def clause : Clause := [[(-1,[58, 139]), (-1,[589, 13]), (1,[89, 135]), (-1,[59, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 9 3 5 1 8
def clause : Clause := [[(-1,[135, 489]), (1,[158, 349]), (-1,[138, 459]), (-1,[358, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (1,[46, 58]), (-1,[48, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 0 4 3 5 1 9
def clause : Clause := [[(1,[135, 49]), (-1,[159, 34]), (-1,[139, 45]), (-1,[359, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (1,[178, 346]), (-1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C142

namespace C143
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,4,5,6,8⟩
def clause : Clause := [[(-1,[145, 168]), (1,[146, 158]), (-1,[148, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 8 4 5 1 6
def clause : Clause := [[(-1,[145, 68]), (-1,[156, 48]), (1,[146, 58]), (-1,[456, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 5 7 4 1 6 8
def clause : Clause := [[(1,[146, 578]), (-1,[168, 457]), (-1,[468, 157]), (-1,[148, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(1,[135, 378]), (-1,[357, 138]), (-1,[358, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [[(-1,[15, 168]), (-1,[16, 158]), (1,[18, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨1,3,4,5,8⟩
def clause : Clause := [[(1,[134, 158]), (-1,[135, 148]), (-1,[138, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(1,[347, 178]), (-1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C92.terms (by simpa [C92.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 63, 73, 70, 19], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [71, 43, 68, 46, 18], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 2, [43, 37, 42, 41, 6], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 3, [47, 35, 45, 37, 10], ⟨148, true, (118193/1000000)⟩⟩, ⟨.polynomial 4, [49, 34, 48, 35, 7], ⟨349, true, (112841/500000)⟩⟩, ⟨.polynomial 5, [75, 53, 66, 59, 24], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [76, 37, 66, 51, 20], ⟨359, true, (297263/1000000)⟩⟩, ⟨.polynomial 7, [77, 32, 70, 0, 13], ⟨59, true, (105177/1000000)⟩⟩]
def state0 : List Endpoint := [⟨59, true, (105177/1000000)⟩, ⟨359, true, (297263/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨349, true, (112841/500000)⟩, ⟨148, true, (118193/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 33, 49, 39, 11], ⟨359, true, (89089/250000)⟩⟩, ⟨.polynomial 9, [8, 34, 65, 50, 13], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [54, 35, 47, 44, 16], ⟨149, true, (66921/500000)⟩⟩, ⟨.polynomial 11, [6, 34, 46, 42, 16], ⟨469, true, (118079/1000000)⟩⟩, ⟨.polynomial 12, [37, 81, 49, 74, 3, 71, 18], ⟨69, true, (17061/125000)⟩⟩, ⟨.polynomial 13, [38, 81, 50, 74, 4, 71, 19], ⟨79, true, (97017/1000000)⟩⟩, ⟨.polynomial 14, [78, 5, 3, 84, 70, 59, 20], ⟨49, true, (15689/100000)⟩⟩, ⟨.polynomial 15, [43, 85, 1, 60, 0, 9, 20], ⟨47, true, (128951/1000000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (128951/1000000)⟩, ⟨49, true, (15689/100000)⟩, ⟨79, true, (97017/1000000)⟩, ⟨69, true, (17061/125000)⟩, ⟨469, true, (118079/1000000)⟩, ⟨149, true, (66921/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨359, true, (89089/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 14, 71, 57, 73, 13, 32], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 17, [38, 62, 45, 58, 6, 11, 22], ⟨147, true, (62139/500000)⟩⟩, ⟨.polynomial 18, [83, 55, 49, 17, 10, 62, 24], ⟨49, true, (173503/1000000)⟩⟩, ⟨.polynomial 19, [93, 1, 67, 83, 80, 70, 22], ⟨27, true, (143843/1000000)⟩⟩, ⟨.polynomial 20, [90, 49, 18, 4, 87, 53, 33], ⟨347, true, (7537/62500)⟩⟩, ⟨.polynomial 21, [91, 49, 13, 0, 87, 54, 26], ⟨47, true, (137017/1000000)⟩⟩, ⟨.polynomial 22, [63, 51, 60, 55, 20, 4, 23], ⟨347, true, (5011/40000)⟩⟩, ⟨.polynomial 23, [64, 51, 48, 0, 60, 56, 28], ⟨147, true, (27129/200000)⟩⟩]
def state2 : List Endpoint := [⟨147, true, (27129/200000)⟩, ⟨347, true, (5011/40000)⟩, ⟨47, true, (137017/1000000)⟩, ⟨347, true, (7537/62500)⟩, ⟨27, true, (143843/1000000)⟩, ⟨49, true, (173503/1000000)⟩, ⟨147, true, (62139/500000)⟩, ⟨168, true, (50033/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [86, 52, 48, 5, 85, 12, 26], ⟨67, true, (22047/200000)⟩⟩, ⟨.polynomial 25, [52, 53, 49, 14, 51, 13, 27], ⟨167, true, (25643/250000)⟩⟩, ⟨.polynomial 26, [23, 82, 88, 63, 95, 51, 42], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 27, [72, 48, 68, 55, 71, 49, 30], ⟨379, true, (25083/125000)⟩⟩, ⟨.polynomial 28, [8, 89, 76], ⟨25, true, (329843/1000000)⟩⟩, ⟨.polynomial 29, [98, 4, 65], ⟨37, true, (59247/200000)⟩⟩, ⟨.polynomial 30, [99, 17, 65], ⟨39, true, (40311/125000)⟩⟩, ⟨.polynomial 31, [9, 92, 64], ⟨45, true, (323017/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (323017/1000000)⟩, ⟨39, true, (40311/125000)⟩, ⟨37, true, (59247/200000)⟩, ⟨25, true, (329843/1000000)⟩, ⟨379, true, (25083/125000)⟩, ⟨169, true, (7037/62500)⟩, ⟨167, true, (25643/250000)⟩, ⟨67, true, (22047/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (323017/1000000)⟩, ⟨39, true, (40311/125000)⟩, ⟨37, true, (59247/200000)⟩, ⟨25, true, (329843/1000000)⟩, ⟨379, true, (25083/125000)⟩, ⟨169, true, (7037/62500)⟩, ⟨167, true, (25643/250000)⟩, ⟨67, true, (22047/200000)⟩, ⟨147, true, (27129/200000)⟩, ⟨47, true, (137017/1000000)⟩, ⟨27, true, (143843/1000000)⟩, ⟨168, true, (50033/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (118193/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (5270608321/6300100000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 22, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 67, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 93, 96, 99, 101, 102, 103, 104, 105, 107, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [60, 7, 36], ⟨56, true, (59247/200000)⟩⟩, ⟨.polynomial 33, [58, 54, 16], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 34, [15, 6, 37], ⟨359, true, (424807/1000000)⟩⟩, ⟨.polynomial 35, [47, 46, 8], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 36, [46, 12, 42], ⟨145, true, (64329/200000)⟩⟩, ⟨.polynomial 37, [43, 41, 11], ⟨156, true, (72143/250000)⟩⟩, ⟨.polynomial 38, [5, 35], ⟨46, true, (24107/250000)⟩⟩, ⟨.polynomial 39, [5, 33], ⟨234, true, (51617/500000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (51617/500000)⟩, ⟨46, true, (24107/250000)⟩, ⟨156, true, (72143/250000)⟩, ⟨145, true, (64329/200000)⟩, ⟨139, true, (9331/31250)⟩, ⟨359, true, (424807/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨56, true, (59247/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [20], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 41, [4], ⟨134, false, (135671/200000)⟩⟩, ⟨.polynomial 42, [55], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 43, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 44, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [47, 67, 6, 79, 46, 42], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 68, 7, 80, 76, 70, 60], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [48, 67, 75, 25, 49, 41], ⟨247, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (135671/200000)⟩, ⟨13, true, (21567/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [49, 68, 76, 26, 80, 14], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [49, 67, 75, 83, 78, 72, 31], ⟨146, true, (150619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 33, 17, 81, 77, 14, 55], ⟨169, true, (32497/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 2, 79, 21, 78, 15, 56], ⟨179, true, (57407/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [47, 35, 73, 77, 87, 11, 32], ⟨16, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 3, 65, 68, 90, 89, 88], ⟨26, true, (118499/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 3, 65, 66, 67, 19], ⟨356, true, (30159/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [43, 4, 66, 67, 72, 18, 63], ⟨456, true, (171169/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (171169/1000000)⟩, ⟨356, true, (30159/200000)⟩, ⟨26, true, (118499/1000000)⟩, ⟨16, true, (12083/125000)⟩, ⟨179, true, (57407/500000)⟩, ⟨169, true, (32497/200000)⟩, ⟨146, true, (150619/1000000)⟩, ⟨357, true, (34071/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [44, 5, 67, 68, 46, 61], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [44, 63, 33, 67, 93, 28, 92], ⟨27, true, (44717/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [45, 64, 34, 68, 19, 25, 5], ⟨67, true, (143553/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [45, 62, 66, 69, 92, 91, 28], ⟨37, true, (183789/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [46, 63, 67, 70, 76, 73, 24], ⟨137, true, (399293/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [47, 64, 68, 71, 76, 6, 72], ⟨367, true, (20833/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [48, 65, 69, 72, 12, 24, 11], ⟨167, true, (179563/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 0, 67, 69, 80, 79, 78], ⟨347, true, (15083/100000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (15083/100000)⟩, ⟨167, true, (179563/1000000)⟩, ⟨367, true, (20833/200000)⟩, ⟨137, true, (399293/1000000)⟩, ⟨37, true, (183789/500000)⟩, ⟨67, true, (143553/1000000)⟩, ⟨27, true, (44717/250000)⟩, ⟨156, false, (627687/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [96, 61], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 46, [97, 63], ⟨58, true, (24029/62500)⟩⟩, ⟨.polynomial 47, [30, 24], ⟨149, true, (153859/1000000)⟩⟩, ⟨.polynomial 48, [9, 95, 87], ⟨25, true, (91217/250000)⟩⟩, ⟨.polynomial 49, [14, 94, 86], ⟨28, true, (304499/1000000)⟩⟩, ⟨.polynomial 50, [100, 95, 22], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 51, [98, 11, 74], ⟨56, true, (329553/1000000)⟩⟩, ⟨.polynomial 52, [96, 92, 16], ⟨235, true, (67359/200000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (67359/200000)⟩, ⟨56, true, (329553/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨28, true, (304499/1000000)⟩, ⟨25, true, (91217/250000)⟩, ⟨149, true, (153859/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (67359/200000)⟩, ⟨56, true, (329553/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨28, true, (304499/1000000)⟩, ⟨25, true, (91217/250000)⟩, ⟨149, true, (153859/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (15083/100000)⟩, ⟨167, true, (179563/1000000)⟩, ⟨367, true, (20833/200000)⟩, ⟨137, true, (399293/1000000)⟩, ⟨37, true, (183789/500000)⟩, ⟨456, true, (171169/1000000)⟩, ⟨26, true, (118499/1000000)⟩, ⟨16, true, (12083/125000)⟩, ⟨179, true, (57407/500000)⟩, ⟨169, true, (32497/200000)⟩, ⟨357, true, (34071/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (135671/200000)⟩, ⟨234, true, (51617/500000)⟩, ⟨145, true, (64329/200000)⟩, ⟨45, true, (323017/1000000)⟩, ⟨379, true, (25083/125000)⟩, ⟨47, true, (137017/1000000)⟩, ⟨168, true, (50033/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (5270608321/6300100000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 40, 44, 49, 51, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 107, 109] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 53, [70, 64, 10], ⟨237, true, (58033/200000)⟩⟩, ⟨.polynomial 54, [68, 67, 14], ⟨245, true, (357169/1000000)⟩⟩, ⟨.polynomial 55, [20, 31, 52], ⟨359, true, (107487/250000)⟩⟩, ⟨.polynomial 56, [62, 23, 34], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 57, [63, 62, 21], ⟨139, true, (69697/200000)⟩⟩, ⟨.polynomial 58, [58, 56, 14], ⟨156, true, (365563/1000000)⟩⟩, ⟨.polynomial 0, [83, 38, 82, 81, 54], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 59, [83, 13, 10, 39, 55], ⟨18, true, (49703/500000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (49703/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (365563/1000000)⟩, ⟨139, true, (69697/200000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (107487/250000)⟩, ⟨245, true, (357169/1000000)⟩, ⟨237, true, (58033/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 60, [85, 68, 1, 8, 54], ⟨123, true, (115163/1000000)⟩⟩, ⟨.polynomial 61, [84, 4, 2, 6, 48], ⟨39, true, (16447/50000)⟩⟩, ⟨.polynomial 62, [73, 6, 71, 70, 35], ⟨358, true, (9487/62500)⟩⟩, ⟨.polynomial 63, [74, 6, 73, 8, 50], ⟨349, true, (51459/200000)⟩⟩, ⟨.polynomial 2, [72, 70, 9, 71, 49], ⟨356, true, (2367/15625)⟩⟩, ⟨.polynomial 64, [20, 69, 41, 74, 37], ⟨48, true, (98159/500000)⟩⟩, ⟨.polynomial 65, [40, 70, 12, 75, 38], ⟨248, true, (69963/500000)⟩⟩, ⟨.polynomial 3, [77, 71, 76, 42, 39], ⟨148, true, (28343/125000)⟩⟩]
def state10 : List Endpoint := [⟨148, true, (28343/125000)⟩, ⟨248, true, (69963/500000)⟩, ⟨48, true, (98159/500000)⟩, ⟨356, true, (2367/15625)⟩, ⟨349, true, (51459/200000)⟩, ⟨358, true, (9487/62500)⟩, ⟨39, true, (16447/50000)⟩, ⟨123, true, (115163/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 66, [77, 71, 4, 72, 40], ⟨489, true, (162991/1000000)⟩⟩, ⟨.polynomial 5, [92, 82, 90, 17, 65], ⟨357, true, (138933/1000000)⟩⟩, ⟨.polynomial 7, [93, 70, 50, 15, 57], ⟨59, true, (126533/1000000)⟩⟩, ⟨.polynomial 67, [79, 75, 8, 46, 53], ⟨345, true, (67533/500000)⟩⟩, ⟨.polynomial 68, [96, 25, 92, 88, 60], ⟨14, true, (48589/500000)⟩⟩, ⟨.polynomial 9, [14, 73, 93, 81, 58], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 10, [84, 74, 17, 49, 61], ⟨149, true, (34583/200000)⟩⟩, ⟨.polynomial 69, [19, 0, 18, 7, 48], ⟨189, true, (12237/62500)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (12237/62500)⟩, ⟨149, true, (34583/200000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (48589/500000)⟩, ⟨345, true, (67533/500000)⟩, ⟨59, true, (126533/1000000)⟩, ⟨357, true, (138933/1000000)⟩, ⟨489, true, (162991/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 70, [77, 101, 35, 28, 6, 100, 63], ⟨27, true, (190827/1000000)⟩⟩, ⟨.polynomial 71, [16, 98, 36, 29, 24, 3, 71], ⟨127, true, (8569/40000)⟩⟩, ⟨.polynomial 72, [10, 101, 22, 54, 87, 4, 51], ⟨58, true, (394949/1000000)⟩⟩, ⟨.polynomial 73, [25, 98, 83, 41, 12, 28, 68], ⟨46, true, (26999/250000)⟩⟩, ⟨.polynomial 12, [80, 102, 23, 29, 25, 43, 67], ⟨69, true, (188311/1000000)⟩⟩, ⟨.polynomial 74, [85, 41, 18, 59, 90, 102, 53], ⟨78, true, (207947/1000000)⟩⟩, ⟨.polynomial 75, [56, 101, 97, 32, 100, 16, 77], ⟨346, true, (9753/100000)⟩⟩, ⟨.polynomial 76, [83, 33, 26, 4, 28, 23, 70], ⟨89, true, (59513/250000)⟩⟩]
def state12 : List Endpoint := [⟨89, true, (59513/250000)⟩, ⟨346, true, (9753/100000)⟩, ⟨78, true, (207947/1000000)⟩, ⟨69, true, (188311/1000000)⟩, ⟨46, true, (26999/250000)⟩, ⟨58, true, (394949/1000000)⟩, ⟨127, true, (8569/40000)⟩, ⟨27, true, (190827/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 77, [88, 102, 21, 99, 93, 98, 56], ⟨268, true, (51331/500000)⟩⟩, ⟨.polynomial 21, [108, 87, 14, 41, 23, 90, 71], ⟨47, true, (75843/500000)⟩⟩, ⟨.polynomial 23, [94, 88, 86, 42, 29, 91, 72], ⟨147, true, (147383/1000000)⟩⟩, ⟨.polynomial 78, [19, 22, 31, 48, 96, 29, 60], ⟨568, true, (179261/1000000)⟩⟩, ⟨.polynomial 79, [20, 18, 32, 93, 97, 89, 61], ⟨578, true, (25461/250000)⟩⟩, ⟨.polynomial 80, [93, 48, 26, 2, 98, 90, 61], ⟨178, true, (27841/125000)⟩⟩, ⟨.polynomial 81, [38, 110, 42, 33, 61, 60, 84], ⟨129, true, (22013/200000)⟩⟩, ⟨.polynomial 82, [99, 110, 17, 59, 32, 3, 85], ⟨168, true, (55151/500000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (55151/500000)⟩, ⟨129, true, (22013/200000)⟩, ⟨178, true, (27841/125000)⟩, ⟨578, true, (25461/250000)⟩, ⟨568, true, (179261/1000000)⟩, ⟨147, true, (147383/1000000)⟩, ⟨47, true, (75843/500000)⟩, ⟨268, true, (51331/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 83, [115, 56, 18, 69, 33, 90, 79], ⟨79, true, (1017/8000)⟩⟩, ⟨.polynomial 27, [21, 57, 101, 95, 103, 91, 77], ⟨379, true, (207651/1000000)⟩⟩, ⟨.polynomial 84, [98, 0, 31, 96, 103, 92, 66], ⟨789, true, (137507/1000000)⟩⟩, ⟨.polynomial 85, [57, 15, 110], ⟨24, true, (63899/200000)⟩⟩, ⟨.polynomial 28, [19, 117, 109], ⟨25, true, (376827/1000000)⟩⟩, ⟨.polynomial 30, [119, 16, 103], ⟨39, true, (374311/1000000)⟩⟩, ⟨.polynomial 31, [12, 119, 103], ⟨45, true, (168843/500000)⟩⟩, ⟨.polynomial 86, [120, 17, 10], ⟨58, true, (402791/1000000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (402791/1000000)⟩, ⟨45, true, (168843/500000)⟩, ⟨39, true, (374311/1000000)⟩, ⟨25, true, (376827/1000000)⟩, ⟨24, true, (63899/200000)⟩, ⟨789, true, (137507/1000000)⟩, ⟨379, true, (207651/1000000)⟩, ⟨79, true, (1017/8000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨58, true, (402791/1000000)⟩, ⟨45, true, (168843/500000)⟩, ⟨39, true, (374311/1000000)⟩, ⟨25, true, (376827/1000000)⟩, ⟨24, true, (63899/200000)⟩, ⟨789, true, (137507/1000000)⟩, ⟨379, true, (207651/1000000)⟩, ⟨79, true, (1017/8000)⟩, ⟨168, true, (55151/500000)⟩, ⟨129, true, (22013/200000)⟩, ⟨178, true, (27841/125000)⟩, ⟨578, true, (25461/250000)⟩, ⟨568, true, (179261/1000000)⟩, ⟨147, true, (147383/1000000)⟩, ⟨47, true, (75843/500000)⟩, ⟨268, true, (51331/500000)⟩, ⟨89, true, (59513/250000)⟩, ⟨346, true, (9753/100000)⟩, ⟨69, true, (188311/1000000)⟩, ⟨46, true, (26999/250000)⟩, ⟨127, true, (8569/40000)⟩, ⟨27, true, (190827/1000000)⟩, ⟨189, true, (12237/62500)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (48589/500000)⟩, ⟨345, true, (67533/500000)⟩, ⟨357, true, (138933/1000000)⟩, ⟨489, true, (162991/1000000)⟩, ⟨148, true, (28343/125000)⟩, ⟨48, true, (98159/500000)⟩, ⟨356, true, (2367/15625)⟩, ⟨358, true, (9487/62500)⟩, ⟨156, true, (365563/1000000)⟩, ⟨139, true, (69697/200000)⟩, ⟨245, true, (357169/1000000)⟩, ⟨237, true, (58033/200000)⟩, ⟨56, true, (329553/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨167, true, (179563/1000000)⟩, ⟨367, true, (20833/200000)⟩, ⟨137, true, (399293/1000000)⟩, ⟨37, true, (183789/500000)⟩, ⟨26, true, (118499/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (5270608321/6300100000)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 37, 42, 43, 46, 47, 49, 50, 55, 57, 58, 59, 60, 62, 67, 69, 70, 71, 72, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 33, [84, 80, 30], ⟨235, true, (21093/62500)⟩⟩, ⟨.polynomial 87, [80, 21, 69], ⟨125, true, (16009/40000)⟩⟩, ⟨.polynomial 88, [82, 17, 14], ⟨258, true, (374923/1000000)⟩⟩, ⟨.polynomial 34, [29, 9, 68], ⟨359, true, (13737/31250)⟩⟩, ⟨.polynomial 36, [76, 17, 72], ⟨145, true, (333383/1000000)⟩⟩, ⟨.polynomial 89, [73, 16, 15], ⟨158, true, (104393/250000)⟩⟩, ⟨.polynomial 90, [17, 71, 11], ⟨589, true, (332351/1000000)⟩⟩, ⟨.polynomial 91, [42, 51], ⟨234, true, (120831/1000000)⟩⟩]
def state15 : List Endpoint := [⟨234, true, (120831/1000000)⟩, ⟨589, true, (332351/1000000)⟩, ⟨158, true, (104393/250000)⟩, ⟨145, true, (333383/1000000)⟩, ⟨359, true, (13737/31250)⟩, ⟨258, true, (374923/1000000)⟩, ⟨125, true, (16009/40000)⟩, ⟨235, true, (21093/62500)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 92, [0], ⟨123, true, (120831/1000000)⟩⟩, ⟨.polynomial 40, [32], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 41, [5], ⟨134, false, (666617/1000000)⟩⟩, ⟨.polynomial 42, [36], ⟨135, false, (432467/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 93, 31, 55, 49, 95, 88], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 92, 100, 34, 102, 12], ⟨357, true, (69513/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [77, 93, 101, 35, 4, 5, 2], ⟨137, false, (300461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [78, 94, 102, 36, 16, 49], ⟨457, true, (46827/500000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (46827/500000)⟩, ⟨137, false, (300461/500000)⟩, ⟨357, true, (69513/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (432467/500000)⟩, ⟨134, false, (666617/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (120831/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [79, 95, 103, 37, 16, 13], ⟨578, true, (52411/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 32, 102, 60, 41, 99, 45], ⟨146, true, (88363/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 48, 54, 106, 104, 51, 85], ⟨169, true, (189059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 5, 106, 61, 105, 52, 86], ⟨179, true, (30027/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [80, 7, 105, 108, 27, 26, 25], ⟨679, true, (141813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [79, 51, 101, 105, 111, 11, 44], ⟨16, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [79, 90, 42, 101, 14, 47, 99], ⟨347, true, (9889/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 5, 97, 40, 114, 27, 113], ⟨26, true, (62299/500000)⟩⟩]
def state17 : List Endpoint := [⟨26, true, (62299/500000)⟩, ⟨347, true, (9889/62500)⟩, ⟨16, true, (96731/1000000)⟩, ⟨679, true, (141813/1000000)⟩, ⟨179, true, (30027/250000)⟩, ⟨169, true, (189059/1000000)⟩, ⟨146, true, (88363/500000)⟩, ⟨578, true, (52411/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 56, 98, 54, 113, 14], ⟨36, true, (46777/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 93, 66, 11, 116, 28, 115], ⟨27, true, (224027/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [80, 91, 32, 12, 16, 49, 112], ⟨17, true, (99031/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 66, 67, 101, 104, 4], ⟨346, true, (12257/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [81, 9, 101, 102, 103, 24], ⟨356, true, (152787/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [82, 10, 102, 103, 54, 24, 99], ⟨456, true, (36239/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [83, 11, 103, 104, 106, 58, 57], ⟨468, true, (120459/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [84, 12, 104, 105, 19, 98], ⟨156, false, (154811/250000)⟩⟩]
def state18 : List Endpoint := [⟨156, false, (154811/250000)⟩, ⟨468, true, (120459/1000000)⟩, ⟨456, true, (36239/200000)⟩, ⟨356, true, (152787/1000000)⟩, ⟨346, true, (12257/125000)⟩, ⟨17, true, (99031/1000000)⟩, ⟨27, true, (224027/1000000)⟩, ⟨36, true, (46777/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨156, false, (154811/250000)⟩, ⟨468, true, (120459/1000000)⟩, ⟨456, true, (36239/200000)⟩, ⟨356, true, (152787/1000000)⟩, ⟨346, true, (12257/125000)⟩, ⟨17, true, (99031/1000000)⟩, ⟨27, true, (224027/1000000)⟩, ⟨36, true, (46777/500000)⟩, ⟨26, true, (62299/500000)⟩, ⟨16, true, (96731/1000000)⟩, ⟨679, true, (141813/1000000)⟩, ⟨179, true, (30027/250000)⟩, ⟨169, true, (189059/1000000)⟩, ⟨146, true, (88363/500000)⟩, ⟨578, true, (52411/500000)⟩, ⟨457, true, (46827/500000)⟩, ⟨357, true, (69513/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (432467/500000)⟩, ⟨134, false, (666617/1000000)⟩, ⟨123, true, (120831/1000000)⟩, ⟨589, true, (332351/1000000)⟩, ⟨158, true, (104393/250000)⟩, ⟨125, true, (16009/40000)⟩, ⟨58, true, (402791/1000000)⟩, ⟨39, true, (374311/1000000)⟩, ⟨789, true, (137507/1000000)⟩, ⟨379, true, (207651/1000000)⟩, ⟨168, true, (55151/500000)⟩, ⟨129, true, (22013/200000)⟩, ⟨147, true, (147383/1000000)⟩, ⟨47, true, (75843/500000)⟩, ⟨268, true, (51331/500000)⟩, ⟨89, true, (59513/250000)⟩, ⟨69, true, (188311/1000000)⟩, ⟨46, true, (26999/250000)⟩, ⟨189, true, (12237/62500)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (67533/500000)⟩, ⟨148, true, (28343/125000)⟩, ⟨48, true, (98159/500000)⟩, ⟨358, true, (9487/62500)⟩, ⟨156, true, (365563/1000000)⟩, ⟨139, true, (69697/200000)⟩, ⟨56, true, (329553/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 30, 32, 34, 37, 38, 40, 41, 45, 46, 47, 48, 50, 51, 54, 55, 57, 60, 61, 63, 64, 65, 68, 70, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [55, 12, 70, 71, 41, 22, 21], ⟨568, true, (4239/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [54, 65, 69, 16, 46, 86, 26], ⟨37, true, (202309/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [55, 66, 70, 17, 37, 46, 36], ⟨67, true, (83213/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [56, 67, 71, 18, 43, 27, 36], ⟨78, true, (244327/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [57, 68, 72, 19, 83, 27, 33], ⟨127, true, (45371/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [58, 69, 73, 20, 79, 77, 48], ⟨137, true, (429907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [59, 70, 74, 21, 19, 48, 18], ⟨167, true, (26951/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [60, 71, 75, 22, 46, 29, 43], ⟨178, true, (244619/1000000)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (244619/1000000)⟩, ⟨167, true, (26951/125000)⟩, ⟨137, true, (429907/1000000)⟩, ⟨127, true, (45371/200000)⟩, ⟨78, true, (244327/1000000)⟩, ⟨67, true, (83213/500000)⟩, ⟨37, true, (202309/500000)⟩, ⟨568, true, (4239/20000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 1, 73, 75, 46, 82, 12], ⟨347, true, (39989/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 2, 74, 76, 78, 48, 10], ⟨478, true, (117209/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 36, 74, 24, 13, 27, 80], ⟨367, true, (108349/1000000)⟩⟩, ⟨.polynomial 47, [54, 30], ⟨149, true, (182491/1000000)⟩⟩, ⟨.polynomial 48, [18, 96, 88], ⟨25, true, (410027/1000000)⟩⟩, ⟨.polynomial 93, [20, 47, 83], ⟨39, true, (74973/200000)⟩⟩, ⟨.polynomial 94, [45, 98, 29], ⟨45, true, (16917/50000)⟩⟩, ⟨.polynomial 51, [99, 12, 80], ⟨56, true, (176213/500000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (176213/500000)⟩, ⟨45, true, (16917/50000)⟩, ⟨39, true, (74973/200000)⟩, ⟨25, true, (410027/1000000)⟩, ⟨149, true, (182491/1000000)⟩, ⟨367, true, (108349/1000000)⟩, ⟨478, true, (117209/1000000)⟩, ⟨347, true, (39989/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 95, [100, 12, 30], ⟨58, true, (442149/1000000)⟩⟩, ⟨.polynomial 52, [98, 94, 20], ⟨235, true, (338787/1000000)⟩⟩, ⟨.polynomial 53, [99, 93, 7], ⟨237, true, (294349/1000000)⟩⟩, ⟨.polynomial 54, [97, 96, 21], ⟨245, true, (73439/200000)⟩⟩, ⟨.polynomial 96, [96, 15, 87], ⟨125, true, (82571/200000)⟩⟩, ⟨.polynomial 97, [98, 53, 20], ⟨258, true, (101903/250000)⟩⟩, ⟨.polynomial 55, [38, 49, 86], ⟨359, true, (439677/1000000)⟩⟩, ⟨.polynomial 56, [94, 40, 51], ⟨138, true, (1299/4000)⟩⟩]
def state21 : List Endpoint := [⟨138, true, (1299/4000)⟩, ⟨359, true, (439677/1000000)⟩, ⟨258, true, (101903/250000)⟩, ⟨125, true, (82571/200000)⟩, ⟨245, true, (73439/200000)⟩, ⟨237, true, (294349/1000000)⟩, ⟨235, true, (338787/1000000)⟩, ⟨58, true, (442149/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [95, 94, 36], ⟨139, true, (375059/1000000)⟩⟩, ⟨.polynomial 98, [40, 55, 92], ⟨145, true, (334037/1000000)⟩⟩, ⟨.polynomial 99, [41, 94, 90], ⟨459, true, (139827/500000)⟩⟩, ⟨.polynomial 58, [94, 92, 20], ⟨156, true, (50201/125000)⟩⟩, ⟨.polynomial 100, [95, 42, 20], ⟨158, true, (442441/1000000)⟩⟩, ⟨.polynomial 101, [94, 93, 39], ⟨569, true, (327813/1000000)⟩⟩, ⟨.polynomial 102, [44, 94, 56], ⟨589, true, (335329/1000000)⟩⟩, ⟨.polynomial 0, [118, 68, 117, 116, 93], ⟨13, true, (108109/1000000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨589, true, (335329/1000000)⟩, ⟨569, true, (327813/1000000)⟩, ⟨158, true, (442441/1000000)⟩, ⟨156, true, (50201/125000)⟩, ⟨459, true, (139827/500000)⟩, ⟨145, true, (334037/1000000)⟩, ⟨139, true, (375059/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨13, true, (108109/1000000)⟩, ⟨589, true, (335329/1000000)⟩, ⟨569, true, (327813/1000000)⟩, ⟨158, true, (442441/1000000)⟩, ⟨156, true, (50201/125000)⟩, ⟨459, true, (139827/500000)⟩, ⟨145, true, (334037/1000000)⟩, ⟨139, true, (375059/1000000)⟩, ⟨138, true, (1299/4000)⟩, ⟨359, true, (439677/1000000)⟩, ⟨258, true, (101903/250000)⟩, ⟨125, true, (82571/200000)⟩, ⟨245, true, (73439/200000)⟩, ⟨237, true, (294349/1000000)⟩, ⟨235, true, (338787/1000000)⟩, ⟨58, true, (442149/1000000)⟩, ⟨56, true, (176213/500000)⟩, ⟨45, true, (16917/50000)⟩, ⟨39, true, (74973/200000)⟩, ⟨25, true, (410027/1000000)⟩, ⟨149, true, (182491/1000000)⟩, ⟨367, true, (108349/1000000)⟩, ⟨478, true, (117209/1000000)⟩, ⟨347, true, (39989/250000)⟩, ⟨178, true, (244619/1000000)⟩, ⟨167, true, (26951/125000)⟩, ⟨137, true, (429907/1000000)⟩, ⟨78, true, (244327/1000000)⟩, ⟨37, true, (202309/500000)⟩, ⟨568, true, (4239/20000)⟩, ⟨468, true, (120459/1000000)⟩, ⟨356, true, (152787/1000000)⟩, ⟨17, true, (99031/1000000)⟩, ⟨26, true, (62299/500000)⟩, ⟨16, true, (96731/1000000)⟩, ⟨179, true, (30027/250000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (432467/500000)⟩, ⟨134, false, (666617/1000000)⟩, ⟨123, true, (120831/1000000)⟩, ⟨147, true, (147383/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (67533/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 35, 37, 40, 41, 43, 49, 50, 51, 52, 62, 69, 70, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 103, [83, 69, 0, 31, 37], ⟨36, true, (93717/1000000)⟩⟩, ⟨.polynomial 62, [43, 9, 72, 71, 39], ⟨358, true, (162619/1000000)⟩⟩, ⟨.polynomial 63, [44, 9, 74, 11, 39], ⟨349, true, (54863/200000)⟩⟩, ⟨.polynomial 2, [73, 71, 12, 72, 56], ⟨356, true, (152799/1000000)⟩⟩, ⟨.polynomial 64, [47, 71, 21, 75, 52], ⟨48, true, (8039/40000)⟩⟩, ⟨.polynomial 3, [77, 72, 76, 11, 53], ⟨148, true, (23051/100000)⟩⟩, ⟨.polynomial 66, [77, 11, 3, 73, 54], ⟨489, true, (168363/1000000)⟩⟩, ⟨.polynomial 5, [90, 81, 89, 21, 67], ⟨357, true, (139201/1000000)⟩⟩]
def state23 : List Endpoint := [⟨357, true, (139201/1000000)⟩, ⟨489, true, (168363/1000000)⟩, ⟨148, true, (23051/100000)⟩, ⟨48, true, (8039/40000)⟩, ⟨356, true, (152799/1000000)⟩, ⟨349, true, (54863/200000)⟩, ⟨358, true, (162619/1000000)⟩, ⟨36, true, (93717/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 104, [25, 82, 90, 20, 68], ⟨457, true, (95093/1000000)⟩⟩, ⟨.polynomial 105, [91, 19, 24, 83, 69], ⟨578, true, (114533/1000000)⟩⟩, ⟨.polynomial 7, [93, 74, 51, 19, 47], ⟨59, true, (64787/500000)⟩⟩, ⟨.polynomial 67, [81, 78, 9, 17, 61], ⟨345, true, (8851/62500)⟩⟩, ⟨.polynomial 68, [96, 32, 93, 89, 67], ⟨14, true, (10199/100000)⟩⟩, ⟨.polynomial 9, [13, 77, 94, 83, 66], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 10, [86, 78, 21, 20, 51], ⟨149, true, (95241/500000)⟩⟩, ⟨.polynomial 106, [23, 79, 22, 18, 52], ⟨189, true, (56693/250000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (56693/250000)⟩, ⟨149, true, (95241/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (10199/100000)⟩, ⟨345, true, (8851/62500)⟩, ⟨59, true, (64787/500000)⟩, ⟨578, true, (114533/1000000)⟩, ⟨457, true, (95093/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 70, [81, 101, 42, 35, 8, 100, 53], ⟨27, true, (114383/500000)⟩⟩, ⟨.polynomial 71, [56, 99, 43, 36, 30, 3, 75], ⟨127, true, (125119/500000)⟩⟩, ⟨.polynomial 12, [82, 17, 25, 34, 27, 52, 55], ⟨69, true, (21207/100000)⟩⟩, ⟨.polynomial 13, [83, 47, 26, 101, 28, 51, 56], ⟨79, true, (134173/1000000)⟩⟩, ⟨.polynomial 107, [50, 39, 100, 32, 15, 95, 76], ⟨46, true, (61099/500000)⟩⟩, ⟨.polynomial 77, [88, 100, 19, 97, 92, 96, 69], ⟨268, true, (3311/31250)⟩⟩, ⟨.polynomial 108, [37, 29, 23, 22, 11, 30, 59], ⟨89, true, (282291/1000000)⟩⟩, ⟨.polynomial 21, [106, 89, 12, 46, 41, 14, 77], ⟨47, true, (8029/50000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (8029/50000)⟩, ⟨89, true, (282291/1000000)⟩, ⟨268, true, (3311/31250)⟩, ⟨46, true, (61099/500000)⟩, ⟨79, true, (134173/1000000)⟩, ⟨69, true, (21207/100000)⟩, ⟨127, true, (125119/500000)⟩, ⟨27, true, (114383/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [94, 46, 32, 15, 22, 64, 74], ⟨347, true, (81131/500000)⟩⟩, ⟨.polynomial 23, [95, 91, 89, 0, 32, 16, 79], ⟨147, true, (957/6250)⟩⟩, ⟨.polynomial 109, [96, 19, 34, 31, 24, 11, 76], ⟨349, true, (284319/1000000)⟩⟩, ⟨.polynomial 81, [41, 108, 46, 34, 74, 73, 85], ⟨129, true, (140663/1000000)⟩⟩, ⟨.polynomial 82, [98, 108, 14, 64, 28, 57, 86], ⟨168, true, (57379/500000)⟩⟩, ⟨.polynomial 110, [41, 64, 40, 95, 106, 91, 81], ⟨279, true, (105953/500000)⟩⟩, ⟨.polynomial 27, [18, 65, 100, 96, 102, 92, 82], ⟨379, true, (10513/50000)⟩⟩, ⟨.polynomial 84, [98, 0, 29, 97, 102, 93, 79], ⟨789, true, (14159/100000)⟩⟩]
def state26 : List Endpoint := [⟨789, true, (14159/100000)⟩, ⟨379, true, (10513/50000)⟩, ⟨279, true, (105953/500000)⟩, ⟨168, true, (57379/500000)⟩, ⟨129, true, (140663/1000000)⟩, ⟨349, true, (284319/1000000)⟩, ⟨147, true, (957/6250)⟩, ⟨347, true, (81131/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 111, [79, 51, 90], ⟨235, false, (178867/250000)⟩⟩, ⟨.polynomial 28, [16, 115, 107], ⟨25, true, (207383/500000)⟩⟩, ⟨.polynomial 112, [33, 114, 70], ⟨38, true, (61633/200000)⟩⟩, ⟨.polynomial 30, [34, 16, 103], ⟨39, true, (398787/1000000)⟩⟩, ⟨.polynomial 31, [12, 118, 27], ⟨45, true, (348673/1000000)⟩⟩, ⟨.polynomial 86, [119, 64, 27], ⟨58, true, (22593/50000)⟩⟩, ⟨.polynomial 33, [117, 113, 34], ⟨235, true, (338799/1000000)⟩⟩, ⟨.polynomial 87, [113, 21, 104], ⟨125, true, (218119/500000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (218119/500000)⟩, ⟨235, true, (338799/1000000)⟩, ⟨58, true, (22593/50000)⟩, ⟨45, true, (348673/1000000)⟩, ⟨39, true, (398787/1000000)⟩, ⟨38, true, (61633/200000)⟩, ⟨25, true, (207383/500000)⟩, ⟨235, false, (178867/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨125, true, (218119/500000)⟩, ⟨235, true, (338799/1000000)⟩, ⟨58, true, (22593/50000)⟩, ⟨45, true, (348673/1000000)⟩, ⟨39, true, (398787/1000000)⟩, ⟨38, true, (61633/200000)⟩, ⟨25, true, (207383/500000)⟩, ⟨235, false, (178867/250000)⟩, ⟨789, true, (14159/100000)⟩, ⟨379, true, (10513/50000)⟩, ⟨279, true, (105953/500000)⟩, ⟨168, true, (57379/500000)⟩, ⟨129, true, (140663/1000000)⟩, ⟨349, true, (284319/1000000)⟩, ⟨147, true, (957/6250)⟩, ⟨347, true, (81131/500000)⟩, ⟨47, true, (8029/50000)⟩, ⟨89, true, (282291/1000000)⟩, ⟨268, true, (3311/31250)⟩, ⟨46, true, (61099/500000)⟩, ⟨79, true, (134173/1000000)⟩, ⟨69, true, (21207/100000)⟩, ⟨27, true, (114383/500000)⟩, ⟨189, true, (56693/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (10199/100000)⟩, ⟨345, true, (8851/62500)⟩, ⟨578, true, (114533/1000000)⟩, ⟨457, true, (95093/1000000)⟩, ⟨357, true, (139201/1000000)⟩, ⟨489, true, (168363/1000000)⟩, ⟨148, true, (23051/100000)⟩, ⟨48, true, (8039/40000)⟩, ⟨356, true, (152799/1000000)⟩, ⟨358, true, (162619/1000000)⟩, ⟨36, true, (93717/1000000)⟩, ⟨569, true, (327813/1000000)⟩, ⟨156, true, (50201/125000)⟩, ⟨139, true, (375059/1000000)⟩, ⟨359, true, (439677/1000000)⟩, ⟨245, true, (73439/200000)⟩, ⟨237, true, (294349/1000000)⟩, ⟨56, true, (176213/500000)⟩, ⟨367, true, (108349/1000000)⟩, ⟨178, true, (244619/1000000)⟩, ⟨167, true, (26951/125000)⟩, ⟨137, true, (429907/1000000)⟩, ⟨37, true, (202309/500000)⟩, ⟨568, true, (4239/20000)⟩, ⟨26, true, (62299/500000)⟩, ⟨135, false, (432467/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 38, 39, 42, 44, 47, 49, 52, 53, 56, 61, 64, 65, 66, 68, 69, 73, 77, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 88, [81, 18, 48], ⟨258, true, (205451/500000)⟩⟩, ⟨.polynomial 113, [51, 40, 55], ⟨139, false, (674257/1000000)⟩⟩, ⟨.polynomial 113, [52, 40, 56], ⟨359, false, (5911/8000)⟩⟩, ⟨.polynomial 34, [32, 12, 71], ⟨359, true, (442461/1000000)⟩⟩, ⟨.polynomial 36, [32, 18, 75], ⟨145, true, (341213/1000000)⟩⟩, ⟨.polynomial 114, [33, 77, 73], ⟨459, true, (281093/1000000)⟩⟩, ⟨.polynomial 89, [77, 33, 50], ⟨158, true, (56519/125000)⟩⟩, ⟨.polynomial 90, [34, 75, 15], ⟨589, true, (349123/1000000)⟩⟩]
def state28 : List Endpoint := [⟨589, true, (349123/1000000)⟩, ⟨158, true, (56519/125000)⟩, ⟨459, true, (281093/1000000)⟩, ⟨145, true, (341213/1000000)⟩, ⟨359, true, (442461/1000000)⟩, ⟨359, false, (5911/8000)⟩, ⟨139, false, (674257/1000000)⟩, ⟨258, true, (205451/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 115, [44, 61], ⟨59, true, (34127/250000)⟩⟩, ⟨.polynomial 91, [50, 61], ⟨234, true, (122573/1000000)⟩⟩, ⟨.polynomial 92, [0], ⟨123, true, (122573/1000000)⟩⟩, ⟨.polynomial 40, [35], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 41, [7], ⟨134, false, (658787/1000000)⟩⟩, ⟨.polynomial 42, [39], ⟨135, false, (53649/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [81, 96, 33, 63, 19, 98, 91], ⟨368, true, (61/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [81, 95, 103, 37, 104, 16], ⟨357, true, (139203/1000000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (139203/1000000)⟩, ⟨368, true, (61/500)⟩, ⟨135, false, (53649/62500)⟩, ⟨134, false, (658787/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (122573/1000000)⟩, ⟨234, true, (122573/1000000)⟩, ⟨59, true, (34127/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [82, 96, 104, 38, 4, 5, 2], ⟨137, false, (297951/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [83, 97, 105, 39, 20, 57], ⟨457, true, (48243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [84, 98, 106, 40, 20, 17], ⟨578, true, (23257/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 37, 105, 68, 44, 102, 50], ⟨146, true, (181907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [85, 38, 106, 69, 40, 30, 28], ⟨679, true, (74169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 54, 63, 56, 108, 59, 91], ⟨169, true, (206411/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 6, 110, 69, 109, 60, 92], ⟨179, true, (122927/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [30, 56, 104, 108, 113, 11, 47], ⟨16, true, (3029/31250)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (3029/31250)⟩, ⟨179, true, (122927/1000000)⟩, ⟨169, true, (206411/1000000)⟩, ⟨679, true, (74169/500000)⟩, ⟨146, true, (181907/1000000)⟩, ⟨578, true, (23257/200000)⟩, ⟨457, true, (48243/500000)⟩, ⟨137, false, (297951/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [10, 61, 99, 57, 115, 30, 114], ⟨26, true, (127861/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 62, 100, 58, 114, 13], ⟨36, true, (47217/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 97, 72, 10, 117, 32, 116], ⟨27, true, (254151/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [10, 72, 70, 102, 105, 42], ⟨346, true, (25623/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [26, 6, 102, 103, 104, 24], ⟨356, true, (156751/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [27, 7, 103, 104, 55, 24, 23], ⟨456, true, (5887/31250)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [28, 8, 104, 105, 107, 61, 60], ⟨468, true, (122361/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [29, 9, 105, 106, 17, 101], ⟨156, false, (152191/250000)⟩⟩]
def state31 : List Endpoint := [⟨156, false, (152191/250000)⟩, ⟨468, true, (122361/1000000)⟩, ⟨456, true, (5887/31250)⟩, ⟨356, true, (156751/1000000)⟩, ⟨346, true, (25623/250000)⟩, ⟨27, true, (254151/1000000)⟩, ⟨36, true, (47217/500000)⟩, ⟨26, true, (127861/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨156, false, (152191/250000)⟩, ⟨468, true, (122361/1000000)⟩, ⟨456, true, (5887/31250)⟩, ⟨356, true, (156751/1000000)⟩, ⟨346, true, (25623/250000)⟩, ⟨27, true, (254151/1000000)⟩, ⟨36, true, (47217/500000)⟩, ⟨26, true, (127861/1000000)⟩, ⟨16, true, (3029/31250)⟩, ⟨179, true, (122927/1000000)⟩, ⟨169, true, (206411/1000000)⟩, ⟨679, true, (74169/500000)⟩, ⟨146, true, (181907/1000000)⟩, ⟨578, true, (23257/200000)⟩, ⟨457, true, (48243/500000)⟩, ⟨137, false, (297951/500000)⟩, ⟨357, true, (139203/1000000)⟩, ⟨368, true, (61/500)⟩, ⟨135, false, (53649/62500)⟩, ⟨134, false, (658787/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (122573/1000000)⟩, ⟨59, true, (34127/250000)⟩, ⟨589, true, (349123/1000000)⟩, ⟨158, true, (56519/125000)⟩, ⟨359, false, (5911/8000)⟩, ⟨139, false, (674257/1000000)⟩, ⟨125, true, (218119/500000)⟩, ⟨58, true, (22593/50000)⟩, ⟨39, true, (398787/1000000)⟩, ⟨789, true, (14159/100000)⟩, ⟨379, true, (10513/50000)⟩, ⟨168, true, (57379/500000)⟩, ⟨129, true, (140663/1000000)⟩, ⟨349, true, (284319/1000000)⟩, ⟨147, true, (957/6250)⟩, ⟨47, true, (8029/50000)⟩, ⟨89, true, (282291/1000000)⟩, ⟨268, true, (3311/31250)⟩, ⟨46, true, (61099/500000)⟩, ⟨69, true, (21207/100000)⟩, ⟨189, true, (56693/250000)⟩, ⟨345, true, (8851/62500)⟩, ⟨148, true, (23051/100000)⟩, ⟨48, true, (8039/40000)⟩, ⟨358, true, (162619/1000000)⟩, ⟨156, true, (50201/125000)⟩, ⟨139, true, (375059/1000000)⟩, ⟨56, true, (176213/500000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 29, 30, 32, 34, 36, 40, 41, 43, 44, 45, 46, 48, 49, 50, 51, 53, 55, 58, 63, 64, 66, 69, 70, 74, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [26, 10, 71, 72, 45, 24, 23], ⟨568, true, (114139/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [57, 66, 70, 15, 50, 87, 30], ⟨37, true, (204913/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [58, 67, 71, 16, 41, 50, 42], ⟨67, true, (184691/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [59, 68, 72, 17, 47, 31, 40], ⟨78, true, (16609/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [60, 69, 73, 18, 84, 31, 37], ⟨127, true, (63147/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [61, 70, 74, 19, 80, 78, 52], ⟨137, true, (446213/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [62, 71, 75, 20, 18, 52, 16], ⟨167, true, (14329/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [63, 72, 76, 21, 50, 31, 48], ⟨178, true, (271037/1000000)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (271037/1000000)⟩, ⟨167, true, (14329/62500)⟩, ⟨137, true, (446213/1000000)⟩, ⟨127, true, (63147/250000)⟩, ⟨78, true, (16609/62500)⟩, ⟨67, true, (184691/1000000)⟩, ⟨37, true, (204913/500000)⟩, ⟨568, true, (114139/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 1, 74, 76, 50, 83, 12], ⟨347, true, (83203/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 2, 75, 77, 79, 52, 10], ⟨478, true, (29623/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 40, 75, 23, 13, 27, 81], ⟨367, true, (109559/1000000)⟩⟩, ⟨.polynomial 47, [58, 30], ⟨149, true, (39701/200000)⟩⟩, ⟨.polynomial 48, [17, 97, 89], ⟨25, true, (440151/1000000)⟩⟩, ⟨.polynomial 93, [19, 53, 84], ⟨39, true, (24969/62500)⟩⟩, ⟨.polynomial 94, [50, 99, 28], ⟨45, true, (175033/500000)⟩⟩, ⟨.polynomial 51, [100, 12, 81], ⟨56, true, (370691/1000000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (370691/1000000)⟩, ⟨45, true, (175033/500000)⟩, ⟨39, true, (24969/62500)⟩, ⟨25, true, (440151/1000000)⟩, ⟨149, true, (39701/200000)⟩, ⟨367, true, (109559/1000000)⟩, ⟨478, true, (29623/250000)⟩, ⟨347, true, (83203/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 95, [101, 12, 29], ⟨58, true, (475029/1000000)⟩⟩, ⟨.polynomial 52, [99, 95, 20], ⟨235, true, (342751/1000000)⟩⟩, ⟨.polynomial 53, [100, 94, 7], ⟨237, true, (295559/1000000)⟩⟩, ⟨.polynomial 54, [98, 97, 21], ⟨245, true, (23399/62500)⟩⟩, ⟨.polynomial 96, [97, 15, 88], ⟨125, true, (109647/250000)⟩⟩, ⟨.polynomial 97, [99, 59, 20], ⟨258, true, (42723/100000)⟩⟩, ⟨.polynomial 55, [38, 53, 87], ⟨359, true, (442463/1000000)⟩⟩, ⟨.polynomial 56, [95, 40, 55], ⟨138, true, (164879/500000)⟩⟩]
def state34 : List Endpoint := [⟨138, true, (164879/500000)⟩, ⟨359, true, (442463/1000000)⟩, ⟨258, true, (42723/100000)⟩, ⟨125, true, (109647/250000)⟩, ⟨245, true, (23399/62500)⟩, ⟨237, true, (295559/1000000)⟩, ⟨235, true, (342751/1000000)⟩, ⟨58, true, (475029/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 57, [96, 95, 34], ⟨139, true, (392411/1000000)⟩⟩, ⟨.polynomial 98, [39, 60, 93], ⟨145, true, (171303/500000)⟩⟩, ⟨.polynomial 99, [40, 95, 91], ⟨459, true, (141243/500000)⟩⟩, ⟨.polynomial 58, [95, 93, 20], ⟨156, true, (12977/31250)⟩⟩, ⟨.polynomial 100, [96, 41, 20], ⟨158, true, (240161/500000)⟩⟩, ⟨.polynomial 101, [95, 94, 40], ⟨569, true, (167169/500000)⟩⟩, ⟨.polynomial 102, [43, 95, 60], ⟨589, true, (2807/8000)⟩⟩, ⟨.polynomial 103, [117, 103, 51, 34, 49], ⟨36, true, (23733/250000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (23733/250000)⟩, ⟨589, true, (2807/8000)⟩, ⟨569, true, (167169/500000)⟩, ⟨158, true, (240161/500000)⟩, ⟨156, true, (12977/31250)⟩, ⟨459, true, (141243/500000)⟩, ⟨145, true, (171303/500000)⟩, ⟨139, true, (392411/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨36, true, (23733/250000)⟩, ⟨589, true, (2807/8000)⟩, ⟨569, true, (167169/500000)⟩, ⟨158, true, (240161/500000)⟩, ⟨156, true, (12977/31250)⟩, ⟨459, true, (141243/500000)⟩, ⟨145, true, (171303/500000)⟩, ⟨139, true, (392411/1000000)⟩, ⟨138, true, (164879/500000)⟩, ⟨359, true, (442463/1000000)⟩, ⟨258, true, (42723/100000)⟩, ⟨125, true, (109647/250000)⟩, ⟨245, true, (23399/62500)⟩, ⟨237, true, (295559/1000000)⟩, ⟨235, true, (342751/1000000)⟩, ⟨58, true, (475029/1000000)⟩, ⟨56, true, (370691/1000000)⟩, ⟨45, true, (175033/500000)⟩, ⟨39, true, (24969/62500)⟩, ⟨25, true, (440151/1000000)⟩, ⟨149, true, (39701/200000)⟩, ⟨367, true, (109559/1000000)⟩, ⟨478, true, (29623/250000)⟩, ⟨347, true, (83203/500000)⟩, ⟨178, true, (271037/1000000)⟩, ⟨167, true, (14329/62500)⟩, ⟨137, true, (446213/1000000)⟩, ⟨78, true, (16609/62500)⟩, ⟨37, true, (204913/500000)⟩, ⟨568, true, (114139/500000)⟩, ⟨468, true, (122361/1000000)⟩, ⟨356, true, (156751/1000000)⟩, ⟨27, true, (254151/1000000)⟩, ⟨26, true, (127861/1000000)⟩, ⟨16, true, (3029/31250)⟩, ⟨179, true, (122927/1000000)⟩, ⟨137, false, (297951/500000)⟩, ⟨368, true, (61/500)⟩, ⟨135, false, (53649/62500)⟩, ⟨134, false, (658787/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨123, true, (122573/1000000)⟩, ⟨59, true, (34127/250000)⟩, ⟨359, false, (5911/8000)⟩, ⟨139, false, (674257/1000000)⟩, ⟨379, true, (10513/50000)⟩, ⟨349, true, (284319/1000000)⟩, ⟨147, true, (957/6250)⟩, ⟨345, true, (8851/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 33, 35, 37, 39, 40, 41, 47, 49, 50, 51, 52, 53, 54, 57, 58, 63, 66, 67, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [48, 8, 74, 73, 39], ⟨358, true, (168857/1000000)⟩⟩, ⟨.polynomial 116, [76, 22, 24, 73, 37], ⟨346, true, (104001/1000000)⟩⟩, ⟨.polynomial 64, [51, 72, 19, 76, 55], ⟨48, true, (102269/500000)⟩⟩, ⟨.polynomial 3, [78, 73, 77, 9, 56], ⟨148, true, (46623/200000)⟩⟩, ⟨.polynomial 66, [78, 9, 50, 74, 57], ⟨489, true, (21533/125000)⟩⟩, ⟨.polynomial 5, [91, 82, 90, 19, 68], ⟨357, true, (17467/125000)⟩⟩, ⟨.polynomial 104, [23, 83, 91, 18, 69], ⟨457, true, (97643/1000000)⟩⟩, ⟨.polynomial 105, [92, 17, 22, 84, 70], ⟨578, true, (15201/125000)⟩⟩]
def state36 : List Endpoint := [⟨578, true, (15201/125000)⟩, ⟨457, true, (97643/1000000)⟩, ⟨357, true, (17467/125000)⟩, ⟨489, true, (21533/125000)⟩, ⟨148, true, (46623/200000)⟩, ⟨48, true, (102269/500000)⟩, ⟨346, true, (104001/1000000)⟩, ⟨358, true, (168857/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [81, 78, 7, 14, 63], ⟨345, true, (72911/500000)⟩⟩, ⟨.polynomial 68, [96, 29, 93, 89, 67], ⟨14, true, (104681/1000000)⟩⟩, ⟨.polynomial 9, [50, 77, 94, 83, 54], ⟨15, true, (55317/500000)⟩⟩, ⟨.polynomial 10, [86, 78, 18, 17, 49], ⟨149, true, (40521/200000)⟩⟩, ⟨.polynomial 106, [20, 79, 19, 15, 50], ⟨189, true, (127653/500000)⟩⟩, ⟨.polynomial 71, [54, 98, 39, 32, 26, 2, 74], ⟨127, true, (274387/1000000)⟩⟩, ⟨.polynomial 12, [81, 14, 21, 30, 23, 48, 52], ⟨69, true, (229709/1000000)⟩⟩, ⟨.polynomial 107, [45, 34, 98, 27, 12, 93, 74], ⟨46, true, (128731/1000000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (128731/1000000)⟩, ⟨69, true, (229709/1000000)⟩, ⟨127, true, (274387/1000000)⟩, ⟨189, true, (127653/500000)⟩, ⟨149, true, (40521/200000)⟩, ⟨15, true, (55317/500000)⟩, ⟨14, true, (104681/1000000)⟩, ⟨345, true, (72911/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 77, [86, 98, 15, 95, 90, 94, 69], ⟨268, true, (13481/125000)⟩⟩, ⟨.polynomial 108, [32, 24, 18, 57, 59, 25, 55], ⟨89, true, (4903/15625)⟩⟩, ⟨.polynomial 21, [104, 87, 60, 41, 36, 11, 61], ⟨47, true, (17089/100000)⟩⟩, ⟨.polynomial 22, [92, 41, 27, 12, 18, 66, 74], ⟨347, true, (83571/500000)⟩⟩, ⟨.polynomial 23, [93, 89, 87, 0, 27, 13, 63], ⟨147, true, (80123/500000)⟩⟩, ⟨.polynomial 109, [94, 16, 29, 26, 20, 9, 76], ⟨349, true, (14709/50000)⟩⟩, ⟨.polynomial 82, [95, 105, 11, 59, 62, 51, 83], ⟨168, true, (14649/125000)⟩⟩, ⟨.polynomial 83, [109, 58, 12, 68, 63, 88, 61], ⟨79, true, (69099/500000)⟩⟩]
def state38 : List Endpoint := [⟨79, true, (69099/500000)⟩, ⟨168, true, (14649/125000)⟩, ⟨349, true, (14709/50000)⟩, ⟨147, true, (80123/500000)⟩, ⟨347, true, (83571/500000)⟩, ⟨47, true, (17089/100000)⟩, ⟨89, true, (4903/15625)⟩, ⟨268, true, (13481/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 110, [36, 59, 35, 93, 104, 89, 81], ⟨279, true, (219397/1000000)⟩⟩, ⟨.polynomial 27, [16, 60, 98, 94, 100, 90, 82], ⟨379, true, (52963/250000)⟩⟩, ⟨.polynomial 84, [96, 0, 25, 95, 100, 91, 79], ⟨789, true, (14397/100000)⟩⟩, ⟨.polynomial 111, [79, 46, 88], ⟨235, false, (21417/31250)⟩⟩, ⟨.polynomial 117, [28, 12, 26], ⟨34, true, (20479/62500)⟩⟩, ⟨.polynomial 112, [29, 112, 66], ⟨38, true, (77483/250000)⟩⟩, ⟨.polynomial 30, [30, 15, 101], ⟨39, true, (417641/1000000)⟩⟩, ⟨.polynomial 31, [12, 116, 24], ⟨45, true, (361533/1000000)⟩⟩]
def state39 : List Endpoint := [⟨45, true, (361533/1000000)⟩, ⟨39, true, (417641/1000000)⟩, ⟨38, true, (77483/250000)⟩, ⟨34, true, (20479/62500)⟩, ⟨235, false, (21417/31250)⟩, ⟨789, true, (14397/100000)⟩, ⟨379, true, (52963/250000)⟩, ⟨279, true, (219397/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨45, true, (361533/1000000)⟩, ⟨39, true, (417641/1000000)⟩, ⟨38, true, (77483/250000)⟩, ⟨34, true, (20479/62500)⟩, ⟨235, false, (21417/31250)⟩, ⟨789, true, (14397/100000)⟩, ⟨379, true, (52963/250000)⟩, ⟨279, true, (219397/1000000)⟩, ⟨79, true, (69099/500000)⟩, ⟨168, true, (14649/125000)⟩, ⟨349, true, (14709/50000)⟩, ⟨147, true, (80123/500000)⟩, ⟨347, true, (83571/500000)⟩, ⟨47, true, (17089/100000)⟩, ⟨89, true, (4903/15625)⟩, ⟨268, true, (13481/125000)⟩, ⟨46, true, (128731/1000000)⟩, ⟨69, true, (229709/1000000)⟩, ⟨127, true, (274387/1000000)⟩, ⟨189, true, (127653/500000)⟩, ⟨15, true, (55317/500000)⟩, ⟨14, true, (104681/1000000)⟩, ⟨345, true, (72911/500000)⟩, ⟨578, true, (15201/125000)⟩, ⟨457, true, (97643/1000000)⟩, ⟨357, true, (17467/125000)⟩, ⟨489, true, (21533/125000)⟩, ⟨148, true, (46623/200000)⟩, ⟨48, true, (102269/500000)⟩, ⟨358, true, (168857/1000000)⟩, ⟨36, true, (23733/250000)⟩, ⟨569, true, (167169/500000)⟩, ⟨156, true, (12977/31250)⟩, ⟨139, true, (392411/1000000)⟩, ⟨359, true, (442463/1000000)⟩, ⟨245, true, (23399/62500)⟩, ⟨237, true, (295559/1000000)⟩, ⟨56, true, (370691/1000000)⟩, ⟨25, true, (440151/1000000)⟩, ⟨367, true, (109559/1000000)⟩, ⟨178, true, (271037/1000000)⟩, ⟨167, true, (14329/62500)⟩, ⟨137, true, (446213/1000000)⟩, ⟨78, true, (16609/62500)⟩, ⟨37, true, (204913/500000)⟩, ⟨568, true, (114139/500000)⟩, ⟨356, true, (156751/1000000)⟩, ⟨27, true, (254151/1000000)⟩, ⟨26, true, (127861/1000000)⟩, ⟨137, false, (297951/500000)⟩, ⟨135, false, (53649/62500)⟩, ⟨56, false, (597/1000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 39, 41, 44, 45, 48, 51, 53, 56, 57, 58, 59, 60, 61, 63, 64, 65, 68, 70, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 86, [85, 43, 23], ⟨58, true, (15011/31250)⟩⟩, ⟨.polynomial 87, [78, 19, 69], ⟨125, true, (460387/1000000)⟩⟩, ⟨.polynomial 88, [80, 17, 47], ⟨258, true, (214563/500000)⟩⟩, ⟨.polynomial 113, [53, 37, 55], ⟨139, false, (664921/1000000)⟩⟩, ⟨.polynomial 113, [54, 37, 56], ⟨359, false, (714973/1000000)⟩⟩, ⟨.polynomial 34, [30, 11, 70], ⟨359, true, (111147/250000)⟩⟩, ⟨.polynomial 36, [30, 17, 74], ⟨145, true, (350889/1000000)⟩⟩, ⟨.polynomial 114, [31, 76, 72], ⟨459, true, (283643/1000000)⟩⟩]
def state40 : List Endpoint := [⟨459, true, (283643/1000000)⟩, ⟨145, true, (350889/1000000)⟩, ⟨359, true, (111147/250000)⟩, ⟨359, false, (714973/1000000)⟩, ⟨139, false, (664921/1000000)⟩, ⟨258, true, (214563/500000)⟩, ⟨125, true, (460387/1000000)⟩, ⟨58, true, (15011/31250)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 89, [76, 31, 48], ⟨158, true, (97129/200000)⟩⟩, ⟨.polynomial 90, [32, 74, 14], ⟨589, true, (179289/500000)⟩⟩, ⟨.polynomial 118, [46, 59], ⟨123, true, (61697/500000)⟩⟩, ⟨.polynomial 115, [42, 62], ⟨59, true, (5569/40000)⟩⟩, ⟨.polynomial 40, [32], ⟨13, true, (55317/500000)⟩⟩, ⟨.polynomial 41, [6], ⟨134, false, (649111/1000000)⟩⟩, ⟨.polynomial 42, [36], ⟨135, false, (427089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 94, 31, 63, 17, 96, 89], ⟨368, true, (61119/500000)⟩⟩]
def state41 : List Endpoint := [⟨368, true, (61119/500000)⟩, ⟨135, false, (427089/500000)⟩, ⟨134, false, (649111/1000000)⟩, ⟨13, true, (55317/500000)⟩, ⟨59, true, (5569/40000)⟩, ⟨123, true, (61697/500000)⟩, ⟨589, true, (179289/500000)⟩, ⟨158, true, (97129/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [79, 93, 101, 63, 3, 5, 1], ⟨137, false, (592379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [80, 94, 102, 64, 17, 52], ⟨457, true, (24797/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [81, 95, 103, 65, 17, 15], ⟨578, true, (122581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 34, 102, 67, 40, 99, 46], ⟨146, true, (184873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 35, 103, 68, 28, 27, 25], ⟨679, true, (152599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 67, 58, 51, 105, 54, 88], ⟨169, true, (54907/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 47, 107, 66, 106, 55, 89], ⟨179, true, (3899/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [27, 69, 101, 105, 110, 10, 43], ⟨16, true, (19557/200000)⟩⟩]
def state42 : List Endpoint := [⟨16, true, (19557/200000)⟩, ⟨179, true, (3899/31250)⟩, ⟨169, true, (54907/250000)⟩, ⟨679, true, (152599/1000000)⟩, ⟨146, true, (184873/1000000)⟩, ⟨578, true, (122581/1000000)⟩, ⟨457, true, (24797/250000)⟩, ⟨137, false, (592379/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 56, 96, 70, 112, 62, 111], ⟨26, true, (32699/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 57, 97, 71, 111, 12], ⟨36, true, (47931/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 58, 98, 72, 79, 83], ⟨456, false, (11933/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 95, 69, 52, 115, 65, 114], ⟨27, true, (274347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [23, 93, 34, 53, 15, 48, 112], ⟨17, true, (50259/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [12, 70, 68, 101, 104, 41], ⟨346, true, (20947/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [26, 8, 101, 102, 91, 50, 18], ⟨56, false, (149091/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [27, 9, 102, 103, 104, 25], ⟨356, true, (637/4000)⟩⟩]
def state43 : List Endpoint := [⟨356, true, (637/4000)⟩, ⟨56, false, (149091/250000)⟩, ⟨346, true, (20947/200000)⟩, ⟨17, true, (50259/500000)⟩, ⟨27, true, (274347/1000000)⟩, ⟨456, false, (11933/31250)⟩, ⟨36, true, (47931/500000)⟩, ⟨26, true, (32699/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨356, true, (637/4000)⟩, ⟨56, false, (149091/250000)⟩, ⟨346, true, (20947/200000)⟩, ⟨17, true, (50259/500000)⟩, ⟨27, true, (274347/1000000)⟩, ⟨456, false, (11933/31250)⟩, ⟨36, true, (47931/500000)⟩, ⟨26, true, (32699/250000)⟩, ⟨16, true, (19557/200000)⟩, ⟨179, true, (3899/31250)⟩, ⟨169, true, (54907/250000)⟩, ⟨679, true, (152599/1000000)⟩, ⟨146, true, (184873/1000000)⟩, ⟨578, true, (122581/1000000)⟩, ⟨457, true, (24797/250000)⟩, ⟨137, false, (592379/1000000)⟩, ⟨368, true, (61119/500000)⟩, ⟨135, false, (427089/500000)⟩, ⟨134, false, (649111/1000000)⟩, ⟨13, true, (55317/500000)⟩, ⟨59, true, (5569/40000)⟩, ⟨123, true, (61697/500000)⟩, ⟨589, true, (179289/500000)⟩, ⟨158, true, (97129/200000)⟩, ⟨459, true, (283643/1000000)⟩, ⟨145, true, (350889/1000000)⟩, ⟨359, true, (111147/250000)⟩, ⟨359, false, (714973/1000000)⟩, ⟨139, false, (664921/1000000)⟩, ⟨125, true, (460387/1000000)⟩, ⟨58, true, (15011/31250)⟩, ⟨39, true, (417641/1000000)⟩, ⟨34, true, (20479/62500)⟩, ⟨789, true, (14397/100000)⟩, ⟨168, true, (14649/125000)⟩, ⟨349, true, (14709/50000)⟩, ⟨147, true, (80123/500000)⟩, ⟨47, true, (17089/100000)⟩, ⟨89, true, (4903/15625)⟩, ⟨268, true, (13481/125000)⟩, ⟨46, true, (128731/1000000)⟩, ⟨69, true, (229709/1000000)⟩, ⟨189, true, (127653/500000)⟩, ⟨15, true, (55317/500000)⟩, ⟨345, true, (72911/500000)⟩, ⟨489, true, (21533/125000)⟩, ⟨148, true, (46623/200000)⟩, ⟨48, true, (102269/500000)⟩, ⟨358, true, (168857/1000000)⟩, ⟨156, true, (12977/31250)⟩, ⟨139, true, (392411/1000000)⟩, ⟨56, true, (370691/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 35, 37, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 54, 58, 59, 60, 61, 64, 65, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [28, 10, 71, 72, 44, 25, 24], ⟨456, true, (9689/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [29, 11, 72, 73, 75, 47, 46], ⟨468, true, (123683/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [30, 12, 73, 74, 19, 69], ⟨156, false, (60223/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [31, 13, 74, 75, 51, 26, 25], ⟨568, true, (2397/10000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [60, 69, 73, 18, 36, 90, 35], ⟨37, true, (416979/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 70, 74, 19, 45, 56, 46], ⟨67, true, (196283/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [62, 71, 75, 20, 53, 36, 44], ⟨78, true, (17521/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 72, 76, 21, 82, 80, 57], ⟨137, true, (22843/50000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (22843/50000)⟩, ⟨78, true, (17521/62500)⟩, ⟨67, true, (196283/1000000)⟩, ⟨37, true, (416979/1000000)⟩, ⟨568, true, (2397/10000)⟩, ⟨156, false, (60223/100000)⟩, ⟨468, true, (123683/1000000)⟩, ⟨456, true, (9689/50000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [64, 73, 77, 22, 20, 57, 18], ⟨167, true, (47309/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [65, 74, 78, 23, 55, 32, 51], ⟨178, true, (11459/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 1, 76, 78, 54, 85, 12], ⟨347, true, (532/3125)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [8, 2, 77, 79, 81, 57, 9], ⟨478, true, (191/1600)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 45, 77, 25, 12, 28, 83], ⟨367, true, (110313/1000000)⟩⟩, ⟨.polynomial 47, [63, 31], ⟨149, true, (105201/500000)⟩⟩, ⟨.polynomial 48, [18, 99, 91], ⟨25, true, (460347/1000000)⟩⟩, ⟨.polynomial 49, [22, 98, 54], ⟨28, true, (82911/250000)⟩⟩]
def state45 : List Endpoint := [⟨28, true, (82911/250000)⟩, ⟨25, true, (460347/1000000)⟩, ⟨149, true, (105201/500000)⟩, ⟨367, true, (110313/1000000)⟩, ⟨478, true, (191/1600)⟩, ⟨347, true, (532/3125)⟩, ⟨178, true, (11459/40000)⟩, ⟨167, true, (47309/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 119, [22, 56, 18], ⟨34, true, (20583/62500)⟩⟩, ⟨.polynomial 93, [23, 58, 88], ⟨39, true, (418571/1000000)⟩⟩, ⟨.polynomial 94, [55, 103, 32], ⟨45, true, (181539/500000)⟩⟩, ⟨.polynomial 51, [104, 13, 85], ⟨56, true, (382283/1000000)⟩⟩, ⟨.polynomial 95, [105, 13, 33], ⟨58, true, (495917/1000000)⟩⟩, ⟨.polynomial 52, [103, 99, 21], ⟨235, true, (1381/4000)⟩⟩, ⟨.polynomial 53, [104, 98, 9], ⟨237, true, (296313/1000000)⟩⟩, ⟨.polynomial 54, [102, 101, 22], ⟨245, true, (18989/50000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (18989/50000)⟩, ⟨237, true, (296313/1000000)⟩, ⟨235, true, (1381/4000)⟩, ⟨58, true, (495917/1000000)⟩, ⟨56, true, (382283/1000000)⟩, ⟨45, true, (181539/500000)⟩, ⟨39, true, (418571/1000000)⟩, ⟨34, true, (20583/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 97, [102, 63, 20], ⟨258, true, (110137/250000)⟩⟩, ⟨.polynomial 56, [97, 41, 59], ⟨138, true, (33243/100000)⟩⟩, ⟨.polynomial 57, [98, 97, 36], ⟨139, true, (101407/250000)⟩⟩, ⟨.polynomial 98, [41, 63, 95], ⟨145, true, (176217/500000)⟩⟩, ⟨.polynomial 99, [42, 97, 93], ⟨459, true, (71297/250000)⟩⟩, ⟨.polynomial 58, [97, 95, 20], ⟨156, true, (84509/200000)⟩⟩, ⟨.polynomial 100, [98, 43, 20], ⟨158, true, (62757/125000)⟩⟩, ⟨.polynomial 101, [97, 96, 42], ⟨569, true, (338599/1000000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (338599/1000000)⟩, ⟨158, true, (62757/125000)⟩, ⟨156, true, (84509/200000)⟩, ⟨459, true, (71297/250000)⟩, ⟨145, true, (176217/500000)⟩, ⟨139, true, (101407/250000)⟩, ⟨138, true, (33243/100000)⟩, ⟨258, true, (110137/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 102, [45, 97, 65], ⟨589, true, (359551/1000000)⟩⟩, ⟨.polynomial 59, [120, 12, 17, 76, 96], ⟨18, true, (7501/62500)⟩⟩, ⟨.polynomial 103, [120, 106, 53, 34, 51], ⟨36, true, (48093/500000)⟩⟩, ⟨.polynomial 62, [79, 9, 109, 108, 53], ⟨358, true, (174111/1000000)⟩⟩, ⟨.polynomial 64, [19, 106, 17, 110, 89], ⟨48, true, (210437/1000000)⟩⟩, ⟨.polynomial 3, [112, 107, 111, 9, 90], ⟨148, true, (118051/500000)⟩⟩, ⟨.polynomial 66, [112, 9, 73, 108, 91], ⟨489, true, (88041/500000)⟩⟩, ⟨.polynomial 5, [125, 116, 124, 17, 102], ⟨357, true, (17509/125000)⟩⟩]
def state48 : List Endpoint := [⟨357, true, (17509/125000)⟩, ⟨489, true, (88041/500000)⟩, ⟨148, true, (118051/500000)⟩, ⟨48, true, (210437/1000000)⟩, ⟨358, true, (174111/1000000)⟩, ⟨36, true, (48093/500000)⟩, ⟨18, true, (7501/62500)⟩, ⟨589, true, (359551/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨357, true, (17509/125000)⟩, ⟨489, true, (88041/500000)⟩, ⟨148, true, (118051/500000)⟩, ⟨48, true, (210437/1000000)⟩, ⟨358, true, (174111/1000000)⟩, ⟨36, true, (48093/500000)⟩, ⟨18, true, (7501/62500)⟩, ⟨589, true, (359551/1000000)⟩, ⟨569, true, (338599/1000000)⟩, ⟨158, true, (62757/125000)⟩, ⟨156, true, (84509/200000)⟩, ⟨459, true, (71297/250000)⟩, ⟨145, true, (176217/500000)⟩, ⟨139, true, (101407/250000)⟩, ⟨138, true, (33243/100000)⟩, ⟨258, true, (110137/250000)⟩, ⟨245, true, (18989/50000)⟩, ⟨237, true, (296313/1000000)⟩, ⟨58, true, (495917/1000000)⟩, ⟨56, true, (382283/1000000)⟩, ⟨45, true, (181539/500000)⟩, ⟨39, true, (418571/1000000)⟩, ⟨25, true, (460347/1000000)⟩, ⟨149, true, (105201/500000)⟩, ⟨367, true, (110313/1000000)⟩, ⟨478, true, (191/1600)⟩, ⟨347, true, (532/3125)⟩, ⟨178, true, (11459/40000)⟩, ⟨167, true, (47309/200000)⟩, ⟨137, true, (22843/50000)⟩, ⟨78, true, (17521/62500)⟩, ⟨37, true, (416979/1000000)⟩, ⟨568, true, (2397/10000)⟩, ⟨468, true, (123683/1000000)⟩, ⟨356, true, (637/4000)⟩, ⟨56, false, (149091/250000)⟩, ⟨17, true, (50259/500000)⟩, ⟨27, true, (274347/1000000)⟩, ⟨456, false, (11933/31250)⟩, ⟨26, true, (32699/250000)⟩, ⟨16, true, (19557/200000)⟩, ⟨179, true, (3899/31250)⟩, ⟨146, true, (184873/1000000)⟩, ⟨137, false, (592379/1000000)⟩, ⟨368, true, (61119/500000)⟩, ⟨135, false, (427089/500000)⟩, ⟨13, true, (55317/500000)⟩, ⟨59, true, (5569/40000)⟩, ⟨123, true, (61697/500000)⟩, ⟨359, true, (111147/250000)⟩, ⟨359, false, (714973/1000000)⟩, ⟨139, false, (664921/1000000)⟩, ⟨125, true, (460387/1000000)⟩, ⟨147, true, (80123/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (55341/100000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 40, 41, 43, 44, 45, 47, 48, 49, 52, 55, 56, 57, 59, 60, 61, 66, 67, 68, 69, 76, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 104, [20, 79, 87, 16, 65], ⟨457, true, (25031/250000)⟩⟩, ⟨.polynomial 105, [88, 16, 19, 80, 66], ⟨578, true, (126219/1000000)⟩⟩, ⟨.polynomial 67, [77, 74, 6, 14, 59], ⟨345, true, (75003/500000)⟩⟩, ⟨.polynomial 68, [92, 26, 89, 85, 63], ⟨14, true, (2667/25000)⟩⟩, ⟨.polynomial 9, [50, 73, 90, 79, 55], ⟨15, true, (112541/1000000)⟩⟩, ⟨.polynomial 10, [82, 74, 18, 17, 50], ⟨149, true, (213571/1000000)⟩⟩, ⟨.polynomial 106, [20, 75, 19, 15, 51], ⟨189, true, (274607/1000000)⟩⟩, ⟨.polynomial 120, [88, 17, 87, 49, 45], ⟨126, true, (29587/200000)⟩⟩]
def state49 : List Endpoint := [⟨126, true, (29587/200000)⟩, ⟨189, true, (274607/1000000)⟩, ⟨149, true, (213571/1000000)⟩, ⟨15, true, (112541/1000000)⟩, ⟨14, true, (2667/25000)⟩, ⟨345, true, (75003/500000)⟩, ⟨578, true, (126219/1000000)⟩, ⟨457, true, (25031/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [56, 95, 37, 30, 25, 3, 71], ⟨127, true, (18193/62500)⟩⟩, ⟨.polynomial 12, [78, 14, 22, 28, 58, 49, 54], ⟨69, true, (30363/125000)⟩⟩, ⟨.polynomial 13, [79, 41, 23, 97, 59, 46, 55], ⟨79, true, (3547/25000)⟩⟩, ⟨.polynomial 107, [44, 33, 96, 27, 14, 91, 72], ⟨46, true, (33417/250000)⟩⟩, ⟨.polynomial 77, [84, 96, 16, 93, 88, 92, 67], ⟨268, true, (21889/200000)⟩⟩, ⟨.polynomial 108, [31, 26, 20, 59, 60, 27, 58], ⟨89, true, (336251/1000000)⟩⟩, ⟨.polynomial 121, [26, 58, 16, 48, 86, 88, 71], ⟨346, true, (106429/1000000)⟩⟩, ⟨.polynomial 21, [103, 86, 62, 41, 36, 14, 65], ⟨47, true, (91019/500000)⟩⟩]
def state50 : List Endpoint := [⟨47, true, (91019/500000)⟩, ⟨346, true, (106429/1000000)⟩, ⟨89, true, (336251/1000000)⟩, ⟨268, true, (21889/200000)⟩, ⟨46, true, (33417/250000)⟩, ⟨79, true, (3547/25000)⟩, ⟨69, true, (30363/125000)⟩, ⟨127, true, (18193/62500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 22, [91, 41, 30, 15, 20, 69, 73], ⟨347, true, (85801/500000)⟩⟩, ⟨.polynomial 23, [92, 88, 86, 0, 30, 16, 67], ⟨147, true, (42349/250000)⟩⟩, ⟨.polynomial 109, [93, 19, 32, 29, 22, 12, 75], ⟨349, true, (6057/20000)⟩⟩, ⟨.polynomial 82, [94, 104, 14, 63, 65, 51, 82], ⟨168, true, (119587/1000000)⟩⟩, ⟨.polynomial 110, [36, 61, 72, 91, 102, 87, 79], ⟨279, true, (225287/1000000)⟩⟩, ⟨.polynomial 27, [18, 62, 96, 92, 98, 88, 80], ⟨379, true, (8529/40000)⟩⟩, ⟨.polynomial 84, [94, 0, 26, 93, 98, 89, 77], ⟨789, true, (2281/15625)⟩⟩, ⟨.polynomial 117, [28, 11, 8], ⟨34, true, (336283/1000000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (336283/1000000)⟩, ⟨789, true, (2281/15625)⟩, ⟨379, true, (8529/40000)⟩, ⟨279, true, (225287/1000000)⟩, ⟨168, true, (119587/1000000)⟩, ⟨349, true, (6057/20000)⟩, ⟨147, true, (42349/250000)⟩, ⟨347, true, (85801/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 112, [29, 109, 68], ⟨38, true, (4866/15625)⟩⟩, ⟨.polynomial 30, [30, 15, 98], ⟨39, true, (43209/100000)⟩⟩, ⟨.polynomial 31, [10, 113, 25], ⟨45, true, (187581/500000)⟩⟩, ⟨.polynomial 86, [114, 57, 25], ⟨58, true, (99911/200000)⟩⟩, ⟨.polynomial 122, [109, 20, 70], ⟨124, true, (26613/62500)⟩⟩, ⟨.polynomial 87, [108, 20, 99], ⟨125, true, (14909/31250)⟩⟩, ⟨.polynomial 88, [110, 17, 62], ⟨258, true, (88429/200000)⟩⟩, ⟨.polynomial 113, [76, 80, 85], ⟨139, false, (65859/100000)⟩⟩]
def state52 : List Endpoint := [⟨139, false, (65859/100000)⟩, ⟨258, true, (88429/200000)⟩, ⟨125, true, (14909/31250)⟩, ⟨124, true, (26613/62500)⟩, ⟨58, true, (99911/200000)⟩, ⟨45, true, (187581/500000)⟩, ⟨39, true, (43209/100000)⟩, ⟨38, true, (4866/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨139, false, (65859/100000)⟩, ⟨258, true, (88429/200000)⟩, ⟨125, true, (14909/31250)⟩, ⟨124, true, (26613/62500)⟩, ⟨58, true, (99911/200000)⟩, ⟨45, true, (187581/500000)⟩, ⟨39, true, (43209/100000)⟩, ⟨38, true, (4866/15625)⟩, ⟨34, true, (336283/1000000)⟩, ⟨789, true, (2281/15625)⟩, ⟨379, true, (8529/40000)⟩, ⟨279, true, (225287/1000000)⟩, ⟨168, true, (119587/1000000)⟩, ⟨349, true, (6057/20000)⟩, ⟨147, true, (42349/250000)⟩, ⟨347, true, (85801/500000)⟩, ⟨47, true, (91019/500000)⟩, ⟨89, true, (336251/1000000)⟩, ⟨268, true, (21889/200000)⟩, ⟨46, true, (33417/250000)⟩, ⟨79, true, (3547/25000)⟩, ⟨69, true, (30363/125000)⟩, ⟨126, true, (29587/200000)⟩, ⟨189, true, (274607/1000000)⟩, ⟨15, true, (112541/1000000)⟩, ⟨14, true, (2667/25000)⟩, ⟨345, true, (75003/500000)⟩, ⟨578, true, (126219/1000000)⟩, ⟨457, true, (25031/250000)⟩, ⟨357, true, (17509/125000)⟩, ⟨489, true, (88041/500000)⟩, ⟨148, true, (118051/500000)⟩, ⟨48, true, (210437/1000000)⟩, ⟨358, true, (174111/1000000)⟩, ⟨36, true, (48093/500000)⟩, ⟨18, true, (7501/62500)⟩, ⟨569, true, (338599/1000000)⟩, ⟨156, true, (84509/200000)⟩, ⟨139, true, (101407/250000)⟩, ⟨245, true, (18989/50000)⟩, ⟨237, true, (296313/1000000)⟩, ⟨56, true, (382283/1000000)⟩, ⟨25, true, (460347/1000000)⟩, ⟨367, true, (110313/1000000)⟩, ⟨178, true, (11459/40000)⟩, ⟨167, true, (47309/200000)⟩, ⟨137, true, (22843/50000)⟩, ⟨37, true, (416979/1000000)⟩, ⟨568, true, (2397/10000)⟩, ⟨356, true, (637/4000)⟩, ⟨56, false, (149091/250000)⟩, ⟨27, true, (274347/1000000)⟩, ⟨26, true, (32699/250000)⟩, ⟨137, false, (592379/1000000)⟩, ⟨135, false, (427089/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 45, 48, 49, 51, 54, 56, 59, 60, 61, 63, 64, 66, 67, 69, 71, 75, 77, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 113, [54, 38, 55], ⟨359, false, (13951/20000)⟩⟩, ⟨.polynomial 34, [30, 11, 68], ⟨359, true, (446297/1000000)⟩⟩, ⟨.polynomial 36, [30, 16, 72], ⟨145, true, (9063/25000)⟩⟩, ⟨.polynomial 114, [31, 74, 70], ⟨459, true, (71531/250000)⟩⟩, ⟨.polynomial 89, [74, 31, 48], ⟨158, true, (252847/500000)⟩⟩, ⟨.polynomial 90, [32, 72, 14], ⟨589, true, (365203/1000000)⟩⟩, ⟨.polynomial 118, [46, 59], ⟨123, true, (124729/1000000)⟩⟩, ⟨.polynomial 115, [43, 57], ⟨59, true, (14121/100000)⟩⟩]
def state53 : List Endpoint := [⟨59, true, (14121/100000)⟩, ⟨123, true, (124729/1000000)⟩, ⟨589, true, (365203/1000000)⟩, ⟨158, true, (252847/500000)⟩, ⟨459, true, (71531/250000)⟩, ⟨145, true, (9063/25000)⟩, ⟨359, true, (446297/1000000)⟩, ⟨359, false, (13951/20000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 40, [32], ⟨13, true, (112541/1000000)⟩⟩, ⟨.polynomial 41, [6], ⟨134, false, (15937/25000)⟩⟩, ⟨.polynomial 42, [36], ⟨135, false, (424997/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [77, 92, 30, 63, 18, 93, 87], ⟨368, true, (122439/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [77, 91, 98, 63, 3, 5, 1], ⟨137, false, (294443/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [78, 92, 99, 64, 18, 52], ⟨457, true, (101753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [79, 93, 100, 65, 18, 15], ⟨578, true, (31731/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 33, 99, 67, 40, 18, 46], ⟨146, true, (187653/1000000)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (187653/1000000)⟩, ⟨578, true, (31731/250000)⟩, ⟨457, true, (101753/1000000)⟩, ⟨137, false, (294443/500000)⟩, ⟨368, true, (122439/1000000)⟩, ⟨135, false, (424997/500000)⟩, ⟨134, false, (15937/25000)⟩, ⟨13, true, (112541/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [80, 34, 100, 68, 36, 27, 25], ⟨679, true, (156289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 66, 58, 51, 102, 55, 86], ⟨169, true, (28669/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 47, 104, 65, 103, 56, 87], ⟨179, true, (126171/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [80, 67, 37, 99, 107, 43, 54], ⟨16, true, (98559/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [9, 57, 94, 69, 109, 62, 108], ⟨26, true, (16649/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 58, 95, 70, 108, 12], ⟨36, true, (97017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 59, 96, 71, 78, 82], ⟨456, false, (378593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 93, 69, 52, 112, 65, 111], ⟨27, true, (290443/1000000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (290443/1000000)⟩, ⟨456, false, (378593/1000000)⟩, ⟨36, true, (97017/1000000)⟩, ⟨26, true, (16649/125000)⟩, ⟨16, true, (98559/1000000)⟩, ⟨179, true, (126171/1000000)⟩, ⟨169, true, (28669/125000)⟩, ⟨679, true, (156289/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [13, 94, 70, 53, 87, 48], ⟨57, false, (121203/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [14, 95, 71, 54, 14], ⟨157, false, (126531/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [25, 93, 36, 55, 17, 50, 111], ⟨17, true, (50789/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [14, 72, 70, 101, 90, 51, 2], ⟨56, false, (118217/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 73, 71, 102, 105, 43], ⟨346, true, (26651/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [16, 74, 72, 103, 18, 3], ⟨156, false, (596499/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [30, 12, 103, 104, 105, 28], ⟨356, true, (80511/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [31, 13, 104, 105, 57, 28, 27], ⟨456, true, (49809/250000)⟩⟩]
def state56 : List Endpoint := [⟨456, true, (49809/250000)⟩, ⟨356, true, (80511/500000)⟩, ⟨156, false, (596499/1000000)⟩, ⟨346, true, (26651/250000)⟩, ⟨56, false, (118217/200000)⟩, ⟨17, true, (50789/500000)⟩, ⟨157, false, (126531/500000)⟩, ⟨57, false, (121203/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨456, true, (49809/250000)⟩, ⟨356, true, (80511/500000)⟩, ⟨156, false, (596499/1000000)⟩, ⟨346, true, (26651/250000)⟩, ⟨56, false, (118217/200000)⟩, ⟨17, true, (50789/500000)⟩, ⟨27, true, (290443/1000000)⟩, ⟨456, false, (378593/1000000)⟩, ⟨36, true, (97017/1000000)⟩, ⟨26, true, (16649/125000)⟩, ⟨16, true, (98559/1000000)⟩, ⟨179, true, (126171/1000000)⟩, ⟨169, true, (28669/125000)⟩, ⟨679, true, (156289/1000000)⟩, ⟨146, true, (187653/1000000)⟩, ⟨578, true, (31731/250000)⟩, ⟨457, true, (101753/1000000)⟩, ⟨137, false, (294443/500000)⟩, ⟨368, true, (122439/1000000)⟩, ⟨135, false, (424997/500000)⟩, ⟨134, false, (15937/25000)⟩, ⟨13, true, (112541/1000000)⟩, ⟨59, true, (14121/100000)⟩, ⟨123, true, (124729/1000000)⟩, ⟨589, true, (365203/1000000)⟩, ⟨158, true, (252847/500000)⟩, ⟨359, true, (446297/1000000)⟩, ⟨359, false, (13951/20000)⟩, ⟨139, false, (65859/100000)⟩, ⟨125, true, (14909/31250)⟩, ⟨58, true, (99911/200000)⟩, ⟨39, true, (43209/100000)⟩, ⟨34, true, (336283/1000000)⟩, ⟨789, true, (2281/15625)⟩, ⟨168, true, (119587/1000000)⟩, ⟨349, true, (6057/20000)⟩, ⟨147, true, (42349/250000)⟩, ⟨47, true, (91019/500000)⟩, ⟨89, true, (336251/1000000)⟩, ⟨268, true, (21889/200000)⟩, ⟨46, true, (33417/250000)⟩, ⟨69, true, (30363/125000)⟩, ⟨126, true, (29587/200000)⟩, ⟨189, true, (274607/1000000)⟩, ⟨15, true, (112541/1000000)⟩, ⟨345, true, (75003/500000)⟩, ⟨357, true, (17509/125000)⟩, ⟨489, true, (88041/500000)⟩, ⟨148, true, (118051/500000)⟩, ⟨48, true, (210437/1000000)⟩, ⟨358, true, (174111/1000000)⟩, ⟨156, true, (84509/200000)⟩, ⟨139, true, (101407/250000)⟩, ⟨56, true, (382283/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 34, 36, 38, 40, 41, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 56, 58, 61, 62, 63, 64, 65, 69, 70, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [28, 12, 72, 73, 75, 48, 47], ⟨468, true, (124939/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [29, 13, 73, 74, 51, 26, 25], ⟨568, true, (123959/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [60, 68, 72, 18, 34, 88, 33], ⟨37, true, (106411/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 69, 73, 19, 43, 56, 44], ⟨67, true, (20479/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [62, 70, 74, 20, 53, 34, 42], ⟨78, true, (36611/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 71, 75, 21, 81, 79, 57], ⟨137, true, (46497/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [64, 72, 76, 22, 20, 57, 18], ⟨167, true, (241847/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [65, 73, 77, 23, 55, 32, 50], ⟨178, true, (11853/40000)⟩⟩]
def state57 : List Endpoint := [⟨178, true, (11853/40000)⟩, ⟨167, true, (241847/1000000)⟩, ⟨137, true, (46497/100000)⟩, ⟨78, true, (36611/125000)⟩, ⟨67, true, (20479/100000)⟩, ⟨37, true, (106411/250000)⟩, ⟨568, true, (123959/500000)⟩, ⟨468, true, (124939/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [10, 1, 75, 77, 53, 84, 11], ⟨347, true, (173751/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 2, 76, 78, 80, 57, 8], ⟨478, true, (12029/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 43, 76, 25, 11, 28, 82], ⟨367, true, (110893/1000000)⟩⟩, ⟨.polynomial 123, [20, 51, 91], ⟨24, true, (17993/50000)⟩⟩, ⟨.polynomial 48, [18, 97, 90], ⟨25, true, (476443/1000000)⟩⟩, ⟨.polynomial 49, [22, 96, 52], ⟨28, true, (335637/1000000)⟩⟩, ⟨.polynomial 119, [22, 54, 17], ⟨34, true, (337289/1000000)⟩⟩, ⟨.polynomial 93, [23, 56, 87], ⟨39, true, (432921/1000000)⟩⟩]
def state58 : List Endpoint := [⟨39, true, (432921/1000000)⟩, ⟨34, true, (337289/1000000)⟩, ⟨28, true, (335637/1000000)⟩, ⟨25, true, (476443/1000000)⟩, ⟨24, true, (17993/50000)⟩, ⟨367, true, (110893/1000000)⟩, ⟨478, true, (12029/100000)⟩, ⟨347, true, (173751/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 94, [53, 101, 32], ⟨45, true, (376791/1000000)⟩⟩, ⟨.polynomial 51, [102, 13, 84], ⟨56, true, (39079/100000)⟩⟩, ⟨.polynomial 95, [103, 13, 33], ⟨58, true, (128203/250000)⟩⟩, ⟨.polynomial 52, [101, 98, 20], ⟨235, true, (173511/500000)⟩⟩, ⟨.polynomial 53, [102, 97, 9], ⟨237, true, (296893/1000000)⟩⟩, ⟨.polynomial 54, [101, 100, 21], ⟨245, true, (96309/250000)⟩⟩, ⟨.polynomial 124, [102, 64, 36], ⟨124, true, (107147/250000)⟩⟩, ⟨.polynomial 97, [102, 62, 21], ⟨258, true, (450363/1000000)⟩⟩]
def state59 : List Endpoint := [⟨258, true, (450363/1000000)⟩, ⟨124, true, (107147/250000)⟩, ⟨245, true, (96309/250000)⟩, ⟨237, true, (296893/1000000)⟩, ⟨235, true, (173511/500000)⟩, ⟨58, true, (128203/250000)⟩, ⟨56, true, (39079/100000)⟩, ⟨45, true, (376791/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 125, [70, 18, 93], ⟨135, true, (349021/500000)⟩⟩, ⟨.polynomial 56, [98, 43, 59], ⟨138, true, (167513/500000)⟩⟩, ⟨.polynomial 57, [99, 98, 38], ⟨139, true, (51919/125000)⟩⟩, ⟨.polynomial 98, [43, 63, 96], ⟨145, true, (364149/1000000)⟩⟩, ⟨.polynomial 99, [44, 98, 94], ⟨459, true, (287753/1000000)⟩⟩, ⟨.polynomial 58, [98, 96, 22], ⟨156, true, (427847/1000000)⟩⟩, ⟨.polynomial 100, [99, 45, 22], ⟨158, true, (516249/1000000)⟩⟩, ⟨.polynomial 101, [98, 97, 44], ⟨569, true, (342289/1000000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (342289/1000000)⟩, ⟨158, true, (516249/1000000)⟩, ⟨156, true, (427847/1000000)⟩, ⟨459, true, (287753/1000000)⟩, ⟨145, true, (364149/1000000)⟩, ⟨139, true, (51919/125000)⟩, ⟨138, true, (167513/500000)⟩, ⟨135, true, (349021/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 102, [47, 98, 65], ⟨589, true, (91477/250000)⟩⟩, ⟨.polynomial 126, [21, 77, 120, 16, 97], ⟨14, true, (109479/1000000)⟩⟩, ⟨.polynomial 59, [121, 15, 20, 78, 98], ⟨18, true, (123861/1000000)⟩⟩, ⟨.polynomial 103, [121, 108, 56, 36, 54], ⟨36, true, (97251/1000000)⟩⟩, ⟨.polynomial 62, [81, 10, 111, 11, 56], ⟨358, true, (18067/100000)⟩⟩, ⟨.polynomial 2, [12, 109, 63, 110, 65], ⟨356, true, (20199/125000)⟩⟩, ⟨.polynomial 64, [23, 109, 21, 113, 93], ⟨48, true, (3391/15625)⟩⟩, ⟨.polynomial 3, [115, 110, 114, 11, 94], ⟨148, true, (119831/500000)⟩⟩]
def state61 : List Endpoint := [⟨148, true, (119831/500000)⟩, ⟨48, true, (3391/15625)⟩, ⟨356, true, (20199/125000)⟩, ⟨358, true, (18067/100000)⟩, ⟨36, true, (97251/1000000)⟩, ⟨18, true, (123861/1000000)⟩, ⟨14, true, (109479/1000000)⟩, ⟨589, true, (91477/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨148, true, (119831/500000)⟩, ⟨48, true, (3391/15625)⟩, ⟨356, true, (20199/125000)⟩, ⟨358, true, (18067/100000)⟩, ⟨36, true, (97251/1000000)⟩, ⟨18, true, (123861/1000000)⟩, ⟨14, true, (109479/1000000)⟩, ⟨589, true, (91477/250000)⟩, ⟨569, true, (342289/1000000)⟩, ⟨158, true, (516249/1000000)⟩, ⟨156, true, (427847/1000000)⟩, ⟨459, true, (287753/1000000)⟩, ⟨145, true, (364149/1000000)⟩, ⟨139, true, (51919/125000)⟩, ⟨138, true, (167513/500000)⟩, ⟨135, true, (349021/500000)⟩, ⟨258, true, (450363/1000000)⟩, ⟨124, true, (107147/250000)⟩, ⟨245, true, (96309/250000)⟩, ⟨237, true, (296893/1000000)⟩, ⟨235, true, (173511/500000)⟩, ⟨58, true, (128203/250000)⟩, ⟨56, true, (39079/100000)⟩, ⟨45, true, (376791/1000000)⟩, ⟨39, true, (432921/1000000)⟩, ⟨25, true, (476443/1000000)⟩, ⟨367, true, (110893/1000000)⟩, ⟨478, true, (12029/100000)⟩, ⟨347, true, (173751/1000000)⟩, ⟨178, true, (11853/40000)⟩, ⟨167, true, (241847/1000000)⟩, ⟨137, true, (46497/100000)⟩, ⟨78, true, (36611/125000)⟩, ⟨67, true, (20479/100000)⟩, ⟨37, true, (106411/250000)⟩, ⟨568, true, (123959/500000)⟩, ⟨468, true, (124939/1000000)⟩, ⟨56, false, (118217/200000)⟩, ⟨17, true, (50789/500000)⟩, ⟨27, true, (290443/1000000)⟩, ⟨456, false, (378593/1000000)⟩, ⟨26, true, (16649/125000)⟩, ⟨16, true, (98559/1000000)⟩, ⟨179, true, (126171/1000000)⟩, ⟨169, true, (28669/125000)⟩, ⟨146, true, (187653/1000000)⟩, ⟨137, false, (294443/500000)⟩, ⟨368, true, (122439/1000000)⟩, ⟨135, false, (424997/500000)⟩, ⟨13, true, (112541/1000000)⟩, ⟨59, true, (14121/100000)⟩, ⟨123, true, (124729/1000000)⟩, ⟨359, true, (446297/1000000)⟩, ⟨359, false, (13951/20000)⟩, ⟨139, false, (65859/100000)⟩, ⟨125, true, (14909/31250)⟩, ⟨349, true, (6057/20000)⟩, ⟨147, true, (42349/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45, 46, 47, 49, 50, 51, 52, 54, 57, 58, 59, 61, 62, 63, 66, 67, 68, 69, 75, 76, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [78, 11, 56, 75, 59], ⟨489, true, (22437/125000)⟩⟩, ⟨.polynomial 5, [90, 82, 89, 21, 69], ⟨357, true, (140311/1000000)⟩⟩, ⟨.polynomial 104, [25, 83, 90, 20, 70], ⟨457, true, (102707/1000000)⟩⟩, ⟨.polynomial 105, [91, 19, 24, 84, 71], ⟨578, true, (129819/1000000)⟩⟩, ⟨.polynomial 67, [19, 79, 7, 16, 65], ⟨345, true, (155729/1000000)⟩⟩, ⟨.polynomial 9, [54, 77, 92, 20, 59], ⟨15, true, (114463/1000000)⟩⟩, ⟨.polynomial 10, [85, 78, 19, 18, 54], ⟨149, true, (224379/1000000)⟩⟩, ⟨.polynomial 106, [21, 79, 20, 16, 55], ⟨189, true, (144461/500000)⟩⟩]
def state62 : List Endpoint := [⟨189, true, (144461/500000)⟩, ⟨149, true, (224379/1000000)⟩, ⟨15, true, (114463/1000000)⟩, ⟨345, true, (155729/1000000)⟩, ⟨578, true, (129819/1000000)⟩, ⟨457, true, (102707/1000000)⟩, ⟨357, true, (140311/1000000)⟩, ⟨489, true, (22437/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 120, [91, 18, 90, 53, 48], ⟨126, true, (30239/200000)⟩⟩, ⟨.polynomial 71, [60, 97, 40, 34, 28, 3, 75], ⟨127, true, (304753/1000000)⟩⟩, ⟨.polynomial 12, [82, 14, 23, 32, 62, 52, 58], ⟨69, true, (5067/20000)⟩⟩, ⟨.polynomial 13, [83, 45, 24, 99, 63, 49, 59], ⟨79, true, (145349/1000000)⟩⟩, ⟨.polynomial 107, [48, 37, 98, 30, 13, 94, 76], ⟨46, true, (69051/500000)⟩⟩, ⟨.polynomial 77, [88, 98, 16, 96, 91, 95, 72], ⟨268, true, (55719/500000)⟩⟩, ⟨.polynomial 108, [35, 27, 21, 63, 64, 28, 62], ⟨89, true, (88673/250000)⟩⟩, ⟨.polynomial 121, [27, 62, 15, 17, 90, 92, 76], ⟨346, true, (54783/500000)⟩⟩]
def state63 : List Endpoint := [⟨346, true, (54783/500000)⟩, ⟨89, true, (88673/250000)⟩, ⟨268, true, (55719/500000)⟩, ⟨46, true, (69051/500000)⟩, ⟨79, true, (145349/1000000)⟩, ⟨69, true, (5067/20000)⟩, ⟨127, true, (304753/1000000)⟩, ⟨126, true, (30239/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 21, [105, 90, 66, 44, 40, 13, 69], ⟨47, true, (191443/1000000)⟩⟩, ⟨.polynomial 22, [32, 44, 31, 14, 20, 74, 78], ⟨347, true, (71/400)⟩⟩, ⟨.polynomial 23, [33, 92, 90, 0, 31, 15, 71], ⟨147, true, (88943/500000)⟩⟩, ⟨.polynomial 109, [34, 18, 33, 30, 22, 12, 80], ⟨349, true, (156219/500000)⟩⟩, ⟨.polynomial 82, [35, 106, 14, 67, 69, 55, 86], ⟨168, true, (121887/1000000)⟩⟩, ⟨.polynomial 127, [16, 65, 33, 97, 100, 29, 69], ⟨469, true, (252773/1000000)⟩⟩, ⟨.polynomial 110, [40, 65, 77, 96, 39, 92, 85], ⟨279, true, (230781/1000000)⟩⟩, ⟨.polynomial 27, [18, 66, 38, 97, 102, 93, 86], ⟨379, true, (107749/500000)⟩⟩]
def state64 : List Endpoint := [⟨379, true, (107749/500000)⟩, ⟨279, true, (230781/1000000)⟩, ⟨469, true, (252773/1000000)⟩, ⟨168, true, (121887/1000000)⟩, ⟨349, true, (156219/500000)⟩, ⟨147, true, (88943/500000)⟩, ⟨347, true, (71/400)⟩, ⟨47, true, (191443/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [99, 0, 27, 98, 102, 94, 83], ⟨789, true, (37167/250000)⟩⟩, ⟨.polynomial 117, [29, 12, 9], ⟨34, true, (344919/1000000)⟩⟩, ⟨.polynomial 112, [30, 112, 73], ⟨38, true, (31269/100000)⟩⟩, ⟨.polynomial 30, [31, 16, 103], ⟨39, true, (443601/1000000)⟩⟩, ⟨.polynomial 31, [11, 116, 25], ⟨45, true, (7743/20000)⟩⟩, ⟨.polynomial 86, [117, 61, 25], ⟨58, true, (515707/1000000)⟩⟩, ⟨.polynomial 33, [115, 112, 32], ⟨235, true, (43449/125000)⟩⟩, ⟨.polynomial 122, [114, 22, 76], ⟨124, true, (53981/125000)⟩⟩]
def state65 : List Endpoint := [⟨124, true, (53981/125000)⟩, ⟨235, true, (43449/125000)⟩, ⟨58, true, (515707/1000000)⟩, ⟨45, true, (7743/20000)⟩, ⟨39, true, (443601/1000000)⟩, ⟨38, true, (31269/100000)⟩, ⟨34, true, (344919/1000000)⟩, ⟨789, true, (37167/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨124, true, (53981/125000)⟩, ⟨235, true, (43449/125000)⟩, ⟨58, true, (515707/1000000)⟩, ⟨45, true, (7743/20000)⟩, ⟨39, true, (443601/1000000)⟩, ⟨38, true, (31269/100000)⟩, ⟨34, true, (344919/1000000)⟩, ⟨789, true, (37167/250000)⟩, ⟨379, true, (107749/500000)⟩, ⟨279, true, (230781/1000000)⟩, ⟨469, true, (252773/1000000)⟩, ⟨168, true, (121887/1000000)⟩, ⟨349, true, (156219/500000)⟩, ⟨147, true, (88943/500000)⟩, ⟨47, true, (191443/1000000)⟩, ⟨346, true, (54783/500000)⟩, ⟨89, true, (88673/250000)⟩, ⟨268, true, (55719/500000)⟩, ⟨46, true, (69051/500000)⟩, ⟨79, true, (145349/1000000)⟩, ⟨69, true, (5067/20000)⟩, ⟨127, true, (304753/1000000)⟩, ⟨126, true, (30239/200000)⟩, ⟨189, true, (144461/500000)⟩, ⟨15, true, (114463/1000000)⟩, ⟨345, true, (155729/1000000)⟩, ⟨578, true, (129819/1000000)⟩, ⟨457, true, (102707/1000000)⟩, ⟨357, true, (140311/1000000)⟩, ⟨489, true, (22437/125000)⟩, ⟨148, true, (119831/500000)⟩, ⟨48, true, (3391/15625)⟩, ⟨356, true, (20199/125000)⟩, ⟨358, true, (18067/100000)⟩, ⟨36, true, (97251/1000000)⟩, ⟨18, true, (123861/1000000)⟩, ⟨14, true, (109479/1000000)⟩, ⟨569, true, (342289/1000000)⟩, ⟨156, true, (427847/1000000)⟩, ⟨139, true, (51919/125000)⟩, ⟨245, true, (96309/250000)⟩, ⟨237, true, (296893/1000000)⟩, ⟨56, true, (39079/100000)⟩, ⟨25, true, (476443/1000000)⟩, ⟨367, true, (110893/1000000)⟩, ⟨178, true, (11853/40000)⟩, ⟨167, true, (241847/1000000)⟩, ⟨137, true, (46497/100000)⟩, ⟨67, true, (20479/100000)⟩, ⟨37, true, (106411/250000)⟩, ⟨568, true, (123959/500000)⟩, ⟨56, false, (118217/200000)⟩, ⟨27, true, (290443/1000000)⟩, ⟨26, true, (16649/125000)⟩, ⟨137, false, (294443/500000)⟩, ⟨135, false, (424997/500000)⟩, ⟨359, true, (446297/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 45, 50, 51, 54, 57, 58, 61, 62, 63, 65, 66, 67, 69, 71, 73, 78, 80, 84, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 87, [79, 21, 71], ⟨125, true, (490753/1000000)⟩⟩, ⟨.polynomial 88, [81, 18, 51], ⟨258, true, (113089/250000)⟩⟩, ⟨.polynomial 128, [30, 49, 73], ⟨135, true, (698281/1000000)⟩⟩, ⟨.polynomial 113, [58, 59, 60], ⟨139, false, (652697/1000000)⟩⟩, ⟨.polynomial 113, [59, 43, 61], ⟨359, false, (341821/500000)⟩⟩, ⟨.polynomial 34, [33, 13, 73], ⟨359, true, (448809/1000000)⟩⟩, ⟨.polynomial 36, [33, 19, 77], ⟨145, true, (373593/1000000)⟩⟩, ⟨.polynomial 114, [34, 79, 75], ⟨459, true, (288707/1000000)⟩⟩]
def state66 : List Endpoint := [⟨459, true, (288707/1000000)⟩, ⟨145, true, (373593/1000000)⟩, ⟨359, true, (448809/1000000)⟩, ⟨359, false, (341821/500000)⟩, ⟨139, false, (652697/1000000)⟩, ⟨135, true, (698281/1000000)⟩, ⟨258, true, (113089/250000)⟩, ⟨125, true, (490753/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 89, [79, 34, 53], ⟨158, true, (64893/125000)⟩⟩, ⟨.polynomial 90, [35, 77, 16], ⟨589, true, (371487/1000000)⟩⟩, ⟨.polynomial 118, [51, 64], ⟨123, true, (125987/1000000)⟩⟩, ⟨.polynomial 115, [48, 62], ⟨59, true, (28903/200000)⟩⟩, ⟨.polynomial 40, [36], ⟨13, true, (114463/1000000)⟩⟩, ⟨.polynomial 41, [6], ⟨134, false, (626407/1000000)⟩⟩, ⟨.polynomial 42, [39], ⟨135, false, (844271/1000000)⟩⟩, ⟨.polynomial 42, [12], ⟨345, false, (301719/1000000)⟩⟩]
def state67 : List Endpoint := [⟨345, false, (301719/1000000)⟩, ⟨135, false, (844271/1000000)⟩, ⟨134, false, (626407/1000000)⟩, ⟨13, true, (114463/1000000)⟩, ⟨59, true, (28903/200000)⟩, ⟨123, true, (125987/1000000)⟩, ⟨589, true, (371487/1000000)⟩, ⟨158, true, (64893/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 97, 34, 69, 21, 98, 92], ⟨368, true, (12261/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 96, 103, 69, 104, 18], ⟨357, true, (35097/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [84, 97, 104, 70, 5, 7, 3], ⟨137, false, (584277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [85, 98, 105, 71, 22, 59], ⟨457, true, (13013/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [86, 99, 106, 72, 22, 18], ⟨578, true, (65239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [86, 38, 105, 74, 57, 21, 51], ⟨146, true, (19169/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [87, 39, 106, 75, 41, 31, 29], ⟨679, true, (1999/12500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [87, 55, 65, 57, 108, 62, 93], ⟨169, true, (118361/500000)⟩⟩]
def state68 : List Endpoint := [⟨169, true, (118361/500000)⟩, ⟨679, true, (1999/12500)⟩, ⟨146, true, (19169/100000)⟩, ⟨578, true, (65239/500000)⟩, ⟨457, true, (13013/125000)⟩, ⟨137, false, (584277/1000000)⟩, ⟨357, true, (35097/250000)⟩, ⟨368, true, (12261/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 6, 110, 73, 109, 63, 94], ⟨179, true, (127203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [76, 94, 73, 111, 60, 84, 36], ⟨178, false, (134137/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [88, 76, 43, 106, 114, 50, 61], ⟨16, true, (99289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [12, 65, 102, 59, 116, 70, 115], ⟨26, true, (135237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 66, 103, 60, 115, 15], ⟨36, true, (19671/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 67, 104, 61, 13, 90], ⟨456, false, (74679/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 101, 77, 12, 119, 73, 118], ⟨27, true, (12167/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [16, 102, 78, 13, 95, 55], ⟨57, false, (228999/1000000)⟩⟩]
def state69 : List Endpoint := [⟨57, false, (228999/1000000)⟩, ⟨27, true, (12167/40000)⟩, ⟨456, false, (74679/200000)⟩, ⟨36, true, (19671/200000)⟩, ⟨26, true, (135237/1000000)⟩, ⟨16, true, (99289/1000000)⟩, ⟨178, false, (134137/250000)⟩, ⟨179, true, (127203/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [17, 103, 79, 14, 17], ⟨157, false, (238913/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [28, 101, 41, 15, 20, 57, 118], ⟨17, true, (20537/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [15, 80, 78, 109, 98, 58, 2], ⟨56, false, (585353/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [16, 81, 79, 110, 20, 2], ⟨156, false, (587677/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [32, 12, 110, 111, 33, 30], ⟨356, true, (163443/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [33, 13, 111, 112, 62, 30, 29], ⟨456, true, (102859/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [34, 14, 112, 113, 114, 68, 67], ⟨468, true, (126221/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [35, 15, 113, 114, 72, 30, 29], ⟨568, true, (128043/500000)⟩⟩]
def state70 : List Endpoint := [⟨568, true, (128043/500000)⟩, ⟨468, true, (126221/1000000)⟩, ⟨456, true, (102859/500000)⟩, ⟨356, true, (163443/1000000)⟩, ⟨156, false, (587677/1000000)⟩, ⟨56, false, (585353/1000000)⟩, ⟨17, true, (20537/200000)⟩, ⟨157, false, (238913/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨568, true, (128043/500000)⟩, ⟨468, true, (126221/1000000)⟩, ⟨456, true, (102859/500000)⟩, ⟨356, true, (163443/1000000)⟩, ⟨156, false, (587677/1000000)⟩, ⟨56, false, (585353/1000000)⟩, ⟨17, true, (20537/200000)⟩, ⟨27, true, (12167/40000)⟩, ⟨456, false, (74679/200000)⟩, ⟨36, true, (19671/200000)⟩, ⟨26, true, (135237/1000000)⟩, ⟨16, true, (99289/1000000)⟩, ⟨178, false, (134137/250000)⟩, ⟨179, true, (127203/1000000)⟩, ⟨169, true, (118361/500000)⟩, ⟨679, true, (1999/12500)⟩, ⟨146, true, (19169/100000)⟩, ⟨578, true, (65239/500000)⟩, ⟨457, true, (13013/125000)⟩, ⟨137, false, (584277/1000000)⟩, ⟨357, true, (35097/250000)⟩, ⟨368, true, (12261/100000)⟩, ⟨345, false, (301719/1000000)⟩, ⟨135, false, (844271/1000000)⟩, ⟨134, false, (626407/1000000)⟩, ⟨13, true, (114463/1000000)⟩, ⟨59, true, (28903/200000)⟩, ⟨123, true, (125987/1000000)⟩, ⟨158, true, (64893/125000)⟩, ⟨359, false, (341821/500000)⟩, ⟨139, false, (652697/1000000)⟩, ⟨135, true, (698281/1000000)⟩, ⟨125, true, (490753/1000000)⟩, ⟨58, true, (515707/1000000)⟩, ⟨39, true, (443601/1000000)⟩, ⟨34, true, (344919/1000000)⟩, ⟨789, true, (37167/250000)⟩, ⟨379, true, (107749/500000)⟩, ⟨469, true, (252773/1000000)⟩, ⟨168, true, (121887/1000000)⟩, ⟨349, true, (156219/500000)⟩, ⟨147, true, (88943/500000)⟩, ⟨47, true, (191443/1000000)⟩, ⟨346, true, (54783/500000)⟩, ⟨89, true, (88673/250000)⟩, ⟨268, true, (55719/500000)⟩, ⟨46, true, (69051/500000)⟩, ⟨69, true, (5067/20000)⟩, ⟨126, true, (30239/200000)⟩, ⟨189, true, (144461/500000)⟩, ⟨15, true, (114463/1000000)⟩, ⟨345, true, (155729/1000000)⟩, ⟨148, true, (119831/500000)⟩, ⟨48, true, (3391/15625)⟩, ⟨156, true, (427847/1000000)⟩, ⟨139, true, (51919/125000)⟩, ⟨56, true, (39079/100000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 35, 36, 37, 39, 42, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 70, 71, 78, 79, 82, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [60, 68, 72, 18, 35, 87, 34], ⟨37, true, (216851/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [61, 69, 73, 19, 47, 57, 48], ⟨67, true, (52961/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [62, 70, 74, 20, 55, 35, 46], ⟨78, true, (304501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 71, 75, 21, 80, 34, 58], ⟨137, true, (117941/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [64, 72, 76, 22, 20, 58, 18], ⟨167, true, (247053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [65, 73, 77, 23, 57, 33, 54], ⟨178, true, (30431/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [10, 1, 75, 77, 57, 83, 49], ⟨347, true, (178797/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 2, 76, 78, 80, 59, 8], ⟨478, true, (60733/500000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (60733/500000)⟩, ⟨347, true, (178797/1000000)⟩, ⟨178, true, (30431/100000)⟩, ⟨167, true, (247053/1000000)⟩, ⟨137, true, (117941/250000)⟩, ⟨78, true, (304501/1000000)⟩, ⟨67, true, (52961/250000)⟩, ⟨37, true, (216851/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 44, 76, 25, 11, 29, 82], ⟨367, true, (55841/500000)⟩⟩, ⟨.polynomial 123, [19, 55, 90], ⟨24, true, (366339/1000000)⟩⟩, ⟨.polynomial 48, [17, 96, 89], ⟨25, true, (19607/40000)⟩⟩, ⟨.polynomial 49, [21, 95, 56], ⟨28, true, (13587/40000)⟩⟩, ⟨.polynomial 119, [21, 58, 55], ⟨34, true, (346023/1000000)⟩⟩, ⟨.polynomial 93, [22, 60, 87], ⟨39, true, (88941/200000)⟩⟩, ⟨.polynomial 94, [56, 100, 32], ⟨45, true, (388547/1000000)⟩⟩, ⟨.polynomial 51, [101, 13, 84], ⟨56, true, (99461/250000)⟩⟩]
def state72 : List Endpoint := [⟨56, true, (99461/250000)⟩, ⟨45, true, (388547/1000000)⟩, ⟨39, true, (88941/200000)⟩, ⟨34, true, (346023/1000000)⟩, ⟨28, true, (13587/40000)⟩, ⟨25, true, (19607/40000)⟩, ⟨24, true, (366339/1000000)⟩, ⟨367, true, (55841/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 95, [102, 13, 33], ⟨58, true, (527979/1000000)⟩⟩, ⟨.polynomial 52, [100, 97, 20], ⟨235, true, (349443/1000000)⟩⟩, ⟨.polynomial 53, [101, 96, 9], ⟨237, true, (148841/500000)⟩⟩, ⟨.polynomial 54, [100, 99, 21], ⟨245, true, (195859/500000)⟩⟩, ⟨.polynomial 124, [101, 68, 36], ⟨124, true, (87177/200000)⟩⟩, ⟨.polynomial 97, [101, 66, 21], ⟨258, true, (115131/250000)⟩⟩, ⟨.polynomial 125, [42, 18, 93], ⟨135, true, (11018/15625)⟩⟩, ⟨.polynomial 55, [43, 60, 91], ⟨359, true, (224443/500000)⟩⟩]
def state73 : List Endpoint := [⟨359, true, (224443/500000)⟩, ⟨135, true, (11018/15625)⟩, ⟨258, true, (115131/250000)⟩, ⟨124, true, (87177/200000)⟩, ⟨245, true, (195859/500000)⟩, ⟨237, true, (148841/500000)⟩, ⟨235, true, (349443/1000000)⟩, ⟨58, true, (527979/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 129, [43, 99, 15], ⟨167, false, (75919/200000)⟩⟩, ⟨.polynomial 56, [100, 46, 64], ⟨138, true, (337497/1000000)⟩⟩, ⟨.polynomial 57, [101, 100, 40], ⟨139, true, (211361/500000)⟩⟩, ⟨.polynomial 98, [45, 68, 98], ⟨145, true, (37499/100000)⟩⟩, ⟨.polynomial 99, [46, 100, 96], ⟨459, true, (36263/125000)⟩⟩, ⟨.polynomial 58, [100, 98, 24], ⟨156, true, (433053/1000000)⟩⟩, ⟨.polynomial 101, [99, 98, 45], ⟨569, true, (1081/3125)⟩⟩, ⟨.polynomial 102, [48, 99, 67], ⟨589, true, (186073/500000)⟩⟩]
def state74 : List Endpoint := [⟨589, true, (186073/500000)⟩, ⟨569, true, (1081/3125)⟩, ⟨156, true, (433053/1000000)⟩, ⟨459, true, (36263/125000)⟩, ⟨145, true, (37499/100000)⟩, ⟨139, true, (211361/500000)⟩, ⟨138, true, (337497/1000000)⟩, ⟨167, false, (75919/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 126, [22, 82, 120, 17, 98], ⟨14, true, (5657/50000)⟩⟩, ⟨.polynomial 59, [121, 16, 21, 83, 99], ⟨18, true, (12751/100000)⟩⟩, ⟨.polynomial 103, [121, 109, 59, 37, 57], ⟨36, true, (19721/200000)⟩⟩, ⟨.polynomial 62, [86, 9, 111, 12, 59], ⟨358, true, (94297/500000)⟩⟩, ⟨.polynomial 2, [13, 110, 12, 111, 66], ⟨356, true, (164433/1000000)⟩⟩, ⟨.polynomial 64, [24, 110, 22, 113, 59], ⟨48, true, (226419/1000000)⟩⟩, ⟨.polynomial 3, [115, 111, 114, 10, 60], ⟨148, true, (61601/250000)⟩⟩, ⟨.polynomial 66, [115, 10, 79, 112, 61], ⟨489, true, (185723/1000000)⟩⟩]
def state75 : List Endpoint := [⟨489, true, (185723/1000000)⟩, ⟨148, true, (61601/250000)⟩, ⟨48, true, (226419/1000000)⟩, ⟨356, true, (164433/1000000)⟩, ⟨358, true, (94297/500000)⟩, ⟨36, true, (19721/200000)⟩, ⟨18, true, (12751/100000)⟩, ⟨14, true, (5657/50000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨489, true, (185723/1000000)⟩, ⟨148, true, (61601/250000)⟩, ⟨48, true, (226419/1000000)⟩, ⟨356, true, (164433/1000000)⟩, ⟨358, true, (94297/500000)⟩, ⟨36, true, (19721/200000)⟩, ⟨18, true, (12751/100000)⟩, ⟨14, true, (5657/50000)⟩, ⟨589, true, (186073/500000)⟩, ⟨569, true, (1081/3125)⟩, ⟨156, true, (433053/1000000)⟩, ⟨459, true, (36263/125000)⟩, ⟨145, true, (37499/100000)⟩, ⟨139, true, (211361/500000)⟩, ⟨138, true, (337497/1000000)⟩, ⟨167, false, (75919/200000)⟩, ⟨359, true, (224443/500000)⟩, ⟨135, true, (11018/15625)⟩, ⟨258, true, (115131/250000)⟩, ⟨124, true, (87177/200000)⟩, ⟨245, true, (195859/500000)⟩, ⟨237, true, (148841/500000)⟩, ⟨235, true, (349443/1000000)⟩, ⟨58, true, (527979/1000000)⟩, ⟨56, true, (99461/250000)⟩, ⟨45, true, (388547/1000000)⟩, ⟨39, true, (88941/200000)⟩, ⟨25, true, (19607/40000)⟩, ⟨367, true, (55841/500000)⟩, ⟨478, true, (60733/500000)⟩, ⟨347, true, (178797/1000000)⟩, ⟨178, true, (30431/100000)⟩, ⟨167, true, (247053/1000000)⟩, ⟨137, true, (117941/250000)⟩, ⟨78, true, (304501/1000000)⟩, ⟨67, true, (52961/250000)⟩, ⟨37, true, (216851/500000)⟩, ⟨568, true, (128043/500000)⟩, ⟨468, true, (126221/1000000)⟩, ⟨56, false, (585353/1000000)⟩, ⟨17, true, (20537/200000)⟩, ⟨27, true, (12167/40000)⟩, ⟨456, false, (74679/200000)⟩, ⟨26, true, (135237/1000000)⟩, ⟨16, true, (99289/1000000)⟩, ⟨178, false, (134137/250000)⟩, ⟨179, true, (127203/1000000)⟩, ⟨169, true, (118361/500000)⟩, ⟨146, true, (19169/100000)⟩, ⟨137, false, (584277/1000000)⟩, ⟨368, true, (12261/100000)⟩, ⟨345, false, (301719/1000000)⟩, ⟨135, false, (844271/1000000)⟩, ⟨13, true, (114463/1000000)⟩, ⟨59, true, (28903/200000)⟩, ⟨123, true, (125987/1000000)⟩, ⟨359, false, (341821/500000)⟩, ⟨139, false, (652697/1000000)⟩, ⟨125, true, (490753/1000000)⟩, ⟨469, true, (252773/1000000)⟩, ⟨147, true, (88943/500000)⟩, ⟨15, true, (114463/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56, 59, 61, 62, 63, 65, 66, 67, 69, 70, 72, 78, 81, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 5, [90, 82, 89, 22, 71], ⟨357, true, (140637/1000000)⟩⟩, ⟨.polynomial 104, [26, 83, 90, 21, 72], ⟨457, true, (52583/500000)⟩⟩, ⟨.polynomial 105, [91, 20, 25, 84, 73], ⟨578, true, (133233/1000000)⟩⟩, ⟨.polynomial 130, [64, 2, 92, 20, 72], ⟨157, true, (18637/200000)⟩⟩, ⟨.polynomial 9, [57, 79, 92, 21, 61], ⟨15, true, (116783/1000000)⟩⟩, ⟨.polynomial 10, [86, 80, 18, 17, 57], ⟨149, true, (117253/500000)⟩⟩, ⟨.polynomial 120, [90, 16, 89, 54, 48], ⟨126, true, (77801/500000)⟩⟩, ⟨.polynomial 131, [91, 16, 90, 66, 49], ⟨269, true, (74557/500000)⟩⟩]
def state76 : List Endpoint := [⟨269, true, (74557/500000)⟩, ⟨126, true, (77801/500000)⟩, ⟨149, true, (117253/500000)⟩, ⟨15, true, (116783/1000000)⟩, ⟨157, true, (18637/200000)⟩, ⟨578, true, (133233/1000000)⟩, ⟨457, true, (52583/500000)⟩, ⟨357, true, (140637/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 132, [41, 82, 36, 4, 23], ⟨357, true, (142997/1000000)⟩⟩, ⟨.polynomial 71, [64, 98, 42, 36, 30, 4, 78], ⟨127, true, (158431/500000)⟩⟩, ⟨.polynomial 12, [85, 15, 23, 34, 26, 54, 62], ⟨69, true, (5257/20000)⟩⟩, ⟨.polynomial 13, [86, 47, 24, 100, 27, 51, 63], ⟨79, true, (74467/500000)⟩⟩, ⟨.polynomial 107, [50, 39, 99, 32, 14, 95, 79], ⟨46, true, (142669/1000000)⟩⟩, ⟨.polynomial 77, [90, 99, 17, 97, 93, 96, 64], ⟨268, true, (57731/500000)⟩⟩, ⟨.polynomial 18, [39, 27, 25, 67, 68, 95, 66], ⟨49, true, (153261/500000)⟩⟩, ⟨.polynomial 108, [38, 28, 23, 68, 69, 29, 67], ⟨89, true, (18629/50000)⟩⟩]
def state77 : List Endpoint := [⟨89, true, (18629/50000)⟩, ⟨49, true, (153261/500000)⟩, ⟨268, true, (57731/500000)⟩, ⟨46, true, (142669/1000000)⟩, ⟨79, true, (74467/500000)⟩, ⟨69, true, (5257/20000)⟩, ⟨127, true, (158431/500000)⟩, ⟨357, true, (142997/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 121, [28, 66, 17, 19, 93, 95, 80], ⟨346, true, (28339/250000)⟩⟩, ⟨.polynomial 21, [107, 93, 71, 47, 43, 15, 73], ⟨47, true, (100307/500000)⟩⟩, ⟨.polynomial 22, [35, 47, 32, 16, 22, 78, 82], ⟨347, true, (36861/200000)⟩⟩, ⟨.polynomial 23, [36, 95, 94, 0, 32, 17, 75], ⟨147, true, (93013/500000)⟩⟩, ⟨.polynomial 109, [37, 20, 34, 31, 24, 14, 84], ⟨349, true, (325377/1000000)⟩⟩, ⟨.polynomial 80, [98, 54, 25, 1, 101, 17, 66], ⟨345, true, (163309/1000000)⟩⟩, ⟨.polynomial 82, [39, 109, 17, 72, 75, 59, 91], ⟨168, true, (62299/500000)⟩⟩, ⟨.polynomial 127, [1, 70, 35, 101, 104, 32, 75], ⟨469, true, (260991/1000000)⟩⟩]
def state78 : List Endpoint := [⟨469, true, (260991/1000000)⟩, ⟨168, true, (62299/500000)⟩, ⟨345, true, (163309/1000000)⟩, ⟨349, true, (325377/1000000)⟩, ⟨147, true, (93013/500000)⟩, ⟨347, true, (36861/200000)⟩, ⟨47, true, (100307/500000)⟩, ⟨346, true, (28339/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 110, [44, 70, 82, 100, 43, 97, 90], ⟨279, true, (236291/1000000)⟩⟩, ⟨.polynomial 27, [3, 71, 42, 101, 106, 98, 91], ⟨379, true, (109301/500000)⟩⟩, ⟨.polynomial 84, [103, 0, 30, 102, 106, 99, 77], ⟨789, true, (154177/1000000)⟩⟩, ⟨.polynomial 117, [32, 14, 10], ⟨34, true, (35463/100000)⟩⟩, ⟨.polynomial 112, [33, 115, 78], ⟨38, true, (62843/200000)⟩⟩, ⟨.polynomial 30, [34, 18, 107], ⟨39, true, (90891/200000)⟩⟩, ⟨.polynomial 31, [12, 119, 28], ⟨45, true, (19939/50000)⟩⟩, ⟨.polynomial 86, [120, 65, 28], ⟨58, true, (265367/500000)⟩⟩]
def state79 : List Endpoint := [⟨58, true, (265367/500000)⟩, ⟨45, true, (19939/50000)⟩, ⟨39, true, (90891/200000)⟩, ⟨38, true, (62843/200000)⟩, ⟨34, true, (35463/100000)⟩, ⟨789, true, (154177/1000000)⟩, ⟨379, true, (109301/500000)⟩, ⟨279, true, (236291/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨58, true, (265367/500000)⟩, ⟨45, true, (19939/50000)⟩, ⟨39, true, (90891/200000)⟩, ⟨38, true, (62843/200000)⟩, ⟨34, true, (35463/100000)⟩, ⟨789, true, (154177/1000000)⟩, ⟨379, true, (109301/500000)⟩, ⟨279, true, (236291/1000000)⟩, ⟨469, true, (260991/1000000)⟩, ⟨168, true, (62299/500000)⟩, ⟨345, true, (163309/1000000)⟩, ⟨349, true, (325377/1000000)⟩, ⟨147, true, (93013/500000)⟩, ⟨47, true, (100307/500000)⟩, ⟨346, true, (28339/250000)⟩, ⟨89, true, (18629/50000)⟩, ⟨49, true, (153261/500000)⟩, ⟨268, true, (57731/500000)⟩, ⟨46, true, (142669/1000000)⟩, ⟨79, true, (74467/500000)⟩, ⟨69, true, (5257/20000)⟩, ⟨127, true, (158431/500000)⟩, ⟨357, true, (142997/1000000)⟩, ⟨269, true, (74557/500000)⟩, ⟨126, true, (77801/500000)⟩, ⟨15, true, (116783/1000000)⟩, ⟨157, true, (18637/200000)⟩, ⟨578, true, (133233/1000000)⟩, ⟨457, true, (52583/500000)⟩, ⟨489, true, (185723/1000000)⟩, ⟨148, true, (61601/250000)⟩, ⟨48, true, (226419/1000000)⟩, ⟨356, true, (164433/1000000)⟩, ⟨358, true, (94297/500000)⟩, ⟨36, true, (19721/200000)⟩, ⟨18, true, (12751/100000)⟩, ⟨14, true, (5657/50000)⟩, ⟨569, true, (1081/3125)⟩, ⟨139, true, (211361/500000)⟩, ⟨359, true, (224443/500000)⟩, ⟨245, true, (195859/500000)⟩, ⟨237, true, (148841/500000)⟩, ⟨56, true, (99461/250000)⟩, ⟨25, true, (19607/40000)⟩, ⟨367, true, (55841/500000)⟩, ⟨178, true, (30431/100000)⟩, ⟨167, true, (247053/1000000)⟩, ⟨137, true, (117941/250000)⟩, ⟨67, true, (52961/250000)⟩, ⟨37, true, (216851/500000)⟩, ⟨568, true, (128043/500000)⟩, ⟨56, false, (585353/1000000)⟩, ⟨27, true, (12167/40000)⟩, ⟨26, true, (135237/1000000)⟩, ⟨146, true, (19169/100000)⟩, ⟨137, false, (584277/1000000)⟩, ⟨135, false, (844271/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 45, 48, 52, 53, 56, 59, 60, 63, 64, 65, 67, 68, 69, 71, 73, 75, 80, 81, 84, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 122, [79, 24, 54], ⟨124, true, (110073/250000)⟩⟩, ⟨.polynomial 133, [80, 24, 9], ⟨249, true, (100621/200000)⟩⟩, ⟨.polynomial 88, [80, 19, 52], ⟨258, true, (116137/250000)⟩⟩, ⟨.polynomial 128, [25, 50, 29], ⟨135, true, (353973/500000)⟩⟩, ⟨.polynomial 113, [60, 43, 61], ⟨139, false, (128877/200000)⟩⟩, ⟨.polynomial 113, [61, 43, 62], ⟨359, false, (670549/1000000)⟩⟩, ⟨.polynomial 34, [28, 12, 74], ⟨359, true, (454599/1000000)⟩⟩, ⟨.polynomial 36, [35, 19, 33], ⟨145, true, (384377/1000000)⟩⟩]
def state80 : List Endpoint := [⟨145, true, (384377/1000000)⟩, ⟨359, true, (454599/1000000)⟩, ⟨359, false, (670549/1000000)⟩, ⟨139, false, (128877/200000)⟩, ⟨135, true, (353973/500000)⟩, ⟨258, true, (116137/250000)⟩, ⟨249, true, (100621/200000)⟩, ⟨124, true, (110073/250000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 114, [36, 79, 76], ⟨459, true, (145583/500000)⟩⟩, ⟨.polynomial 37, [35, 78, 55], ⟨156, true, (216619/500000)⟩⟩, ⟨.polynomial 89, [36, 37, 55], ⟨158, true, (66341/125000)⟩⟩, ⟨.polynomial 90, [38, 79, 16], ⟨589, true, (38041/100000)⟩⟩, ⟨.polynomial 118, [53, 67], ⟨123, true, (127663/1000000)⟩⟩, ⟨.polynomial 115, [50, 64], ⟨59, true, (147987/1000000)⟩⟩, ⟨.polynomial 40, [39], ⟨13, true, (116783/1000000)⟩⟩, ⟨.polynomial 41, [7], ⟨134, false, (615623/1000000)⟩⟩]
def state81 : List Endpoint := [⟨134, false, (615623/1000000)⟩, ⟨13, true, (116783/1000000)⟩, ⟨59, true, (147987/1000000)⟩, ⟨123, true, (127663/1000000)⟩, ⟨589, true, (38041/100000)⟩, ⟨158, true, (66341/125000)⟩, ⟨156, true, (216619/500000)⟩, ⟨459, true, (145583/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 42, [26], ⟨135, false, (836691/1000000)⟩⟩, ⟨.polynomial 42, [13], ⟨345, false, (146027/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [85, 97, 36, 71, 21, 98, 93], ⟨368, true, (24563/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [85, 96, 103, 71, 4, 6, 2], ⟨137, false, (289101/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [86, 97, 104, 72, 21, 60], ⟨457, true, (21309/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [87, 98, 105, 73, 21, 18], ⟨578, true, (67073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [87, 39, 104, 75, 58, 21, 52], ⟨146, true, (197311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [88, 40, 105, 76, 39, 21, 52], ⟨469, true, (65309/250000)⟩⟩]
def state82 : List Endpoint := [⟨469, true, (65309/250000)⟩, ⟨146, true, (197311/1000000)⟩, ⟨578, true, (67073/500000)⟩, ⟨457, true, (21309/200000)⟩, ⟨137, false, (289101/500000)⟩, ⟨368, true, (24563/200000)⟩, ⟨345, false, (146027/500000)⟩, ⟨135, false, (836691/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [89, 41, 106, 77, 43, 31, 29], ⟨679, true, (4107/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 57, 67, 59, 108, 63, 95], ⟨169, true, (121331/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [90, 48, 110, 75, 51, 22], ⟨157, true, (94169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 49, 111, 76, 110, 65, 97], ⟨179, true, (25597/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [79, 97, 76, 112, 63, 87, 37], ⟨178, false, (532573/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [91, 79, 46, 107, 115, 54, 64], ⟨16, true, (50059/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [13, 20, 104, 62, 117, 73, 116], ⟨26, true, (68573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [14, 21, 105, 63, 116, 16], ⟨36, true, (10009/100000)⟩⟩]
def state83 : List Endpoint := [⟨36, true, (10009/100000)⟩, ⟨26, true, (68573/500000)⟩, ⟨16, true, (50059/500000)⟩, ⟨178, false, (532573/1000000)⟩, ⟨179, true, (25597/200000)⟩, ⟨157, true, (94169/1000000)⟩, ⟨169, true, (121331/500000)⟩, ⟨679, true, (4107/25000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 22, 106, 64, 14, 93], ⟨456, false, (72959/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 6, 80, 55, 120, 76, 119], ⟨27, true, (63389/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [17, 7, 81, 56, 98, 59], ⟨57, false, (212529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [18, 8, 82, 57, 18], ⟨157, false, (22193/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 104, 42, 58, 21, 61, 119], ⟨17, true, (104051/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [17, 83, 81, 111, 101, 62, 2], ⟨56, false, (115569/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [18, 84, 82, 112, 21, 2], ⟨156, false, (576201/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [34, 13, 112, 113, 35, 32], ⟨356, true, (83891/500000)⟩⟩]
def state84 : List Endpoint := [⟨356, true, (83891/500000)⟩, ⟨156, false, (576201/1000000)⟩, ⟨56, false, (115569/200000)⟩, ⟨17, true, (104051/1000000)⟩, ⟨157, false, (22193/100000)⟩, ⟨57, false, (212529/1000000)⟩, ⟨27, true, (63389/200000)⟩, ⟨456, false, (72959/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨356, true, (83891/500000)⟩, ⟨156, false, (576201/1000000)⟩, ⟨56, false, (115569/200000)⟩, ⟨17, true, (104051/1000000)⟩, ⟨27, true, (63389/200000)⟩, ⟨456, false, (72959/200000)⟩, ⟨36, true, (10009/100000)⟩, ⟨26, true, (68573/500000)⟩, ⟨16, true, (50059/500000)⟩, ⟨178, false, (532573/1000000)⟩, ⟨179, true, (25597/200000)⟩, ⟨157, true, (94169/1000000)⟩, ⟨169, true, (121331/500000)⟩, ⟨679, true, (4107/25000)⟩, ⟨469, true, (65309/250000)⟩, ⟨146, true, (197311/1000000)⟩, ⟨578, true, (67073/500000)⟩, ⟨457, true, (21309/200000)⟩, ⟨137, false, (289101/500000)⟩, ⟨368, true, (24563/200000)⟩, ⟨345, false, (146027/500000)⟩, ⟨135, false, (836691/1000000)⟩, ⟨134, false, (615623/1000000)⟩, ⟨13, true, (116783/1000000)⟩, ⟨59, true, (147987/1000000)⟩, ⟨589, true, (38041/100000)⟩, ⟨158, true, (66341/125000)⟩, ⟨156, true, (216619/500000)⟩, ⟨459, true, (145583/500000)⟩, ⟨145, true, (384377/1000000)⟩, ⟨359, true, (454599/1000000)⟩, ⟨359, false, (670549/1000000)⟩, ⟨139, false, (128877/200000)⟩, ⟨135, true, (353973/500000)⟩, ⟨58, true, (265367/500000)⟩, ⟨39, true, (90891/200000)⟩, ⟨34, true, (35463/100000)⟩, ⟨789, true, (154177/1000000)⟩, ⟨168, true, (62299/500000)⟩, ⟨345, true, (163309/1000000)⟩, ⟨349, true, (325377/1000000)⟩, ⟨147, true, (93013/500000)⟩, ⟨47, true, (100307/500000)⟩, ⟨346, true, (28339/250000)⟩, ⟨89, true, (18629/50000)⟩, ⟨268, true, (57731/500000)⟩, ⟨46, true, (142669/1000000)⟩, ⟨69, true, (5257/20000)⟩, ⟨127, true, (158431/500000)⟩, ⟨357, true, (142997/1000000)⟩, ⟨126, true, (77801/500000)⟩, ⟨15, true, (116783/1000000)⟩, ⟨489, true, (185723/1000000)⟩, ⟨148, true, (61601/250000)⟩, ⟨48, true, (226419/1000000)⟩, ⟨358, true, (94297/500000)⟩, ⟨139, true, (211361/500000)⟩, ⟨56, true, (99461/250000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 42, 44, 45, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 64, 65, 69, 70, 71, 73, 78, 82, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [32, 12, 74, 75, 39, 29, 28], ⟨456, true, (213667/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [33, 13, 75, 76, 77, 54, 53], ⟨468, true, (128521/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [34, 14, 76, 77, 57, 28, 27], ⟨568, true, (53131/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [64, 72, 75, 20, 39, 89, 38], ⟨37, true, (44229/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [65, 73, 76, 21, 50, 61, 51], ⟨67, true, (27321/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [66, 74, 77, 22, 59, 39, 49], ⟨78, true, (158781/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [67, 75, 78, 23, 83, 39, 62], ⟨137, true, (239077/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [68, 76, 79, 24, 22, 34, 19], ⟨167, true, (252929/1000000)⟩⟩]
def state85 : List Endpoint := [⟨167, true, (252929/1000000)⟩, ⟨137, true, (239077/500000)⟩, ⟨78, true, (158781/500000)⟩, ⟨67, true, (27321/125000)⟩, ⟨37, true, (44229/100000)⟩, ⟨568, true, (53131/200000)⟩, ⟨468, true, (128521/1000000)⟩, ⟨456, true, (213667/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 0, 78, 19, 47, 85, 51], ⟨347, true, (185489/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [10, 1, 79, 20, 82, 62, 7], ⟨478, true, (30891/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [69, 47, 79, 26, 10, 29, 84], ⟨367, true, (56601/500000)⟩⟩, ⟨.polynomial 123, [18, 57, 91], ⟨24, true, (74563/200000)⟩⟩, ⟨.polynomial 48, [16, 97, 90], ⟨25, true, (100589/200000)⟩⟩, ⟨.polynomial 49, [20, 96, 58], ⟨28, true, (43201/125000)⟩⟩, ⟨.polynomial 119, [20, 60, 57], ⟨34, true, (71223/200000)⟩⟩, ⟨.polynomial 93, [21, 62, 89], ⟨39, true, (22797/50000)⟩⟩]
def state86 : List Endpoint := [⟨39, true, (22797/50000)⟩, ⟨34, true, (71223/200000)⟩, ⟨28, true, (43201/125000)⟩, ⟨25, true, (100589/200000)⟩, ⟨24, true, (74563/200000)⟩, ⟨367, true, (56601/500000)⟩, ⟨478, true, (30891/250000)⟩, ⟨347, true, (185489/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 94, [58, 101, 33], ⟨45, true, (400159/1000000)⟩⟩, ⟨.polynomial 51, [102, 12, 87], ⟨56, true, (50571/125000)⟩⟩, ⟨.polynomial 95, [103, 12, 34], ⟨58, true, (136177/250000)⟩⟩, ⟨.polynomial 54, [99, 98, 18], ⟨245, true, (399667/1000000)⟩⟩, ⟨.polynomial 124, [100, 70, 35], ⟨124, true, (445913/1000000)⟩⟩, ⟨.polynomial 96, [99, 69, 32], ⟨125, true, (504031/1000000)⟩⟩, ⟨.polynomial 97, [101, 67, 19], ⟨258, true, (474117/1000000)⟩⟩, ⟨.polynomial 125, [72, 16, 34], ⟨135, true, (17883/25000)⟩⟩]
def state87 : List Endpoint := [⟨135, true, (17883/25000)⟩, ⟨258, true, (474117/1000000)⟩, ⟨125, true, (504031/1000000)⟩, ⟨124, true, (445913/1000000)⟩, ⟨245, true, (399667/1000000)⟩, ⟨58, true, (136177/250000)⟩, ⟨56, true, (50571/125000)⟩, ⟨45, true, (400159/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 129, [42, 99, 13], ⟨167, false, (93/250)⟩⟩, ⟨.polynomial 56, [100, 44, 63], ⟨138, true, (340413/1000000)⟩⟩, ⟨.polynomial 57, [101, 100, 38], ⟨139, true, (214331/500000)⟩⟩, ⟨.polynomial 98, [44, 68, 38], ⟨145, true, (19337/50000)⟩⟩, ⟨.polynomial 99, [45, 100, 97], ⟨459, true, (58509/200000)⟩⟩, ⟨.polynomial 58, [40, 99, 21], ⟨156, true, (220049/500000)⟩⟩, ⟨.polynomial 101, [100, 99, 43], ⟨569, true, (8757/25000)⟩⟩, ⟨.polynomial 102, [47, 100, 68], ⟨589, true, (381323/1000000)⟩⟩]
def state88 : List Endpoint := [⟨589, true, (381323/1000000)⟩, ⟨569, true, (8757/25000)⟩, ⟨156, true, (220049/500000)⟩, ⟨459, true, (58509/200000)⟩, ⟨145, true, (19337/50000)⟩, ⟨139, true, (214331/500000)⟩, ⟨138, true, (340413/1000000)⟩, ⟨167, false, (93/250)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨589, true, (381323/1000000)⟩, ⟨569, true, (8757/25000)⟩, ⟨156, true, (220049/500000)⟩, ⟨459, true, (58509/200000)⟩, ⟨145, true, (19337/50000)⟩, ⟨139, true, (214331/500000)⟩, ⟨138, true, (340413/1000000)⟩, ⟨167, false, (93/250)⟩, ⟨135, true, (17883/25000)⟩, ⟨258, true, (474117/1000000)⟩, ⟨125, true, (504031/1000000)⟩, ⟨124, true, (445913/1000000)⟩, ⟨245, true, (399667/1000000)⟩, ⟨58, true, (136177/250000)⟩, ⟨56, true, (50571/125000)⟩, ⟨45, true, (400159/1000000)⟩, ⟨39, true, (22797/50000)⟩, ⟨34, true, (71223/200000)⟩, ⟨28, true, (43201/125000)⟩, ⟨25, true, (100589/200000)⟩, ⟨24, true, (74563/200000)⟩, ⟨367, true, (56601/500000)⟩, ⟨478, true, (30891/250000)⟩, ⟨347, true, (185489/1000000)⟩, ⟨167, true, (252929/1000000)⟩, ⟨137, true, (239077/500000)⟩, ⟨67, true, (27321/125000)⟩, ⟨37, true, (44229/100000)⟩, ⟨568, true, (53131/200000)⟩, ⟨468, true, (128521/1000000)⟩, ⟨356, true, (83891/500000)⟩, ⟨56, false, (115569/200000)⟩, ⟨17, true, (104051/1000000)⟩, ⟨27, true, (63389/200000)⟩, ⟨456, false, (72959/200000)⟩, ⟨16, true, (50059/500000)⟩, ⟨178, false, (532573/1000000)⟩, ⟨179, true, (25597/200000)⟩, ⟨469, true, (65309/250000)⟩, ⟨146, true, (197311/1000000)⟩, ⟨368, true, (24563/200000)⟩, ⟨345, false, (146027/500000)⟩, ⟨135, false, (836691/1000000)⟩, ⟨134, false, (615623/1000000)⟩, ⟨13, true, (116783/1000000)⟩, ⟨59, true, (147987/1000000)⟩, ⟨359, true, (454599/1000000)⟩, ⟨359, false, (670549/1000000)⟩, ⟨139, false, (128877/200000)⟩, ⟨345, true, (163309/1000000)⟩, ⟨349, true, (325377/1000000)⟩, ⟨357, true, (142997/1000000)⟩, ⟨15, true, (116783/1000000)⟩, ⟨48, true, (226419/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 34, 35, 36, 37, 40, 41, 42, 46, 47, 51, 52, 53, 54, 55, 56, 62, 63, 64, 71, 72, 81, 83, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 126, [20, 52, 83, 15, 63], ⟨14, true, (117033/1000000)⟩⟩, ⟨.polynomial 59, [84, 14, 19, 53, 64], ⟨18, true, (131911/1000000)⟩⟩, ⟨.polynomial 134, [17, 81, 55, 16, 62], ⟨46, true, (18371/125000)⟩⟩, ⟨.polynomial 103, [85, 74, 47, 33, 45], ⟨36, true, (50279/500000)⟩⟩, ⟨.polynomial 62, [53, 10, 76, 12, 47], ⟨358, true, (198363/1000000)⟩⟩, ⟨.polynomial 2, [13, 75, 51, 76, 53], ⟨356, true, (84423/500000)⟩⟩, ⟨.polynomial 64, [23, 75, 21, 78, 47], ⟨48, true, (240823/1000000)⟩⟩, ⟨.polynomial 3, [80, 76, 79, 11, 48], ⟨148, true, (2583/10000)⟩⟩]
def state89 : List Endpoint := [⟨148, true, (2583/10000)⟩, ⟨48, true, (240823/1000000)⟩, ⟨356, true, (84423/500000)⟩, ⟨358, true, (198363/1000000)⟩, ⟨36, true, (50279/500000)⟩, ⟨46, true, (18371/125000)⟩, ⟨18, true, (131911/1000000)⟩, ⟨14, true, (117033/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 66, [80, 11, 58, 77, 49], ⟨489, true, (196767/1000000)⟩⟩, ⟨.polynomial 104, [24, 83, 90, 21, 72], ⟨457, true, (53901/500000)⟩⟩, ⟨.polynomial 105, [91, 19, 23, 84, 73], ⟨578, true, (137319/1000000)⟩⟩, ⟨.polynomial 130, [63, 62, 92, 19, 72], ⟨157, true, (94951/1000000)⟩⟩, ⟨.polynomial 67, [20, 81, 7, 16, 68], ⟨345, true, (170659/1000000)⟩⟩, ⟨.polynomial 9, [57, 80, 93, 21, 61], ⟨15, true, (30023/250000)⟩⟩, ⟨.polynomial 10, [87, 81, 19, 18, 56], ⟨149, true, (245313/1000000)⟩⟩, ⟨.polynomial 135, [12, 90, 29, 91, 49], ⟨26, true, (140607/1000000)⟩⟩]
def state90 : List Endpoint := [⟨26, true, (140607/1000000)⟩, ⟨149, true, (245313/1000000)⟩, ⟨15, true, (30023/250000)⟩, ⟨345, true, (170659/1000000)⟩, ⟨157, true, (94951/1000000)⟩, ⟨578, true, (137319/1000000)⟩, ⟨457, true, (53901/500000)⟩, ⟨489, true, (196767/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 120, [92, 18, 91, 55, 50], ⟨126, true, (162499/1000000)⟩⟩, ⟨.polynomial 131, [93, 18, 92, 55, 51], ⟨269, true, (77949/500000)⟩⟩, ⟨.polynomial 132, [43, 84, 39, 6, 25], ⟨357, true, (9277/62500)⟩⟩, ⟨.polynomial 136, [86, 36, 24, 34, 65, 18, 61], ⟨49, true, (308183/1000000)⟩⟩, ⟨.polynomial 12, [87, 16, 25, 34, 66, 55, 62], ⟨69, true, (136423/500000)⟩⟩, ⟨.polynomial 13, [88, 48, 26, 102, 67, 53, 63], ⟨79, true, (76671/500000)⟩⟩, ⟨.polynomial 107, [51, 41, 101, 34, 15, 97, 81], ⟨46, true, (148463/1000000)⟩⟩, ⟨.polynomial 77, [92, 101, 18, 99, 95, 98, 64], ⟨268, true, (61197/500000)⟩⟩]
def state91 : List Endpoint := [⟨268, true, (61197/500000)⟩, ⟨46, true, (148463/1000000)⟩, ⟨79, true, (76671/500000)⟩, ⟨69, true, (136423/500000)⟩, ⟨49, true, (308183/1000000)⟩, ⟨357, true, (9277/62500)⟩, ⟨269, true, (77949/500000)⟩, ⟨126, true, (162499/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 15, [92, 106, 2, 11, 4, 5, 71], ⟨47, true, (101749/500000)⟩⟩, ⟨.polynomial 17, [62, 12, 93, 33, 10, 6, 72], ⟨147, true, (46521/250000)⟩⟩, ⟨.polynomial 137, [1, 32, 48, 70, 19, 51, 69], ⟨78, true, (80753/250000)⟩⟩, ⟨.polynomial 108, [40, 32, 27, 71, 72, 33, 69], ⟨89, true, (392503/1000000)⟩⟩, ⟨.polynomial 138, [2, 68, 50, 99, 20, 49, 64], ⟨346, true, (3731/31250)⟩⟩, ⟨.polynomial 21, [111, 97, 74, 52, 45, 19, 76], ⟨47, true, (210489/1000000)⟩⟩, ⟨.polynomial 22, [38, 52, 36, 20, 25, 4, 86], ⟨347, true, (193007/1000000)⟩⟩, ⟨.polynomial 23, [39, 99, 98, 0, 36, 21, 78], ⟨147, true, (48723/250000)⟩⟩]
def state92 : List Endpoint := [⟨147, true, (48723/250000)⟩, ⟨347, true, (193007/1000000)⟩, ⟨47, true, (210489/1000000)⟩, ⟨346, true, (3731/31250)⟩, ⟨89, true, (392503/1000000)⟩, ⟨78, true, (80753/250000)⟩, ⟨147, true, (46521/250000)⟩, ⟨47, true, (101749/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨147, true, (48723/250000)⟩, ⟨47, true, (210489/1000000)⟩, ⟨346, true, (3731/31250)⟩, ⟨89, true, (392503/1000000)⟩, ⟨78, true, (80753/250000)⟩, ⟨268, true, (61197/500000)⟩, ⟨46, true, (148463/1000000)⟩, ⟨79, true, (76671/500000)⟩, ⟨69, true, (136423/500000)⟩, ⟨357, true, (9277/62500)⟩, ⟨269, true, (77949/500000)⟩, ⟨126, true, (162499/1000000)⟩, ⟨26, true, (140607/1000000)⟩, ⟨149, true, (245313/1000000)⟩, ⟨15, true, (30023/250000)⟩, ⟨157, true, (94951/1000000)⟩, ⟨578, true, (137319/1000000)⟩, ⟨457, true, (53901/500000)⟩, ⟨489, true, (196767/1000000)⟩, ⟨148, true, (2583/10000)⟩, ⟨48, true, (240823/1000000)⟩, ⟨356, true, (84423/500000)⟩, ⟨358, true, (198363/1000000)⟩, ⟨36, true, (50279/500000)⟩, ⟨18, true, (131911/1000000)⟩, ⟨14, true, (117033/1000000)⟩, ⟨569, true, (8757/25000)⟩, ⟨459, true, (58509/200000)⟩, ⟨139, true, (214331/500000)⟩, ⟨138, true, (340413/1000000)⟩, ⟨135, true, (17883/25000)⟩, ⟨125, true, (504031/1000000)⟩, ⟨124, true, (445913/1000000)⟩, ⟨245, true, (399667/1000000)⟩, ⟨56, true, (50571/125000)⟩, ⟨25, true, (100589/200000)⟩, ⟨367, true, (56601/500000)⟩, ⟨167, true, (252929/1000000)⟩, ⟨137, true, (239077/500000)⟩, ⟨67, true, (27321/125000)⟩, ⟨37, true, (44229/100000)⟩, ⟨568, true, (53131/200000)⟩, ⟨56, false, (115569/200000)⟩, ⟨27, true, (63389/200000)⟩, ⟨178, false, (532573/1000000)⟩, ⟨179, true, (25597/200000)⟩, ⟨146, true, (197311/1000000)⟩, ⟨368, true, (24563/200000)⟩, ⟨345, false, (146027/500000)⟩, ⟨135, false, (836691/1000000)⟩, ⟨13, true, (116783/1000000)⟩, ⟨359, true, (454599/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 2, 3, 4, 5, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 33, 35, 37, 38, 40, 42, 43, 44, 46, 51, 53, 56, 57, 58, 59, 60, 63, 65, 68, 69, 71, 72, 73, 74, 76, 78, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 109, [30, 18, 29, 27, 22, 13, 54], ⟨349, true, (1076/3125)⟩⟩, ⟨.polynomial 80, [68, 39, 23, 1, 71, 16, 45], ⟨345, true, (172667/1000000)⟩⟩, ⟨.polynomial 80, [69, 40, 24, 2, 72, 17, 50], ⟨178, true, (157433/500000)⟩⟩, ⟨.polynomial 82, [33, 80, 17, 50, 53, 44, 62], ⟨168, true, (128121/1000000)⟩⟩, ⟨.polynomial 110, [37, 49, 35, 70, 36, 67, 60], ⟨279, true, (60589/250000)⟩⟩, ⟨.polynomial 27, [3, 50, 35, 71, 76, 68, 61], ⟨379, true, (222547/1000000)⟩⟩, ⟨.polynomial 84, [73, 0, 28, 72, 76, 69, 54], ⟨789, true, (81823/500000)⟩⟩, ⟨.polynomial 85, [19, 13, 81], ⟨24, true, (38207/100000)⟩⟩]
def state93 : List Endpoint := [⟨24, true, (38207/100000)⟩, ⟨789, true, (81823/500000)⟩, ⟨379, true, (222547/1000000)⟩, ⟨279, true, (60589/250000)⟩, ⟨168, true, (128121/1000000)⟩, ⟨178, true, (157433/500000)⟩, ⟨345, true, (172667/1000000)⟩, ⟨349, true, (1076/3125)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 139, [20, 85, 13], ⟨28, true, (356001/1000000)⟩⟩, ⟨.polynomial 117, [32, 15, 11], ⟨34, true, (368413/1000000)⟩⟩, ⟨.polynomial 112, [33, 87, 57], ⟨38, true, (316373/1000000)⟩⟩, ⟨.polynomial 30, [34, 19, 79], ⟨39, true, (116601/250000)⟩⟩, ⟨.polynomial 31, [13, 91, 29], ⟨45, true, (411291/1000000)⟩⟩, ⟨.polynomial 86, [92, 17, 29], ⟨58, true, (553331/1000000)⟩⟩, ⟨.polynomial 140, [90, 24, 82], ⟨239, true, (170949/500000)⟩⟩, ⟨.polynomial 122, [89, 26, 61], ⟨124, true, (45281/100000)⟩⟩]
def state94 : List Endpoint := [⟨124, true, (45281/100000)⟩, ⟨239, true, (170949/500000)⟩, ⟨58, true, (553331/1000000)⟩, ⟨45, true, (411291/1000000)⟩, ⟨39, true, (116601/250000)⟩, ⟨38, true, (316373/1000000)⟩, ⟨34, true, (368413/1000000)⟩, ⟨28, true, (356001/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 88, [89, 21, 57], ⟨258, true, (481049/1000000)⟩⟩, ⟨.polynomial 128, [26, 55, 32], ⟨135, true, (721537/1000000)⟩⟩, ⟨.polynomial 113, [67, 69, 70], ⟨139, false, (157773/250000)⟩⟩, ⟨.polynomial 113, [68, 47, 71], ⟨359, false, (657029/1000000)⟩⟩, ⟨.polynomial 34, [29, 14, 83], ⟨359, true, (463979/1000000)⟩⟩, ⟨.polynomial 141, [90, 68, 17], ⟨138, true, (5374/15625)⟩⟩, ⟨.polynomial 36, [39, 22, 37], ⟨145, true, (79529/200000)⟩⟩, ⟨.polynomial 114, [40, 89, 86], ⟨459, true, (146901/500000)⟩⟩]
def state95 : List Endpoint := [⟨459, true, (146901/500000)⟩, ⟨145, true, (79529/200000)⟩, ⟨138, true, (5374/15625)⟩, ⟨359, true, (463979/1000000)⟩, ⟨359, false, (657029/1000000)⟩, ⟨139, false, (157773/250000)⟩, ⟨135, true, (721537/1000000)⟩, ⟨258, true, (481049/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 37, [39, 88, 61], ⟨156, true, (5511/12500)⟩⟩, ⟨.polynomial 89, [40, 41, 22], ⟨158, true, (8549/15625)⟩⟩, ⟨.polynomial 90, [42, 89, 19], ⟨589, true, (78793/200000)⟩⟩, ⟨.polynomial 142, [12, 8], ⟨123, true, (6549/50000)⟩⟩, ⟨.polynomial 115, [54, 70], ⟨59, true, (152423/1000000)⟩⟩, ⟨.polynomial 40, [43], ⟨13, true, (30023/250000)⟩⟩, ⟨.polynomial 41, [7], ⟨134, false, (120471/200000)⟩⟩, ⟨.polynomial 42, [29], ⟨135, false, (827333/1000000)⟩⟩]
def state96 : List Endpoint := [⟨135, false, (827333/1000000)⟩, ⟨134, false, (120471/200000)⟩, ⟨13, true, (30023/250000)⟩, ⟨59, true, (152423/1000000)⟩, ⟨123, true, (6549/50000)⟩, ⟨589, true, (78793/200000)⟩, ⟨158, true, (8549/15625)⟩, ⟨156, true, (5511/12500)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 42, [14], ⟨345, false, (278463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [95, 107, 39, 45, 22, 108, 103], ⟨368, true, (61553/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [95, 106, 113, 77, 4, 6, 2], ⟨137, false, (570473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [96, 107, 114, 78, 22, 68], ⟨457, true, (109303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [97, 108, 115, 79, 22, 19], ⟨578, true, (17427/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [97, 42, 114, 49, 62, 21, 56], ⟨146, true, (51449/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [98, 43, 115, 50, 45, 33, 31], ⟨679, true, (170241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [98, 60, 73, 62, 117, 67, 104], ⟨169, true, (247933/1000000)⟩⟩]
def state97 : List Endpoint := [⟨169, true, (247933/1000000)⟩, ⟨679, true, (170241/1000000)⟩, ⟨146, true, (51449/250000)⟩, ⟨578, true, (17427/125000)⟩, ⟨457, true, (109303/1000000)⟩, ⟨137, false, (570473/1000000)⟩, ⟨368, true, (61553/500000)⟩, ⟨345, false, (278463/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨169, true, (247933/1000000)⟩, ⟨679, true, (170241/1000000)⟩, ⟨146, true, (51449/250000)⟩, ⟨578, true, (17427/125000)⟩, ⟨457, true, (109303/1000000)⟩, ⟨137, false, (570473/1000000)⟩, ⟨368, true, (61553/500000)⟩, ⟨345, false, (278463/1000000)⟩, ⟨135, false, (827333/1000000)⟩, ⟨134, false, (120471/200000)⟩, ⟨13, true, (30023/250000)⟩, ⟨59, true, (152423/1000000)⟩, ⟨589, true, (78793/200000)⟩, ⟨158, true, (8549/15625)⟩, ⟨156, true, (5511/12500)⟩, ⟨459, true, (146901/500000)⟩, ⟨145, true, (79529/200000)⟩, ⟨138, true, (5374/15625)⟩, ⟨359, true, (463979/1000000)⟩, ⟨359, false, (657029/1000000)⟩, ⟨139, false, (157773/250000)⟩, ⟨135, true, (721537/1000000)⟩, ⟨58, true, (553331/1000000)⟩, ⟨39, true, (116601/250000)⟩, ⟨34, true, (368413/1000000)⟩, ⟨28, true, (356001/1000000)⟩, ⟨24, true, (38207/100000)⟩, ⟨789, true, (81823/500000)⟩, ⟨379, true, (222547/1000000)⟩, ⟨168, true, (128121/1000000)⟩, ⟨345, true, (172667/1000000)⟩, ⟨349, true, (1076/3125)⟩, ⟨147, true, (48723/250000)⟩, ⟨47, true, (210489/1000000)⟩, ⟨346, true, (3731/31250)⟩, ⟨89, true, (392503/1000000)⟩, ⟨268, true, (61197/500000)⟩, ⟨46, true, (148463/1000000)⟩, ⟨69, true, (136423/500000)⟩, ⟨357, true, (9277/62500)⟩, ⟨15, true, (30023/250000)⟩, ⟨489, true, (196767/1000000)⟩, ⟨148, true, (2583/10000)⟩, ⟨48, true, (240823/1000000)⟩, ⟨356, true, (84423/500000)⟩, ⟨358, true, (198363/1000000)⟩, ⟨18, true, (131911/1000000)⟩, ⟨139, true, (214331/500000)⟩, ⟨56, true, (50571/125000)⟩, ⟨25, true, (100589/200000)⟩, ⟨367, true, (56601/500000)⟩, ⟨167, true, (252929/1000000)⟩, ⟨137, true, (239077/500000)⟩, ⟨67, true, (27321/125000)⟩, ⟨37, true, (44229/100000)⟩, ⟨568, true, (53131/200000)⟩, ⟨56, false, (115569/200000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 28, 30, 31, 32, 33, 34, 36, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49, 54, 58, 59, 60, 61, 62, 64, 68, 74, 75, 76, 77, 78, 79, 80, 81, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [64, 39, 84, 54, 40, 21], ⟨157, true, (19379/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 40, 85, 55, 84, 48, 71], ⟨179, true, (25723/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [58, 71, 55, 86, 48, 61, 31], ⟨178, false, (32957/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [65, 58, 39, 81, 89, 43, 49], ⟨16, true, (101289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 18, 78, 48, 89, 14], ⟨36, true, (102521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,5, true⟩, [13, 19, 79, 49, 13], ⟨356, false, (293453/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 20, 80, 50, 13, 67], ⟨456, false, (352549/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 6, 59, 46, 94, 56, 93], ⟨27, true, (164963/500000)⟩⟩]
def state98 : List Endpoint := [⟨27, true, (164963/500000)⟩, ⟨456, false, (352549/1000000)⟩, ⟨356, false, (293453/1000000)⟩, ⟨36, true, (102521/1000000)⟩, ⟨16, true, (101289/1000000)⟩, ⟨178, false, (32957/62500)⟩, ⟨179, true, (25723/200000)⟩, ⟨157, true, (19379/200000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [16, 7, 60, 47, 72, 48], ⟨57, false, (19113/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [17, 8, 61, 48, 17], ⟨157, false, (200747/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [15, 61, 60, 84, 74, 50, 1], ⟨56, false, (567007/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [16, 62, 61, 85, 20, 43], ⟨146, false, (176429/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [17, 63, 62, 86, 20, 2], ⟨156, false, (280507/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [33, 13, 86, 87, 34, 31], ⟨356, true, (174701/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [34, 14, 87, 88, 44, 30, 29], ⟨456, true, (223671/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [35, 15, 88, 89, 90, 57, 56], ⟨468, true, (2653/20000)⟩⟩]
def state99 : List Endpoint := [⟨468, true, (2653/20000)⟩, ⟨456, true, (223671/1000000)⟩, ⟨356, true, (174701/1000000)⟩, ⟨156, false, (280507/500000)⟩, ⟨146, false, (176429/500000)⟩, ⟨56, false, (567007/1000000)⟩, ⟨157, false, (200747/1000000)⟩, ⟨57, false, (19113/100000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [36, 16, 89, 90, 61, 29, 28], ⟨568, true, (34823/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [77, 85, 88, 21, 41, 102, 40], ⟨37, true, (90713/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [78, 86, 89, 22, 55, 66, 56], ⟨67, true, (28273/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [79, 87, 90, 23, 62, 41, 54], ⟨78, true, (8391/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [80, 88, 91, 24, 96, 41, 67], ⟨137, true, (15087/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [81, 89, 92, 25, 23, 35, 21], ⟨167, true, (260781/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 0, 91, 21, 52, 98, 56], ⟨347, true, (1217/6250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [10, 1, 92, 22, 44, 9], ⟨357, true, (149783/1000000)⟩⟩]
def state100 : List Endpoint := [⟨357, true, (149783/1000000)⟩, ⟨347, true, (1217/6250)⟩, ⟨167, true, (260781/1000000)⟩, ⟨137, true, (15087/31250)⟩, ⟨78, true, (8391/25000)⟩, ⟨67, true, (28273/125000)⟩, ⟨37, true, (90713/200000)⟩, ⟨568, true, (34823/125000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [11, 2, 93, 23, 69, 41, 30], ⟨378, true, (38939/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,9, false⟩, [12, 3, 94, 24, 44, 72, 98], ⟨379, false, (347513/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [13, 4, 95, 25, 98, 68, 10], ⟨478, true, (509/4000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [85, 54, 95, 30, 13, 33, 100], ⟨367, true, (362/3125)⟩⟩, ⟨.polynomial 119, [23, 65, 62], ⟨34, true, (46297/125000)⟩⟩, ⟨.polynomial 143, [11, 113, 5], ⟨35, true, (174087/250000)⟩⟩, ⟨.polynomial 93, [25, 68, 103], ⟨39, true, (468367/1000000)⟩⟩, ⟨.polynomial 94, [64, 115, 35], ⟨45, true, (51599/125000)⟩⟩]
def state101 : List Endpoint := [⟨45, true, (51599/125000)⟩, ⟨39, true, (468367/1000000)⟩, ⟨35, true, (174087/250000)⟩, ⟨34, true, (46297/125000)⟩, ⟨367, true, (362/3125)⟩, ⟨478, true, (509/4000)⟩, ⟨379, false, (347513/1000000)⟩, ⟨378, true, (38939/200000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨45, true, (51599/125000)⟩, ⟨39, true, (468367/1000000)⟩, ⟨35, true, (174087/250000)⟩, ⟨34, true, (46297/125000)⟩, ⟨367, true, (362/3125)⟩, ⟨478, true, (509/4000)⟩, ⟨379, false, (347513/1000000)⟩, ⟨378, true, (38939/200000)⟩, ⟨357, true, (149783/1000000)⟩, ⟨347, true, (1217/6250)⟩, ⟨167, true, (260781/1000000)⟩, ⟨137, true, (15087/31250)⟩, ⟨78, true, (8391/25000)⟩, ⟨67, true, (28273/125000)⟩, ⟨37, true, (90713/200000)⟩, ⟨568, true, (34823/125000)⟩, ⟨468, true, (2653/20000)⟩, ⟨456, true, (223671/1000000)⟩, ⟨356, true, (174701/1000000)⟩, ⟨146, false, (176429/500000)⟩, ⟨56, false, (567007/1000000)⟩, ⟨27, true, (164963/500000)⟩, ⟨456, false, (352549/1000000)⟩, ⟨356, false, (293453/1000000)⟩, ⟨16, true, (101289/1000000)⟩, ⟨178, false, (32957/62500)⟩, ⟨179, true, (25723/200000)⟩, ⟨157, true, (19379/200000)⟩, ⟨169, true, (247933/1000000)⟩, ⟨679, true, (170241/1000000)⟩, ⟨578, true, (17427/125000)⟩, ⟨457, true, (109303/1000000)⟩, ⟨137, false, (570473/1000000)⟩, ⟨368, true, (61553/500000)⟩, ⟨345, false, (278463/1000000)⟩, ⟨135, false, (827333/1000000)⟩, ⟨134, false, (120471/200000)⟩, ⟨13, true, (30023/250000)⟩, ⟨59, true, (152423/1000000)⟩, ⟨359, false, (657029/1000000)⟩, ⟨139, false, (157773/250000)⟩, ⟨28, true, (356001/1000000)⟩, ⟨24, true, (38207/100000)⟩, ⟨379, true, (222547/1000000)⟩, ⟨168, true, (128121/1000000)⟩, ⟨345, true, (172667/1000000)⟩, ⟨349, true, (1076/3125)⟩, ⟨147, true, (48723/250000)⟩, ⟨15, true, (30023/250000)⟩, ⟨48, true, (240823/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 51, 52, 57, 58, 60, 61, 62, 63, 64, 72, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 51, [77, 13, 62], ⟨56, true, (51523/125000)⟩⟩, ⟨.polynomial 95, [78, 13, 31], ⟨58, true, (71007/125000)⟩⟩, ⟨.polynomial 54, [74, 73, 19], ⟨245, true, (409671/1000000)⟩⟩, ⟨.polynomial 125, [11, 14, 30], ⟨135, true, (364731/500000)⟩⟩, ⟨.polynomial 55, [12, 47, 65], ⟨359, true, (46533/100000)⟩⟩, ⟨.polynomial 129, [37, 9, 15], ⟨136, false, (48463/250000)⟩⟩, ⟨.polynomial 129, [38, 73, 10], ⟨167, false, (361633/1000000)⟩⟩, ⟨.polynomial 56, [74, 40, 51], ⟨138, true, (344227/1000000)⟩⟩]
def state102 : List Endpoint := [⟨138, true, (344227/1000000)⟩, ⟨167, false, (361633/1000000)⟩, ⟨136, false, (48463/250000)⟩, ⟨359, true, (46533/100000)⟩, ⟨135, true, (364731/500000)⟩, ⟨245, true, (409671/1000000)⟩, ⟨58, true, (71007/125000)⟩, ⟨56, true, (51523/125000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 57, [75, 74, 36], ⟨139, true, (433933/1000000)⟩⟩, ⟨.polynomial 98, [40, 56, 36], ⟨145, true, (40109/100000)⟩⟩, ⟨.polynomial 99, [41, 74, 71], ⟨459, true, (295303/1000000)⟩⟩, ⟨.polynomial 58, [38, 73, 21], ⟨156, true, (112669/250000)⟩⟩, ⟨.polynomial 101, [74, 73, 41], ⟨569, true, (356241/1000000)⟩⟩, ⟨.polynomial 126, [55, 61, 91, 13, 72], ⟨14, true, (24427/200000)⟩⟩, ⟨.polynomial 59, [92, 12, 55, 62, 73], ⟨18, true, (34631/250000)⟩⟩, ⟨.polynomial 134, [15, 90, 64, 14, 71], ⟨46, true, (157049/1000000)⟩⟩]
def state103 : List Endpoint := [⟨46, true, (157049/1000000)⟩, ⟨18, true, (34631/250000)⟩, ⟨14, true, (24427/200000)⟩, ⟨569, true, (356241/1000000)⟩, ⟨156, true, (112669/250000)⟩, ⟨459, true, (295303/1000000)⟩, ⟨145, true, (40109/100000)⟩, ⟨139, true, (433933/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 103, [18, 83, 53, 34, 51], ⟨36, true, (51817/500000)⟩⟩, ⟨.polynomial 62, [62, 9, 85, 13, 53], ⟨358, true, (105649/500000)⟩⟩, ⟨.polynomial 2, [14, 84, 13, 85, 58], ⟨356, true, (44017/250000)⟩⟩, ⟨.polynomial 64, [22, 84, 19, 87, 53], ⟨48, true, (261559/1000000)⟩⟩, ⟨.polynomial 3, [89, 85, 88, 10, 54], ⟨148, true, (2757/10000)⟩⟩, ⟨.polynomial 66, [89, 10, 67, 86, 55], ⟨489, true, (106809/500000)⟩⟩, ⟨.polynomial 104, [22, 92, 99, 19, 81], ⟨457, true, (110853/1000000)⟩⟩, ⟨.polynomial 130, [71, 31, 100, 19, 80], ⟨157, true, (97921/1000000)⟩⟩]
def state104 : List Endpoint := [⟨157, true, (97921/1000000)⟩, ⟨457, true, (110853/1000000)⟩, ⟨489, true, (106809/500000)⟩, ⟨148, true, (2757/10000)⟩, ⟨48, true, (261559/1000000)⟩, ⟨356, true, (44017/250000)⟩, ⟨358, true, (105649/500000)⟩, ⟨36, true, (51817/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 9, [61, 87, 100, 20, 64], ⟨15, true, (125193/1000000)⟩⟩, ⟨.polynomial 144, [15, 69, 4, 13, 77], ⟨146, true, (209261/1000000)⟩⟩, ⟨.polynomial 135, [10, 97, 25, 98, 48], ⟨26, true, (150159/1000000)⟩⟩, ⟨.polynomial 120, [99, 15, 98, 1, 49], ⟨126, true, (87043/500000)⟩⟩, ⟨.polynomial 145, [95, 15, 94, 16, 51], ⟨169, true, (10229/40000)⟩⟩, ⟨.polynomial 146, [38, 55, 40, 93, 35], ⟨147, true, (100633/500000)⟩⟩, ⟨.polynomial 132, [41, 92, 34, 6, 23], ⟨357, true, (77761/500000)⟩⟩, ⟨.polynomial 147, [21, 106, 19, 11, 48, 16, 87], ⟨146, true, (42479/200000)⟩⟩]
def state105 : List Endpoint := [⟨146, true, (42479/200000)⟩, ⟨357, true, (77761/500000)⟩, ⟨147, true, (100633/500000)⟩, ⟨169, true, (10229/40000)⟩, ⟨126, true, (87043/500000)⟩, ⟨26, true, (150159/1000000)⟩, ⟨146, true, (209261/1000000)⟩, ⟨15, true, (125193/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨146, true, (42479/200000)⟩, ⟨357, true, (77761/500000)⟩, ⟨147, true, (100633/500000)⟩, ⟨169, true, (10229/40000)⟩, ⟨126, true, (87043/500000)⟩, ⟨26, true, (150159/1000000)⟩, ⟨15, true, (125193/1000000)⟩, ⟨157, true, (97921/1000000)⟩, ⟨457, true, (110853/1000000)⟩, ⟨489, true, (106809/500000)⟩, ⟨148, true, (2757/10000)⟩, ⟨356, true, (44017/250000)⟩, ⟨358, true, (105649/500000)⟩, ⟨36, true, (51817/500000)⟩, ⟨46, true, (157049/1000000)⟩, ⟨18, true, (34631/250000)⟩, ⟨14, true, (24427/200000)⟩, ⟨145, true, (40109/100000)⟩, ⟨139, true, (433933/1000000)⟩, ⟨138, true, (344227/1000000)⟩, ⟨136, false, (48463/250000)⟩, ⟨359, true, (46533/100000)⟩, ⟨135, true, (364731/500000)⟩, ⟨245, true, (409671/1000000)⟩, ⟨56, true, (51523/125000)⟩, ⟨39, true, (468367/1000000)⟩, ⟨35, true, (174087/250000)⟩, ⟨367, true, (362/3125)⟩, ⟨478, true, (509/4000)⟩, ⟨378, true, (38939/200000)⟩, ⟨167, true, (260781/1000000)⟩, ⟨137, true, (15087/31250)⟩, ⟨67, true, (28273/125000)⟩, ⟨37, true, (90713/200000)⟩, ⟨568, true, (34823/125000)⟩, ⟨468, true, (2653/20000)⟩, ⟨146, false, (176429/500000)⟩, ⟨56, false, (567007/1000000)⟩, ⟨27, true, (164963/500000)⟩, ⟨16, true, (101289/1000000)⟩, ⟨178, false, (32957/62500)⟩, ⟨179, true, (25723/200000)⟩, ⟨368, true, (61553/500000)⟩, ⟨345, false, (278463/1000000)⟩, ⟨135, false, (827333/1000000)⟩, ⟨134, false, (120471/200000)⟩, ⟨13, true, (30023/250000)⟩, ⟨59, true, (152423/1000000)⟩, ⟨359, false, (657029/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 36, 37, 39, 42, 43, 45, 46, 47, 48, 51, 52, 53, 56, 57, 58, 65, 66, 67, 68, 69, 70, 71, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 77, [63, 72, 12, 70, 66, 69, 43], ⟨268, true, (8293/62500)⟩⟩, ⟨.polynomial 16, [40, 13, 74, 23, 16, 12, 56], ⟨168, true, (129643/1000000)⟩⟩, ⟨.polynomial 138, [4, 44, 30, 67, 12, 29, 42], ⟨346, true, (25999/200000)⟩⟩, ⟨.polynomial 148, [20, 32, 13, 4, 66, 34, 54], ⟨347, true, (197617/1000000)⟩⟩, ⟨.polynomial 21, [30, 66, 51, 0, 29, 12, 52], ⟨47, true, (27929/125000)⟩⟩, ⟨.polynomial 22, [27, 33, 24, 13, 17, 7, 56], ⟨347, true, (51681/250000)⟩⟩, ⟨.polynomial 23, [28, 68, 67, 0, 24, 14, 54], ⟨147, true, (102863/500000)⟩⟩, ⟨.polynomial 149, [5, 15, 42, 14, 17, 67, 43], ⟨578, true, (150203/1000000)⟩⟩]
def state106 : List Endpoint := [⟨578, true, (150203/1000000)⟩, ⟨147, true, (102863/500000)⟩, ⟨347, true, (51681/250000)⟩, ⟨47, true, (27929/125000)⟩, ⟨347, true, (197617/1000000)⟩, ⟨346, true, (25999/200000)⟩, ⟨168, true, (129643/1000000)⟩, ⟨268, true, (8293/62500)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 80, [71, 39, 20, 1, 74, 15, 48], ⟨345, true, (46213/250000)⟩⟩, ⟨.polynomial 80, [72, 40, 21, 2, 75, 16, 52], ⟨178, true, (175023/500000)⟩⟩, ⟨.polynomial 82, [32, 83, 16, 52, 56, 44, 65], ⟨168, true, (4161/31250)⟩⟩, ⟨.polynomial 150, [2, 0, 28, 53, 33, 46, 56], ⟨568, true, (11339/40000)⟩⟩, ⟨.polynomial 27, [3, 53, 34, 74, 79, 71, 65], ⟨379, true, (7117/31250)⟩⟩, ⟨.polynomial 84, [76, 0, 25, 75, 79, 72, 56], ⟨789, true, (177689/1000000)⟩⟩, ⟨.polynomial 112, [27, 87, 56], ⟨38, true, (15987/50000)⟩⟩, ⟨.polynomial 31, [10, 90, 23], ⟨45, true, (85457/200000)⟩⟩]
def state107 : List Endpoint := [⟨45, true, (85457/200000)⟩, ⟨38, true, (15987/50000)⟩, ⟨789, true, (177689/1000000)⟩, ⟨379, true, (7117/31250)⟩, ⟨568, true, (11339/40000)⟩, ⟨168, true, (4161/31250)⟩, ⟨178, true, (175023/500000)⟩, ⟨345, true, (46213/250000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 122, [86, 20, 16], ⟨124, true, (479481/1000000)⟩⟩, ⟨.polynomial 151, [14, 82, 17], ⟨134, true, (43539/100000)⟩⟩, ⟨.polynomial 128, [19, 49, 25], ⟨135, true, (736227/1000000)⟩⟩, ⟨.polynomial 113, [63, 40, 68], ⟨139, false, (611003/1000000)⟩⟩, ⟨.polynomial 113, [64, 38, 69], ⟨359, false, (803/1250)⟩⟩, ⟨.polynomial 34, [22, 8, 80], ⟨359, true, (238133/500000)⟩⟩, ⟨.polynomial 35, [87, 86, 25], ⟨139, true, (17669/40000)⟩⟩, ⟨.polynomial 35, [88, 3, 87], ⟨169, false, (425003/1000000)⟩⟩]
def state108 : List Endpoint := [⟨169, false, (425003/1000000)⟩, ⟨139, true, (17669/40000)⟩, ⟨359, true, (238133/500000)⟩, ⟨359, false, (803/1250)⟩, ⟨139, false, (611003/1000000)⟩, ⟨135, true, (736227/1000000)⟩, ⟨134, true, (43539/100000)⟩, ⟨124, true, (479481/1000000)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def kept109 : List Endpoint := [⟨169, false, (425003/1000000)⟩, ⟨139, true, (17669/40000)⟩, ⟨359, true, (238133/500000)⟩, ⟨359, false, (803/1250)⟩, ⟨139, false, (611003/1000000)⟩, ⟨135, true, (736227/1000000)⟩, ⟨134, true, (43539/100000)⟩, ⟨124, true, (479481/1000000)⟩, ⟨45, true, (85457/200000)⟩, ⟨38, true, (15987/50000)⟩, ⟨789, true, (177689/1000000)⟩, ⟨379, true, (7117/31250)⟩, ⟨568, true, (11339/40000)⟩, ⟨168, true, (4161/31250)⟩, ⟨178, true, (175023/500000)⟩, ⟨345, true, (46213/250000)⟩, ⟨578, true, (150203/1000000)⟩, ⟨147, true, (102863/500000)⟩, ⟨346, true, (25999/200000)⟩, ⟨268, true, (8293/62500)⟩, ⟨357, true, (77761/500000)⟩, ⟨26, true, (150159/1000000)⟩, ⟨15, true, (125193/1000000)⟩, ⟨157, true, (97921/1000000)⟩, ⟨457, true, (110853/1000000)⟩, ⟨489, true, (106809/500000)⟩, ⟨148, true, (2757/10000)⟩, ⟨356, true, (44017/250000)⟩, ⟨358, true, (105649/500000)⟩, ⟨36, true, (51817/500000)⟩, ⟨46, true, (157049/1000000)⟩, ⟨18, true, (34631/250000)⟩, ⟨14, true, (24427/200000)⟩, ⟨136, false, (48463/250000)⟩, ⟨245, true, (409671/1000000)⟩, ⟨56, true, (51523/125000)⟩, ⟨367, true, (362/3125)⟩, ⟨167, true, (260781/1000000)⟩, ⟨137, true, (15087/31250)⟩, ⟨67, true, (28273/125000)⟩, ⟨37, true, (90713/200000)⟩, ⟨56, false, (567007/1000000)⟩, ⟨27, true, (164963/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked109 : references state108 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 47, 48, 51, 54, 55, 56, 57, 61, 62, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100] = some kept109 := by decide +kernel

def steps109 : List Step := [⟨.polynomial 36, [24, 17, 23], ⟨145, true, (829/2000)⟩⟩, ⟨.polynomial 114, [25, 56, 53], ⟨459, true, (296853/1000000)⟩⟩, ⟨.polynomial 37, [25, 55, 39], ⟨156, true, (225851/500000)⟩⟩, ⟨.polynomial 89, [26, 19, 17], ⟨158, true, (59817/100000)⟩⟩, ⟨.polynomial 90, [20, 56, 14], ⟨589, true, (105223/250000)⟩⟩, ⟨.polynomial 40, [27], ⟨13, true, (125193/1000000)⟩⟩, ⟨.polynomial 41, [5], ⟨134, false, (1171/2000)⟩⟩, ⟨.polynomial 41, [13], ⟨145, false, (56461/100000)⟩⟩]
def state109 : List Endpoint := [⟨145, false, (56461/100000)⟩, ⟨134, false, (1171/2000)⟩, ⟨13, true, (125193/1000000)⟩, ⟨589, true, (105223/250000)⟩, ⟨158, true, (59817/100000)⟩, ⟨156, true, (225851/500000)⟩, ⟨459, true, (296853/1000000)⟩, ⟨145, true, (829/2000)⟩] ++ kept109
theorem checked109 : replayWithCorners facts clauses kept109 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 42, [23], ⟨135, false, (203787/250000)⟩⟩, ⟨.polynomial 42, [14], ⟨345, false, (263773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 72, 40, 31, 19, 73, 69], ⟨368, true, (3089/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [61, 71, 77, 53, 19, 45], ⟨457, true, (112807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 31, 76, 33, 44, 19, 38], ⟨146, true, (43987/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 40, 48, 42, 78, 14, 67], ⟨169, true, (8031/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [62, 34, 80, 54, 36, 19], ⟨157, true, (10033/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 35, 81, 55, 80, 16, 69], ⟨179, true, (130001/1000000)⟩⟩]
def state110 : List Endpoint := [⟨179, true, (130001/1000000)⟩, ⟨157, true, (10033/100000)⟩, ⟨169, true, (8031/31250)⟩, ⟨146, true, (43987/200000)⟩, ⟨457, true, (112807/1000000)⟩, ⟨368, true, (3089/25000)⟩, ⟨345, false, (263773/1000000)⟩, ⟨135, false, (203787/250000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [57, 69, 55, 82, 10, 7, 49], ⟨137, false, (55901/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [64, 29, 36, 78, 84, 39, 48], ⟨16, true, (51583/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [9, 3, 56, 38, 9], ⟨157, false, (88421/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [22, 71, 30, 39, 13, 41, 84], ⟨17, true, (109073/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [3, 57, 56, 78, 13, 37], ⟨146, false, (166269/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [4, 58, 57, 79, 12, 2], ⟨156, false, (540039/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [26, 8, 79, 80, 27, 24], ⟨356, true, (23069/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [27, 9, 80, 81, 38, 22, 21], ⟨456, true, (236853/1000000)⟩⟩]
def state111 : List Endpoint := [⟨456, true, (236853/1000000)⟩, ⟨356, true, (23069/125000)⟩, ⟨156, false, (540039/1000000)⟩, ⟨146, false, (166269/500000)⟩, ⟨17, true, (109073/1000000)⟩, ⟨157, false, (88421/500000)⟩, ⟨16, true, (51583/500000)⟩, ⟨137, false, (55901/100000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def kept112 : List Endpoint := [⟨456, true, (236853/1000000)⟩, ⟨356, true, (23069/125000)⟩, ⟨156, false, (540039/1000000)⟩, ⟨146, false, (166269/500000)⟩, ⟨17, true, (109073/1000000)⟩, ⟨16, true, (51583/500000)⟩, ⟨179, true, (130001/1000000)⟩, ⟨157, true, (10033/100000)⟩, ⟨169, true, (8031/31250)⟩, ⟨146, true, (43987/200000)⟩, ⟨457, true, (112807/1000000)⟩, ⟨368, true, (3089/25000)⟩, ⟨345, false, (263773/1000000)⟩, ⟨135, false, (203787/250000)⟩, ⟨145, false, (56461/100000)⟩, ⟨134, false, (1171/2000)⟩, ⟨13, true, (125193/1000000)⟩, ⟨589, true, (105223/250000)⟩, ⟨158, true, (59817/100000)⟩, ⟨156, true, (225851/500000)⟩, ⟨145, true, (829/2000)⟩, ⟨169, false, (425003/1000000)⟩, ⟨139, true, (17669/40000)⟩, ⟨359, false, (803/1250)⟩, ⟨139, false, (611003/1000000)⟩, ⟨135, true, (736227/1000000)⟩, ⟨134, true, (43539/100000)⟩, ⟨789, true, (177689/1000000)⟩, ⟨168, true, (4161/31250)⟩, ⟨345, true, (46213/250000)⟩, ⟨147, true, (102863/500000)⟩, ⟨346, true, (25999/200000)⟩, ⟨15, true, (125193/1000000)⟩, ⟨489, true, (106809/500000)⟩, ⟨148, true, (2757/10000)⟩, ⟨358, true, (105649/500000)⟩, ⟨159, false, (249/1000)⟩, ⟨589, false, (44601930313/63001000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked112 : references state111 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 34, 37, 39, 41, 42, 46, 49, 50, 52, 67, 68, 69, 70, 72, 76, 77, 78, 79, 80, 81, 82, 83, 88, 89, 90] = some kept112 := by decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [24, 8, 46, 47, 48, 34, 33], ⟨468, true, (139167/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [25, 9, 47, 48, 36, 19, 18], ⟨568, true, (60417/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [41, 43, 46, 12, 28, 27, 24], ⟨137, true, (98999/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [42, 44, 47, 13, 12, 22, 11], ⟨167, true, (54679/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [6, 0, 46, 11, 29, 5], ⟨357, true, (10067/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,9, false⟩, [7, 1, 47, 12, 28, 27, 51], ⟨379, false, (319079/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [8, 2, 48, 13, 26, 6], ⟨457, true, (14423/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 3, 49, 14, 52, 41, 6], ⟨478, true, (133039/1000000)⟩⟩]
def state112 : List Endpoint := [⟨478, true, (133039/1000000)⟩, ⟨457, true, (14423/125000)⟩, ⟨379, false, (319079/1000000)⟩, ⟨357, true, (10067/62500)⟩, ⟨167, true, (54679/200000)⟩, ⟨137, true, (98999/200000)⟩, ⟨568, true, (60417/200000)⟩, ⟨468, true, (139167/1000000)⟩] ++ kept112
theorem checked112 : replayWithCorners facts clauses kept112 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [10, 4, 50, 15, 26, 6], ⟨578, true, (39783/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,8, true⟩, [11, 5, 51, 16, 47, 37], ⟨178, false, (514119/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,9, false⟩, [12, 6, 52, 17, 46, 31], ⟨179, false, (32839/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 38, 52, 2, 12, 22, 57], ⟨367, true, (119993/1000000)⟩⟩, ⟨.polynomial 143, [52, 63, 7], ⟨37, false, (622423/1000000)⟩⟩, ⟨.polynomial 152, [44, 60, 22], ⟨134, true, (44293/100000)⟩⟩, ⟨.polynomial 153, [27, 15, 61], ⟨156, false, (134399/250000)⟩⟩, ⟨.polynomial 125, [10, 12, 22], ⟨135, true, (756397/1000000)⟩⟩]
def state113 : List Endpoint := [⟨135, true, (756397/1000000)⟩, ⟨156, false, (134399/250000)⟩, ⟨134, true, (44293/100000)⟩, ⟨37, false, (622423/1000000)⟩, ⟨367, true, (119993/1000000)⟩, ⟨179, false, (32839/125000)⟩, ⟨178, false, (514119/1000000)⟩, ⟨578, true, (39783/250000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.polynomial 125, [29, 11, 23], ⟨137, false, (276873/500000)⟩⟩, ⟨.polynomial 129, [0, 64, 5], ⟨167, false, (340753/1000000)⟩⟩, ⟨.polynomial 56, [65, 29, 46], ⟨138, true, (21857/62500)⟩⟩, ⟨.polynomial 98, [12, 49, 26], ⟨145, true, (1317/3125)⟩⟩, ⟨.polynomial 58, [27, 62, 16], ⟨156, true, (18669/40000)⟩⟩, ⟨.polynomial 62, [50, 2, 69, 5, 36], ⟨358, true, (115277/500000)⟩⟩, ⟨.polynomial 154, [6, 10, 17, 69, 5], ⟨356, true, (190957/1000000)⟩⟩, ⟨.polynomial 155, [18, 4, 1, 20, 36], ⟨378, true, (41821/200000)⟩⟩]
def state114 : List Endpoint := [⟨378, true, (41821/200000)⟩, ⟨356, true, (190957/1000000)⟩, ⟨358, true, (115277/500000)⟩, ⟨156, true, (18669/40000)⟩, ⟨145, true, (1317/3125)⟩, ⟨138, true, (21857/62500)⟩, ⟨167, false, (340753/1000000)⟩, ⟨137, false, (276873/500000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def kept115 : List Endpoint := [⟨378, true, (41821/200000)⟩, ⟨356, true, (190957/1000000)⟩, ⟨358, true, (115277/500000)⟩, ⟨156, true, (18669/40000)⟩, ⟨145, true, (1317/3125)⟩, ⟨138, true, (21857/62500)⟩, ⟨167, false, (340753/1000000)⟩, ⟨135, true, (756397/1000000)⟩, ⟨156, false, (134399/250000)⟩, ⟨134, true, (44293/100000)⟩, ⟨37, false, (622423/1000000)⟩, ⟨367, true, (119993/1000000)⟩, ⟨179, false, (32839/125000)⟩, ⟨178, false, (514119/1000000)⟩, ⟨478, true, (133039/1000000)⟩, ⟨379, false, (319079/1000000)⟩, ⟨357, true, (10067/62500)⟩, ⟨167, true, (54679/200000)⟩, ⟨137, true, (98999/200000)⟩, ⟨146, false, (166269/500000)⟩, ⟨17, true, (109073/1000000)⟩, ⟨16, true, (51583/500000)⟩, ⟨179, true, (130001/1000000)⟩, ⟨345, false, (263773/1000000)⟩, ⟨135, false, (203787/250000)⟩, ⟨145, false, (56461/100000)⟩, ⟨13, true, (125193/1000000)⟩, ⟨139, false, (611003/1000000)⟩, ⟨168, true, (4161/31250)⟩, ⟨147, true, (102863/500000)⟩, ⟨15, true, (125193/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked115 : references state114 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 27, 28, 29, 30, 36, 37, 38, 40, 48, 52, 54, 56, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept115 := by decide +kernel

def steps115 : List Step := [⟨.polynomial 3, [9, 37, 40, 4, 23], ⟨148, true, (76189/250000)⟩⟩, ⟨.polynomial 130, [31, 17, 44, 8, 33], ⟨157, true, (103263/1000000)⟩⟩, ⟨.polynomial 67, [9, 39, 4, 6, 33], ⟨345, true, (7983/40000)⟩⟩, ⟨.polynomial 67, [10, 40, 5, 7, 26], ⟨158, true, (158763/250000)⟩⟩, ⟨.polynomial 156, [11, 38, 5, 2, 12], ⟨357, true, (16753/100000)⟩⟩, ⟨.polynomial 9, [31, 40, 47, 12, 32], ⟨15, true, (26837/200000)⟩⟩, ⟨.polynomial 157, [0, 34, 27, 2, 14], ⟨18, true, (155103/1000000)⟩⟩, ⟨.polynomial 158, [14, 6, 12, 11, 38], ⟨134, true, (450239/1000000)⟩⟩]
def state115 : List Endpoint := [⟨134, true, (450239/1000000)⟩, ⟨18, true, (155103/1000000)⟩, ⟨15, true, (26837/200000)⟩, ⟨357, true, (16753/100000)⟩, ⟨158, true, (158763/250000)⟩, ⟨345, true, (7983/40000)⟩, ⟨157, true, (103263/1000000)⟩, ⟨148, true, (76189/250000)⟩] ++ kept115
theorem checked115 : replayWithCorners facts clauses kept115 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 159, [51, 26, 28, 3, 18], ⟨157, true, (51659/500000)⟩⟩, ⟨.polynomial 160, [27, 23, 9, 38, 22], ⟨347, true, (52941/250000)⟩⟩, ⟨.polynomial 146, [0, 32, 28, 46, 25], ⟨147, true, (230551/1000000)⟩⟩, ⟨.polynomial 132, [29, 45, 22, 2, 17], ⟨357, true, (85739/500000)⟩⟩, ⟨.polynomial 16, [33, 14, 53, 19, 5, 13, 44], ⟨168, true, (28237/200000)⟩⟩, ⟨.polynomial 161, [10, 0, 50, 52, 53, 16, 32], ⟨358, true, (241269/1000000)⟩⟩, ⟨.polynomial 80, [51, 32, 0, 3, 54, 5, 27], ⟨345, true, (27053/125000)⟩⟩, ⟨.polynomial 27, [0, 37, 22, 51, 7, 48, 40], ⟨379, true, (248583/1000000)⟩⟩]
def state116 : List Endpoint := [⟨379, true, (248583/1000000)⟩, ⟨345, true, (27053/125000)⟩, ⟨358, true, (241269/1000000)⟩, ⟨168, true, (28237/200000)⟩, ⟨357, true, (85739/500000)⟩, ⟨147, true, (230551/1000000)⟩, ⟨347, true, (52941/250000)⟩, ⟨157, true, (51659/500000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨379, true, (248583/1000000)⟩, ⟨345, true, (27053/125000)⟩, ⟨358, true, (241269/1000000)⟩, ⟨357, true, (85739/500000)⟩, ⟨157, true, (51659/500000)⟩, ⟨356, true, (190957/1000000)⟩, ⟨138, true, (21857/62500)⟩, ⟨135, true, (756397/1000000)⟩, ⟨179, false, (32839/125000)⟩, ⟨167, true, (54679/200000)⟩, ⟨179, true, (130001/1000000)⟩, ⟨345, false, (263773/1000000)⟩, ⟨135, false, (203787/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 4, 7, 17, 21, 23, 28, 33, 38, 39, 40, 47, 49, 50, 52, 53, 54, 55, 56] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.polynomial 84, [17, 0, 2, 16, 20, 14, 11], ⟨789, true, (205499/1000000)⟩⟩, ⟨.polynomial 162, [8, 0, 7, 15, 3, 11, 14], ⟨379, true, (4083/15625)⟩⟩, ⟨.polynomial 128, [14, 5, 6], ⟨137, false, (8443/15625)⟩⟩, ⟨.polynomial 34, [6, 1, 17], ⟨359, true, (52579/100000)⟩⟩, ⟨.polynomial 163, [1, 2, 12], ⟨139, false, (67719/125000)⟩⟩, ⟨.polynomial 37, [9, 20, 14], ⟨156, true, (469713/1000000)⟩⟩, ⟨.polynomial 42, [7], ⟨135, false, (97947/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,9, true⟩, [0, 1, 26, 12, 3, 2], ⟨369, false, (90297/1000000)⟩⟩]
def state117 : List Endpoint := [⟨369, false, (90297/1000000)⟩, ⟨135, false, (97947/125000)⟩, ⟨156, true, (469713/1000000)⟩, ⟨139, false, (67719/125000)⟩, ⟨359, true, (52579/100000)⟩, ⟨137, false, (8443/15625)⟩, ⟨379, true, (4083/15625)⟩, ⟨789, true, (205499/1000000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmppmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hkept109 := retain_endpoints hstate108 retainChecked109
  have hstate109 := replayWithCorners_sound hs hx hr hkept109 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hkept112 := retain_endpoints hstate111 retainChecked112
  have hstate112 := replayWithCorners_sound hs hx hr hkept112 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hkept115 := retain_endpoints hstate114 retainChecked115
  have hstate115 := replayWithCorners_sound hs hx hr hkept115 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  exact false_of_endpoints (index := areaIndex (3,6,9))
    (l := 26) (u := 0) (low := (93/1000)) (high := (90297/1000000))
    hstate117 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmppmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmp
