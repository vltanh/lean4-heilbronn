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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false] ++ base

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (30440177531/55000000000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (13892417/25100000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (30440177531/55000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((30440177531/55000000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,6,7⟩
def clause : Clause := [[(-1,[249, 679]), (-1,[269, 479]), (1,[279, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have h := p.upper_area.2
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 62, 52], ⟨469, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [87, 77, 84, 81, 22], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [87, 57, 85, 61, 14], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [65, 59, 62, 61, 16], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [84, 53, 82, 55, 23], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 5, [53, 45, 52, 51, 9], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [66, 41, 65, 42, 19], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 7, [57, 43, 56, 45, 15], ⟨148, true, (118193/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (118193/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨469, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 65, 82, 75, 29], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [92, 42, 78, 72, 19], ⟨14, true, (1847/15625)⟩⟩, ⟨.polynomial 10, [8, 38, 79, 58, 14], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 11, [89, 47, 84, 60, 17], ⟨48, true, (93763/1000000)⟩⟩, ⟨.polynomial 12, [9, 45, 81, 71, 27], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 13, [72, 36, 9, 43, 12], ⟨279, true, (22227/200000)⟩⟩, ⟨.polynomial 14, [78, 82, 72, 2, 76, 87, 34], ⟨456, true, (105309/1000000)⟩⟩, ⟨.polynomial 15, [47, 12, 83, 74, 3, 11, 24], ⟨46, true, (98619/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (98619/1000000)⟩, ⟨456, true, (105309/1000000)⟩, ⟨279, true, (22227/200000)⟩, ⟨129, true, (55607/500000)⟩, ⟨48, true, (93763/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (1847/15625)⟩, ⟨357, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [6, 7, 50, 96, 87, 67, 23], ⟨47, true, (104427/1000000)⟩⟩, ⟨.polynomial 17, [89, 12, 85, 65, 87, 11, 35], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 18, [102, 52, 75, 8, 92, 81, 20], ⟨27, true, (66377/500000)⟩⟩, ⟨.polynomial 19, [67, 50, 63, 56, 14, 53, 19], ⟨347, true, (1511/12500)⟩⟩, ⟨.polynomial 20, [14, 89, 95, 63, 99, 48, 38], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 21, [72, 89, 98, 62, 101, 53, 40], ⟨568, true, (24299/200000)⟩⟩, ⟨.polynomial 22, [3, 96, 79], ⟨25, true, (159377/500000)⟩⟩, ⟨.polynomial 23, [6, 97, 60], ⟨45, true, (290427/1000000)⟩⟩]
def state2 : List Endpoint := [⟨45, true, (290427/1000000)⟩, ⟨25, true, (159377/500000)⟩, ⟨568, true, (24299/200000)⟩, ⟨169, true, (7037/62500)⟩, ⟨347, true, (1511/12500)⟩, ⟨27, true, (66377/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨47, true, (104427/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 82, 18], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 25, [87, 83, 10], ⟨245, true, (291309/1000000)⟩⟩, ⟨.polynomial 26, [84, 79, 4], ⟨258, true, (61499/200000)⟩⟩, ⟨.polynomial 27, [84, 13, 52], ⟨259, true, (59427/200000)⟩⟩, ⟨.polynomial 28, [8, 67, 58], ⟨349, true, (959/3125)⟩⟩, ⟨.polynomial 29, [20, 68, 54], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 30, [76, 70, 9], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 31, [1, 34], ⟨589, true, (51617/500000)⟩⟩]
def state3 : List Endpoint := [⟨589, true, (51617/500000)⟩, ⟨139, true, (9331/31250)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (959/3125)⟩, ⟨259, true, (59427/200000)⟩, ⟨258, true, (61499/200000)⟩, ⟨245, true, (291309/1000000)⟩, ⟨235, true, (317143/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨589, true, (51617/500000)⟩, ⟨139, true, (9331/31250)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (959/3125)⟩, ⟨259, true, (59427/200000)⟩, ⟨258, true, (61499/200000)⟩, ⟨245, true, (291309/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (290427/1000000)⟩, ⟨25, true, (159377/500000)⟩, ⟨27, true, (66377/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨47, true, (104427/1000000)⟩, ⟨46, true, (98619/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨48, true, (93763/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (1847/15625)⟩, ⟨148, true, (118193/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 28, 32, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 74, 77, 78, 80, 81, 82, 83, 85, 86, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 103, 106, 107, 110, 111, 112, 113, 114, 115, 118] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [54], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 33, [61], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [42, 73, 15, 86, 41, 37], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [43, 74, 16, 87, 83, 76, 64], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [43, 70, 82, 14, 86, 11], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [44, 71, 83, 15, 20, 74, 57], ⟨478, true, (46551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [44, 70, 81, 90, 14, 12, 58], ⟨456, true, (156941/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 71, 82, 91, 19, 77, 1], ⟨467, true, (15621/125000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (15621/125000)⟩, ⟨456, true, (156941/1000000)⟩, ⟨478, true, (46551/500000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 28, 87, 89, 84, 9, 54], ⟨169, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 5, 84, 90, 86, 67, 51], ⟨167, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [45, 63, 88, 22, 86, 59, 56], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 5,8, true⟩, [45, 67, 33, 85, 16, 32, 11], ⟨568, true, (5241/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [45, 5, 79, 83, 97, 29, 28], ⟨16, true, (98397/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [46, 6, 80, 84, 81, 17], ⟨269, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [47, 7, 81, 85, 45, 65], ⟨469, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 62, 73, 10, 101, 24, 100], ⟨27, true, (8243/50000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (8243/50000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (133587/1000000)⟩, ⟨16, true, (98397/1000000)⟩, ⟨568, true, (5241/40000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨169, true, (79221/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [43, 27, 12, 75, 102, 101, 99], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [43, 8, 73, 76, 79, 20], ⟨346, true, (49283/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [44, 9, 74, 77, 78, 20], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 10, 75, 78, 80, 37, 38], ⟨468, true, (98157/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [46, 11, 76, 79, 48, 66], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 68, 71, 74, 34, 100, 8], ⟨67, true, (127613/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [46, 11, 70, 72, 21, 48], ⟨137, false, (74937/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 64, 71, 15, 40, 10, 99], ⟨17, true, (48767/500000)⟩⟩]
def state6 : List Endpoint := [⟨17, true, (48767/500000)⟩, ⟨137, false, (74937/125000)⟩, ⟨67, true, (127613/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨468, true, (98157/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨346, true, (49283/500000)⟩, ⟨26, true, (118069/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨17, true, (48767/500000)⟩, ⟨137, false, (74937/125000)⟩, ⟨67, true, (127613/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨468, true, (98157/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨346, true, (49283/500000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (8243/50000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (133587/1000000)⟩, ⟨568, true, (5241/40000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (15621/125000)⟩, ⟨456, true, (156941/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨45, true, (290427/1000000)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (98619/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 32, 35, 37, 38, 40, 47, 49, 50, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 105, 106, 109, 110] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,9, true⟩, [9, 41, 47, 15, 65, 10], ⟨279, true, (122617/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [4, 14, 45, 47, 61, 60, 7], ⟨347, true, (75867/500000)⟩⟩, ⟨.polynomial 34, [77, 37], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 35, [78, 39], ⟨58, true, (24029/62500)⟩⟩, ⟨.polynomial 36, [11, 28, 71], ⟨24, true, (38711/125000)⟩⟩, ⟨.polynomial 37, [13, 78, 68], ⟨25, true, (17543/50000)⟩⟩, ⟨.polynomial 38, [80, 77, 24], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 39, [80, 9, 51], ⟨56, true, (313613/1000000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (313613/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (17543/50000)⟩, ⟨24, true, (38711/125000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (75867/500000)⟩, ⟨279, true, (122617/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [78, 72, 13], ⟨235, true, (80571/250000)⟩⟩, ⟨.polynomial 41, [79, 19, 63], ⟨239, true, (319587/1000000)⟩⟩, ⟨.polynomial 42, [77, 74, 26], ⟨245, true, (342941/1000000)⟩⟩, ⟨.polynomial 43, [78, 73, 26], ⟨247, true, (38871/125000)⟩⟩, ⟨.polynomial 44, [76, 73, 23], ⟨258, true, (12681/40000)⟩⟩, ⟨.polynomial 45, [76, 12, 55], ⟨259, true, (308617/1000000)⟩⟩, ⟨.polynomial 46, [12, 67, 61], ⟨349, true, (168867/500000)⟩⟩, ⟨.polynomial 47, [32, 68, 57], ⟨359, true, (80571/250000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (80571/250000)⟩, ⟨349, true, (168867/500000)⟩, ⟨259, true, (308617/1000000)⟩, ⟨258, true, (12681/40000)⟩, ⟨247, true, (38871/125000)⟩, ⟨245, true, (342941/1000000)⟩, ⟨239, true, (319587/1000000)⟩, ⟨235, true, (80571/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [72, 71, 29], ⟨137, true, (309053/1000000)⟩⟩, ⟨.polynomial 49, [73, 35, 40], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 50, [74, 72, 32], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 51, [67, 66, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 1, [97, 46, 96, 95, 59], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [16, 46, 97, 86, 54], ⟨29, true, (112931/1000000)⟩⟩, ⟨.polynomial 52, [91, 87, 12, 88, 53], ⟨234, true, (53773/500000)⟩⟩, ⟨.polynomial 3, [90, 9, 88, 87, 57], ⟨269, true, (27027/200000)⟩⟩]
def state9 : List Endpoint := [⟨269, true, (27027/200000)⟩, ⟨234, true, (53773/500000)⟩, ⟨29, true, (112931/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨137, true, (309053/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [84, 6, 82, 81, 45], ⟨358, true, (71407/500000)⟩⟩, ⟨.polynomial 5, [82, 79, 9, 81, 54], ⟨356, true, (136977/1000000)⟩⟩, ⟨.polynomial 54, [23, 76, 48, 84, 46], ⟨48, true, (186413/1000000)⟩⟩, ⟨.polynomial 55, [4, 77, 16, 85, 47], ⟨248, true, (8557/62500)⟩⟩, ⟨.polynomial 7, [87, 78, 86, 80, 48], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 56, [87, 78, 14, 79, 49], ⟨489, true, (130909/1000000)⟩⟩, ⟨.polynomial 8, [105, 93, 103, 21, 69], ⟨357, true, (136977/1000000)⟩⟩, ⟨.polynomial 57, [104, 18, 27, 94, 70], ⟨578, true, (23637/250000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (23637/250000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (130909/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (8557/62500)⟩, ⟨48, true, (186413/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (71407/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [107, 77, 58, 16, 62], ⟨59, true, (113287/1000000)⟩⟩, ⟨.polynomial 59, [90, 83, 8, 85, 60], ⟨345, true, (124369/1000000)⟩⟩, ⟨.polynomial 60, [9, 83, 18, 84, 54], ⟨589, true, (141353/1000000)⟩⟩, ⟨.polynomial 9, [111, 15, 107, 103, 67], ⟨14, true, (122421/1000000)⟩⟩, ⟨.polynomial 10, [15, 81, 108, 93, 65], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 13, [102, 78, 13, 84, 46], ⟨279, true, (122847/1000000)⟩⟩, ⟨.polynomial 61, [30, 10, 109, 27, 34, 105, 78], ⟨568, true, (160269/1000000)⟩⟩, ⟨.polynomial 62, [89, 109, 14, 106, 97, 103, 59], ⟨268, true, (99933/1000000)⟩⟩]
def state11 : List Endpoint := [⟨268, true, (99933/1000000)⟩, ⟨568, true, (160269/1000000)⟩, ⟨279, true, (122847/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (122421/1000000)⟩, ⟨589, true, (141353/1000000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨59, true, (113287/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨268, true, (99933/1000000)⟩, ⟨568, true, (160269/1000000)⟩, ⟨279, true, (122847/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (122421/1000000)⟩, ⟨589, true, (141353/1000000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨59, true, (113287/1000000)⟩, ⟨578, true, (23637/250000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (130909/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (8557/62500)⟩, ⟨48, true, (186413/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (71407/500000)⟩, ⟨269, true, (27027/200000)⟩, ⟨29, true, (112931/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨137, true, (309053/1000000)⟩, ⟨247, true, (38871/125000)⟩, ⟨245, true, (342941/1000000)⟩, ⟨56, true, (313613/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (17543/50000)⟩, ⟨58, true, (24029/62500)⟩, ⟨17, true, (48767/500000)⟩, ⟨137, false, (74937/125000)⟩, ⟨468, true, (98157/1000000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (8243/50000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 28, 29, 32, 33, 34, 36, 40, 41, 44, 47, 48, 49, 58, 59, 60, 61, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 15, [30, 17, 78, 73, 13, 16, 42], ⟨46, true, (7189/62500)⟩⟩, ⟨.polynomial 16, [5, 10, 59, 83, 29, 7, 42], ⟨47, true, (106607/1000000)⟩⟩, ⟨.polynomial 63, [26, 22, 55, 20, 9, 68, 43], ⟨69, true, (2651/15625)⟩⟩, ⟨.polynomial 64, [15, 67, 13, 80, 76, 37, 45], ⟨346, true, (60951/500000)⟩⟩, ⟨.polynomial 65, [64, 25, 19, 62, 72, 60, 40], ⟨178, true, (41399/250000)⟩⟩, ⟨.polynomial 66, [72, 83, 8, 39, 23, 6, 52], ⟨168, true, (2699/25000)⟩⟩, ⟨.polynomial 67, [37, 5, 80], ⟨24, true, (326093/1000000)⟩⟩, ⟨.polynomial 23, [5, 87, 68], ⟨45, true, (292607/1000000)⟩⟩]
def state12 : List Endpoint := [⟨45, true, (292607/1000000)⟩, ⟨24, true, (326093/1000000)⟩, ⟨168, true, (2699/25000)⟩, ⟨178, true, (41399/250000)⟩, ⟨346, true, (60951/500000)⟩, ⟨69, true, (2651/15625)⟩, ⟨47, true, (106607/1000000)⟩, ⟨46, true, (7189/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [85, 80, 22], ⟨235, true, (322977/1000000)⟩⟩, ⟨.polynomial 26, [81, 9, 10], ⟨258, true, (176601/500000)⟩⟩, ⟨.polynomial 27, [81, 12, 62], ⟨259, true, (308847/1000000)⟩⟩, ⟨.polynomial 29, [20, 74, 63], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 68, [68, 20, 7], ⟨158, true, (44143/125000)⟩⟩, ⟨.polynomial 69, [66, 48], ⟨59, true, (116181/1000000)⟩⟩, ⟨.polynomial 33, [20], ⟨135, false, (875631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 89, 14, 46, 40, 91, 83], ⟨368, true, (15181/125000)⟩⟩]
def state13 : List Endpoint := [⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨158, true, (44143/125000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨259, true, (308847/1000000)⟩, ⟨258, true, (176601/500000)⟩, ⟨235, true, (322977/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 87, 96, 48, 98, 7], ⟨357, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [66, 88, 97, 49, 30, 29, 77], ⟨478, true, (111509/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [67, 89, 98, 50, 45, 8], ⟨578, true, (3107/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 19, 97, 50, 11, 42, 79], ⟨456, true, (4201/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 20, 98, 51, 24, 95, 31], ⟨146, true, (189957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 21, 99, 52, 19, 43, 3], ⟨467, true, (17579/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 36, 46, 103, 101, 42, 77], ⟨169, true, (91483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 7, 101, 104, 51, 44, 18], ⟨167, true, (142707/1000000)⟩⟩]
def state14 : List Endpoint := [⟨167, true, (142707/1000000)⟩, ⟨169, true, (91483/500000)⟩, ⟨467, true, (17579/125000)⟩, ⟨146, true, (189957/1000000)⟩, ⟨456, true, (4201/25000)⟩, ⟨578, true, (3107/31250)⟩, ⟨478, true, (111509/1000000)⟩, ⟨357, true, (13707/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 85, 104, 22, 103, 43, 79], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 5, 97, 99, 108, 29, 28], ⟨16, true, (99001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 6, 98, 100, 99, 15], ⟨269, true, (67583/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [64, 6, 93, 23, 111, 20, 110], ⟨26, true, (61533/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 84, 49, 11, 112, 54, 111], ⟨27, true, (184011/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [14, 85, 50, 12, 97, 89, 40], ⟨478, true, (111907/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [59, 6, 95, 96, 98, 41, 0], ⟨468, true, (11467/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 8, 95, 97, 98, 19], ⟨356, true, (13707/100000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (13707/100000)⟩, ⟨468, true, (11467/100000)⟩, ⟨478, true, (111907/1000000)⟩, ⟨27, true, (184011/1000000)⟩, ⟨26, true, (61533/500000)⟩, ⟨269, true, (67583/500000)⟩, ⟨16, true, (99001/1000000)⟩, ⟨179, true, (15181/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨356, true, (13707/100000)⟩, ⟨468, true, (11467/100000)⟩, ⟨27, true, (184011/1000000)⟩, ⟨26, true, (61533/500000)⟩, ⟨269, true, (67583/500000)⟩, ⟨16, true, (99001/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (142707/1000000)⟩, ⟨169, true, (91483/500000)⟩, ⟨467, true, (17579/125000)⟩, ⟨456, true, (4201/25000)⟩, ⟨578, true, (3107/31250)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨158, true, (44143/125000)⟩, ⟨168, true, (2699/25000)⟩, ⟨178, true, (41399/250000)⟩, ⟨346, true, (60951/500000)⟩, ⟨69, true, (2651/15625)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (122421/1000000)⟩, ⟨589, true, (141353/1000000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (8557/62500)⟩, ⟨358, true, (71407/500000)⟩, ⟨56, true, (313613/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 26, 27, 28, 29, 35, 36, 37, 38, 43, 44, 47, 56, 59, 65, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [35, 8, 57, 59, 14, 48], ⟨156, false, (627057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [36, 9, 58, 60, 28, 17, 24], ⟨568, true, (85143/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [32, 46, 52, 11, 24, 7, 74], ⟨17, true, (12281/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 10, 50, 52, 27, 65, 22], ⟨347, true, (16733/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 11, 51, 53, 57, 29, 5], ⟨478, true, (114127/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 23, 16, 54, 33, 10, 76], ⟨67, true, (34309/250000)⟩⟩, ⟨.polynomial 37, [8, 79, 70], ⟨25, true, (370011/1000000)⟩⟩, ⟨.polynomial 70, [81, 1, 65], ⟨37, true, (80809/250000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (80809/250000)⟩, ⟨25, true, (370011/1000000)⟩, ⟨67, true, (34309/250000)⟩, ⟨478, true, (114127/1000000)⟩, ⟨347, true, (16733/100000)⟩, ⟨17, true, (12281/125000)⟩, ⟨568, true, (85143/500000)⟩, ⟨156, false, (627057/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [82, 79, 21], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 39, [82, 3, 56], ⟨56, true, (80809/250000)⟩⟩, ⟨.polynomial 40, [80, 75, 10], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 41, [81, 15, 68], ⟨239, true, (160583/500000)⟩⟩, ⟨.polynomial 42, [79, 77, 22], ⟨245, true, (8851/25000)⟩⟩, ⟨.polynomial 43, [80, 76, 22], ⟨247, true, (40829/125000)⟩⟩, ⟨.polynomial 46, [10, 70, 64], ⟨349, true, (35333/100000)⟩⟩, ⟨.polynomial 47, [27, 71, 60], ⟨359, true, (32307/100000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (32307/100000)⟩, ⟨349, true, (35333/100000)⟩, ⟨247, true, (40829/125000)⟩, ⟨245, true, (8851/25000)⟩, ⟨239, true, (160583/500000)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (80809/250000)⟩, ⟨38, true, (38431/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [75, 74, 23], ⟨137, true, (328707/1000000)⟩⟩, ⟨.polynomial 49, [76, 30, 34], ⟨138, true, (40301/125000)⟩⟩, ⟨.polynomial 50, [77, 75, 26], ⟨139, true, (184483/500000)⟩⟩, ⟨.polynomial 51, [70, 69, 25], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 71, [69, 67, 27], ⟨156, true, (328707/1000000)⟩⟩, ⟨.polynomial 1, [98, 42, 97, 96, 63], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 52, [91, 88, 10, 48, 58], ⟨234, true, (30951/250000)⟩⟩, ⟨.polynomial 53, [47, 5, 84, 83, 55], ⟨358, true, (145131/1000000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (145131/1000000)⟩, ⟨234, true, (30951/250000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨156, true, (328707/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (184483/500000)⟩, ⟨138, true, (40301/125000)⟩, ⟨137, true, (328707/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 5, [84, 81, 8, 83, 59], ⟨356, true, (137083/1000000)⟩⟩, ⟨.polynomial 55, [2, 78, 12, 86, 56], ⟨248, true, (145227/1000000)⟩⟩, ⟨.polynomial 56, [87, 78, 11, 79, 57], ⟨489, true, (135649/1000000)⟩⟩, ⟨.polynomial 8, [102, 91, 100, 16, 69], ⟨357, true, (137083/1000000)⟩⟩, ⟨.polynomial 59, [88, 81, 4, 83, 61], ⟨345, true, (125139/1000000)⟩⟩, ⟨.polynomial 9, [105, 9, 101, 97, 66], ⟨14, true, (122989/1000000)⟩⟩, ⟨.polynomial 10, [8, 78, 102, 90, 65], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 72, [5, 51, 4, 34, 97, 102, 67], ⟨46, true, (60397/500000)⟩⟩]
def state19 : List Endpoint := [⟨46, true, (60397/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (122989/1000000)⟩, ⟨345, true, (125139/1000000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (135649/1000000)⟩, ⟨248, true, (145227/1000000)⟩, ⟨356, true, (137083/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [85, 102, 8, 99, 93, 97, 63], ⟨268, true, (100637/1000000)⟩⟩, ⟨.polynomial 16, [3, 5, 84, 108, 30, 4, 47], ⟨47, true, (26751/250000)⟩⟩, ⟨.polynomial 63, [24, 15, 80, 12, 49, 93, 48], ⟨69, true, (45747/250000)⟩⟩, ⟨.polynomial 64, [9, 92, 8, 105, 101, 48, 71], ⟨346, true, (125963/1000000)⟩⟩, ⟨.polynomial 65, [89, 19, 12, 87, 97, 85, 67], ⟨178, true, (86137/500000)⟩⟩, ⟨.polynomial 66, [97, 108, 6, 50, 15, 35, 77], ⟨168, true, (109619/1000000)⟩⟩, ⟨.polynomial 73, [9, 0, 93, 51, 98, 39, 70], ⟨568, true, (176397/1000000)⟩⟩, ⟨.polynomial 67, [42, 7, 106], ⟨24, true, (16843/50000)⟩⟩]
def state20 : List Endpoint := [⟨24, true, (16843/50000)⟩, ⟨568, true, (176397/1000000)⟩, ⟨168, true, (109619/1000000)⟩, ⟨178, true, (86137/500000)⟩, ⟨346, true, (125963/1000000)⟩, ⟨69, true, (45747/250000)⟩, ⟨47, true, (26751/250000)⟩, ⟨268, true, (100637/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨24, true, (16843/50000)⟩, ⟨568, true, (176397/1000000)⟩, ⟨168, true, (109619/1000000)⟩, ⟨178, true, (86137/500000)⟩, ⟨346, true, (125963/1000000)⟩, ⟨69, true, (45747/250000)⟩, ⟨47, true, (26751/250000)⟩, ⟨268, true, (100637/1000000)⟩, ⟨46, true, (60397/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (122989/1000000)⟩, ⟨345, true, (125139/1000000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (135649/1000000)⟩, ⟨248, true, (145227/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨156, true, (328707/1000000)⟩, ⟨139, true, (184483/500000)⟩, ⟨137, true, (328707/1000000)⟩, ⟨247, true, (40829/125000)⟩, ⟨245, true, (8851/25000)⟩, ⟨239, true, (160583/500000)⟩, ⟨56, true, (80809/250000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (80809/250000)⟩, ⟨25, true, (370011/1000000)⟩, ⟨478, true, (114127/1000000)⟩, ⟨17, true, (12281/125000)⟩, ⟨27, true, (184011/1000000)⟩, ⟨26, true, (61533/500000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 23, 26, 27, 28, 30, 31, 32, 33, 35, 37, 42, 43, 55, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [6, 76, 57], ⟨45, true, (73251/250000)⟩⟩, ⟨.polynomial 24, [74, 69, 16], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 26, [70, 9, 3], ⟨258, true, (185017/500000)⟩⟩, ⟨.polynomial 29, [15, 62, 51], ⟨359, true, (323083/1000000)⟩⟩, ⟨.polynomial 74, [13], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 33, [16], ⟨135, false, (874861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 76, 14, 35, 29, 78, 70], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 74, 83, 35, 85, 5], ⟨357, true, (27417/200000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (874861/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨258, true, (185017/500000)⟩, ⟨235, true, (323083/1000000)⟩, ⟨45, true, (73251/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [53, 75, 84, 36, 40, 5], ⟨578, true, (101693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [53, 16, 83, 38, 8, 29, 65], ⟨456, true, (170147/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [54, 17, 84, 39, 20, 81, 41], ⟨146, true, (38221/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 18, 85, 40, 17, 30, 37], ⟨467, true, (144013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 27, 34, 89, 87, 29, 63], ⟨169, true, (194771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [56, 5, 89, 37, 88, 30, 64], ⟨179, true, (122281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 7, 88, 91, 41, 32, 17], ⟨167, true, (29489/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [56, 5, 83, 85, 94, 25, 24], ⟨16, true, (49539/500000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (49539/500000)⟩, ⟨167, true, (29489/200000)⟩, ⟨179, true, (122281/1000000)⟩, ⟨169, true, (194771/1000000)⟩, ⟨467, true, (144013/1000000)⟩, ⟨146, true, (38221/200000)⟩, ⟨456, true, (170147/1000000)⟩, ⟨578, true, (101693/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 5, 78, 20, 96, 16, 95], ⟨26, true, (62227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 33, 79, 32, 51, 54], ⟨456, false, (103277/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 70, 36, 10, 98, 43, 97], ⟨27, true, (197079/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 6, 79, 81, 82, 15], ⟨356, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 7, 80, 82, 84, 51, 33], ⟨468, true, (115027/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [59, 8, 81, 83, 15, 72], ⟨156, false, (125299/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [55, 69, 75, 10, 32, 6, 97], ⟨17, true, (98343/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 8, 73, 75, 34, 88, 27], ⟨347, true, (169687/1000000)⟩⟩]
def state23 : List Endpoint := [⟨347, true, (169687/1000000)⟩, ⟨17, true, (98343/1000000)⟩, ⟨156, false, (125299/200000)⟩, ⟨468, true, (115027/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (197079/1000000)⟩, ⟨456, false, (103277/250000)⟩, ⟨26, true, (62227/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 9, 74, 76, 80, 55, 3], ⟨478, true, (114199/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 28, 16, 77, 47, 9, 99], ⟨67, true, (2203/15625)⟩⟩, ⟨.polynomial 37, [7, 102, 93], ⟨25, true, (383079/1000000)⟩⟩, ⟨.polynomial 70, [104, 1, 88], ⟨37, true, (20437/62500)⟩⟩, ⟨.polynomial 38, [105, 102, 21], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 39, [105, 3, 79], ⟨56, true, (20437/62500)⟩⟩, ⟨.polynomial 42, [100, 98, 20], ⟨245, true, (356147/1000000)⟩⟩, ⟨.polynomial 43, [101, 97, 19], ⟨247, true, (330013/1000000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (330013/1000000)⟩, ⟨245, true, (356147/1000000)⟩, ⟨56, true, (20437/62500)⟩, ⟨38, true, (307903/1000000)⟩, ⟨37, true, (20437/62500)⟩, ⟨25, true, (383079/1000000)⟩, ⟨67, true, (2203/15625)⟩, ⟨478, true, (114199/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨247, true, (330013/1000000)⟩, ⟨245, true, (356147/1000000)⟩, ⟨56, true, (20437/62500)⟩, ⟨38, true, (307903/1000000)⟩, ⟨37, true, (20437/62500)⟩, ⟨25, true, (383079/1000000)⟩, ⟨478, true, (114199/1000000)⟩, ⟨347, true, (169687/1000000)⟩, ⟨17, true, (98343/1000000)⟩, ⟨468, true, (115027/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (197079/1000000)⟩, ⟨456, false, (103277/250000)⟩, ⟨26, true, (62227/500000)⟩, ⟨167, true, (29489/200000)⟩, ⟨179, true, (122281/1000000)⟩, ⟨169, true, (194771/1000000)⟩, ⟨467, true, (144013/1000000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (874861/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨568, true, (176397/1000000)⟩, ⟨168, true, (109619/1000000)⟩, ⟨69, true, (45747/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (125139/1000000)⟩, ⟨248, true, (145227/1000000)⟩, ⟨239, true, (160583/500000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 25, 26, 27, 33, 34, 37, 41, 43, 46, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [7, 57, 51], ⟨349, true, (355687/1000000)⟩⟩, ⟨.polynomial 48, [61, 60, 15], ⟨137, true, (66689/200000)⟩⟩, ⟨.polynomial 49, [62, 21, 25], ⟨138, true, (162261/500000)⟩⟩, ⟨.polynomial 50, [63, 61, 19], ⟨139, true, (380771/1000000)⟩⟩, ⟨.polynomial 51, [56, 55, 19], ⟨149, true, (308281/1000000)⟩⟩, ⟨.polynomial 75, [22, 56, 51], ⟨469, true, (330013/1000000)⟩⟩, ⟨.polynomial 71, [56, 54, 20], ⟨156, true, (66689/200000)⟩⟩, ⟨.polynomial 52, [77, 74, 35, 34, 45], ⟨234, true, (2537/20000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (2537/20000)⟩, ⟨156, true, (66689/200000)⟩, ⟨469, true, (330013/1000000)⟩, ⟨149, true, (308281/1000000)⟩, ⟨139, true, (380771/1000000)⟩, ⟨138, true, (162261/500000)⟩, ⟨137, true, (66689/200000)⟩, ⟨349, true, (355687/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [34, 5, 70, 69, 42], ⟨358, true, (72921/500000)⟩⟩, ⟨.polynomial 55, [1, 63, 10, 71, 42], ⟨248, true, (146793/1000000)⟩⟩, ⟨.polynomial 56, [72, 63, 9, 64, 43], ⟨489, true, (27273/200000)⟩⟩, ⟨.polynomial 59, [72, 65, 2, 67, 46], ⟨345, true, (1959/15625)⟩⟩, ⟨.polynomial 9, [89, 7, 85, 81, 51], ⟨14, true, (123129/1000000)⟩⟩, ⟨.polynomial 76, [81, 60, 79, 7, 25], ⟨269, true, (68551/500000)⟩⟩, ⟨.polynomial 72, [4, 38, 3, 27, 81, 86, 52], ⟨46, true, (24729/200000)⟩⟩, ⟨.polynomial 62, [69, 86, 6, 83, 77, 81, 48], ⟨268, true, (100853/1000000)⟩⟩]
def state26 : List Endpoint := [⟨268, true, (100853/1000000)⟩, ⟨46, true, (24729/200000)⟩, ⟨269, true, (68551/500000)⟩, ⟨14, true, (123129/1000000)⟩, ⟨345, true, (1959/15625)⟩, ⟨489, true, (27273/200000)⟩, ⟨248, true, (146793/1000000)⟩, ⟨358, true, (72921/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 16, [3, 34, 68, 92, 24, 4, 36], ⟨47, true, (107161/1000000)⟩⟩, ⟨.polynomial 63, [19, 13, 64, 38, 46, 77, 37], ⟨69, true, (94573/500000)⟩⟩, ⟨.polynomial 64, [8, 76, 7, 89, 85, 37, 56], ⟨346, true, (63283/500000)⟩⟩, ⟨.polynomial 65, [73, 17, 10, 71, 81, 69, 52], ⟨178, true, (17393/100000)⟩⟩, ⟨.polynomial 66, [81, 92, 45, 39, 41, 42, 62], ⟨168, true, (110429/1000000)⟩⟩, ⟨.polynomial 73, [9, 0, 77, 40, 82, 30, 55], ⟨568, true, (88547/500000)⟩⟩, ⟨.polynomial 67, [35, 7, 90], ⟨24, true, (341099/1000000)⟩⟩, ⟨.polynomial 23, [6, 97, 78], ⟨45, true, (293161/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (293161/1000000)⟩, ⟨24, true, (341099/1000000)⟩, ⟨568, true, (88547/500000)⟩, ⟨168, true, (110429/1000000)⟩, ⟨178, true, (17393/100000)⟩, ⟨346, true, (63283/500000)⟩, ⟨69, true, (94573/500000)⟩, ⟨47, true, (107161/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 77, [95, 10, 82], ⟨239, true, (161551/500000)⟩⟩, ⟨.polynomial 26, [91, 9, 3], ⟨258, true, (370947/1000000)⟩⟩, ⟨.polynomial 78, [26, 71], ⟨47, true, (107423/1000000)⟩⟩, ⟨.polynomial 33, [15], ⟨135, false, (13666/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 96, 13, 41, 31, 98, 90], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 94, 103, 40, 60, 3], ⟨578, true, (12727/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 14, 102, 43, 6, 31, 84], ⟨456, true, (17059/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 15, 103, 44, 18, 100, 61], ⟨146, true, (191411/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (191411/1000000)⟩, ⟨456, true, (17059/100000)⟩, ⟨578, true, (12727/125000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (13666/15625)⟩, ⟨47, true, (107423/1000000)⟩, ⟨258, true, (370947/1000000)⟩, ⟨239, true, (161551/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 16, 104, 45, 5, 32, 38], ⟨467, true, (144853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 43, 35, 108, 106, 29, 82], ⟨169, true, (100179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 52, 108, 38, 107, 30, 83], ⟨179, true, (123533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [76, 6, 107, 110, 43, 33, 15], ⟨167, true, (74271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [76, 5, 102, 104, 113, 23, 61], ⟨16, true, (99097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [71, 5, 97, 18, 115, 14, 114], ⟨26, true, (125001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 31, 98, 48, 71, 74], ⟨456, false, (411603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 89, 37, 57, 117, 44, 116], ⟨27, true, (20359/100000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (20359/100000)⟩, ⟨456, false, (411603/1000000)⟩, ⟨26, true, (125001/1000000)⟩, ⟨16, true, (99097/1000000)⟩, ⟨167, true, (74271/500000)⟩, ⟨179, true, (123533/1000000)⟩, ⟨169, true, (100179/500000)⟩, ⟨467, true, (144853/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨27, true, (20359/100000)⟩, ⟨456, false, (411603/1000000)⟩, ⟨26, true, (125001/1000000)⟩, ⟨16, true, (99097/1000000)⟩, ⟨167, true, (74271/500000)⟩, ⟨179, true, (123533/1000000)⟩, ⟨169, true, (100179/500000)⟩, ⟨467, true, (144853/1000000)⟩, ⟨456, true, (17059/100000)⟩, ⟨578, true, (12727/125000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (13666/15625)⟩, ⟨47, true, (107423/1000000)⟩, ⟨239, true, (161551/500000)⟩, ⟨568, true, (88547/500000)⟩, ⟨168, true, (110429/1000000)⟩, ⟨178, true, (17393/100000)⟩, ⟨346, true, (63283/500000)⟩, ⟨69, true, (94573/500000)⟩, ⟨14, true, (123129/1000000)⟩, ⟨345, true, (1959/15625)⟩, ⟨489, true, (27273/200000)⟩, ⟨248, true, (146793/1000000)⟩, ⟨56, true, (20437/62500)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 22, 27, 28, 29, 30, 42, 50, 58, 61, 65, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [36, 6, 57, 59, 61, 29, 21], ⟨468, true, (28781/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [37, 7, 58, 60, 12, 49], ⟨156, false, (313161/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 47, 52, 9, 21, 5, 74], ⟨17, true, (98367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 7, 50, 52, 23, 65, 20], ⟨347, true, (42489/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 8, 51, 53, 57, 33, 3], ⟨478, true, (114219/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [39, 21, 14, 54, 28, 8, 76], ⟨67, true, (35557/250000)⟩⟩, ⟨.polynomial 37, [6, 79, 70], ⟨25, true, (38959/100000)⟩⟩, ⟨.polynomial 70, [81, 1, 65], ⟨37, true, (82057/250000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (82057/250000)⟩, ⟨25, true, (38959/100000)⟩, ⟨67, true, (35557/250000)⟩, ⟨478, true, (114219/1000000)⟩, ⟨347, true, (42489/250000)⟩, ⟨17, true, (98367/1000000)⟩, ⟨156, false, (313161/500000)⟩, ⟨468, true, (28781/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [82, 79, 18], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 79, [21, 82, 63], ⟨45, true, (293423/1000000)⟩⟩, ⟨.polynomial 39, [83, 4, 57], ⟨56, true, (82057/250000)⟩⟩, ⟨.polynomial 42, [78, 76, 19], ⟨245, true, (35659/100000)⟩⟩, ⟨.polynomial 43, [79, 75, 19], ⟨247, true, (330853/1000000)⟩⟩, ⟨.polynomial 46, [9, 69, 63], ⟨349, true, (88989/250000)⟩⟩, ⟨.polynomial 48, [73, 72, 18], ⟨137, true, (167271/500000)⟩⟩, ⟨.polynomial 49, [74, 25, 30], ⟨138, true, (162697/500000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (162697/500000)⟩, ⟨137, true, (167271/500000)⟩, ⟨349, true, (88989/250000)⟩, ⟨247, true, (330853/1000000)⟩, ⟨245, true, (35659/100000)⟩, ⟨56, true, (82057/250000)⟩, ⟨45, true, (293423/1000000)⟩, ⟨38, true, (61593/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 50, [75, 73, 22], ⟨139, true, (193179/500000)⟩⟩, ⟨.polynomial 51, [68, 67, 22], ⟨149, true, (309533/1000000)⟩⟩, ⟨.polynomial 75, [25, 68, 63], ⟨469, true, (330853/1000000)⟩⟩, ⟨.polynomial 71, [68, 66, 23], ⟨156, true, (167271/500000)⟩⟩, ⟨.polynomial 52, [89, 86, 33, 42, 57], ⟨234, true, (31937/250000)⟩⟩, ⟨.polynomial 53, [41, 5, 82, 81, 54], ⟨358, true, (1461/10000)⟩⟩, ⟨.polynomial 55, [1, 75, 10, 83, 54], ⟨248, true, (92/625)⟩⟩, ⟨.polynomial 56, [84, 75, 9, 76, 55], ⟨489, true, (136447/1000000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (136447/1000000)⟩, ⟨248, true, (92/625)⟩, ⟨358, true, (1461/10000)⟩, ⟨234, true, (31937/250000)⟩, ⟨156, true, (167271/500000)⟩, ⟨469, true, (330853/1000000)⟩, ⟨149, true, (309533/1000000)⟩, ⟨139, true, (193179/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 59, [84, 77, 2, 79, 58], ⟨345, true, (125461/1000000)⟩⟩, ⟨.polynomial 9, [100, 7, 97, 93, 63], ⟨14, true, (123339/1000000)⟩⟩, ⟨.polynomial 76, [93, 72, 91, 7, 27], ⟨269, true, (137793/1000000)⟩⟩, ⟨.polynomial 72, [4, 45, 3, 29, 93, 98, 64], ⟨46, true, (124861/1000000)⟩⟩, ⟨.polynomial 62, [81, 98, 6, 95, 89, 93, 60], ⟨268, true, (25233/250000)⟩⟩, ⟨.polynomial 63, [18, 12, 75, 55, 57, 88, 40], ⟨69, true, (23979/125000)⟩⟩, ⟨.polynomial 64, [7, 87, 6, 100, 96, 40, 67], ⟨346, true, (126667/1000000)⟩⟩, ⟨.polynomial 65, [84, 16, 9, 82, 92, 80, 63], ⟨178, true, (87171/500000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (87171/500000)⟩, ⟨346, true, (126667/1000000)⟩, ⟨69, true, (23979/125000)⟩, ⟨268, true, (25233/250000)⟩, ⟨46, true, (124861/1000000)⟩, ⟨269, true, (137793/1000000)⟩, ⟨14, true, (123339/1000000)⟩, ⟨345, true, (125461/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 66, [92, 103, 59, 42, 58, 46, 73], ⟨168, true, (110523/1000000)⟩⟩, ⟨.polynomial 73, [8, 0, 88, 43, 93, 32, 66], ⟨568, true, (4431/25000)⟩⟩, ⟨.polynomial 67, [36, 6, 101], ⟨24, true, (171431/500000)⟩⟩, ⟨.polynomial 77, [105, 8, 92], ⟨239, true, (323793/1000000)⟩⟩, ⟨.polynomial 26, [101, 7, 2], ⟨258, true, (92793/250000)⟩⟩, ⟨.polynomial 78, [24, 81], ⟨47, true, (107697/1000000)⟩⟩, ⟨.polynomial 33, [13], ⟨135, false, (874539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [83, 106, 11, 41, 30, 108, 100], ⟨368, true, (121973/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (121973/1000000)⟩, ⟨135, false, (874539/1000000)⟩, ⟨47, true, (107697/1000000)⟩, ⟨258, true, (92793/250000)⟩, ⟨239, true, (323793/1000000)⟩, ⟨24, true, (171431/500000)⟩, ⟨568, true, (4431/25000)⟩, ⟨168, true, (110523/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨368, true, (121973/1000000)⟩, ⟨135, false, (874539/1000000)⟩, ⟨47, true, (107697/1000000)⟩, ⟨258, true, (92793/250000)⟩, ⟨239, true, (323793/1000000)⟩, ⟨24, true, (171431/500000)⟩, ⟨568, true, (4431/25000)⟩, ⟨168, true, (110523/1000000)⟩, ⟨178, true, (87171/500000)⟩, ⟨346, true, (126667/1000000)⟩, ⟨69, true, (23979/125000)⟩, ⟨268, true, (25233/250000)⟩, ⟨14, true, (123339/1000000)⟩, ⟨345, true, (125461/1000000)⟩, ⟨489, true, (136447/1000000)⟩, ⟨248, true, (92/625)⟩, ⟨156, true, (167271/500000)⟩, ⟨139, true, (193179/500000)⟩, ⟨137, true, (167271/500000)⟩, ⟨247, true, (330853/1000000)⟩, ⟨245, true, (35659/100000)⟩, ⟨56, true, (82057/250000)⟩, ⟨45, true, (293423/1000000)⟩, ⟨37, true, (82057/250000)⟩, ⟨25, true, (38959/100000)⟩, ⟨478, true, (114219/1000000)⟩, ⟨17, true, (98367/1000000)⟩, ⟨27, true, (20359/100000)⟩, ⟨26, true, (125001/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 20, 23, 25, 27, 28, 29, 30, 32, 33, 35, 37, 40, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [48, 69, 78, 27, 35, 3], ⟨578, true, (50923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 12, 77, 29, 23, 21, 59], ⟨456, true, (34147/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [49, 13, 78, 30, 14, 75, 36], ⟨146, true, (47907/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 14, 79, 31, 5, 22, 28], ⟨467, true, (145169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 33, 25, 83, 81, 21, 57], ⟨169, true, (25357/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 35, 83, 28, 82, 22, 58], ⟨179, true, (62063/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [51, 6, 82, 85, 32, 24, 14], ⟨167, true, (74401/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [51, 5, 77, 79, 87, 19, 39], ⟨16, true, (793/8000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (793/8000)⟩, ⟨167, true, (74401/500000)⟩, ⟨179, true, (62063/500000)⟩, ⟨169, true, (25357/125000)⟩, ⟨467, true, (145169/1000000)⟩, ⟨146, true, (47907/250000)⟩, ⟨456, true, (34147/200000)⟩, ⟨578, true, (50923/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [46, 5, 72, 17, 89, 13, 88], ⟨26, true, (125229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 25, 73, 38, 46, 49], ⟨456, false, (411249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 64, 28, 40, 91, 34, 90], ⟨27, true, (25807/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [52, 6, 73, 75, 77, 45, 25], ⟨468, true, (23027/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [53, 7, 74, 76, 13, 65], ⟨156, false, (626259/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [49, 63, 68, 9, 25, 5, 90], ⟨17, true, (49201/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 7, 66, 68, 27, 81, 23], ⟨347, true, (34007/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 8, 67, 69, 73, 49, 3], ⟨478, true, (114223/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (114223/1000000)⟩, ⟨347, true, (34007/200000)⟩, ⟨17, true, (49201/500000)⟩, ⟨156, false, (626259/1000000)⟩, ⟨468, true, (23027/200000)⟩, ⟨27, true, (25807/125000)⟩, ⟨456, false, (411249/1000000)⟩, ⟨26, true, (125229/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 24, 15, 70, 37, 8, 92], ⟨67, true, (142603/1000000)⟩⟩, ⟨.polynomial 37, [6, 95, 86], ⟨25, true, (49057/125000)⟩⟩, ⟨.polynomial 70, [97, 1, 81], ⟨37, true, (328603/1000000)⟩⟩, ⟨.polynomial 38, [98, 95, 19], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 79, [22, 98, 79], ⟨45, true, (293697/1000000)⟩⟩, ⟨.polynomial 39, [99, 4, 73], ⟨56, true, (328603/1000000)⟩⟩, ⟨.polynomial 42, [94, 92, 20], ⟨245, true, (71347/200000)⟩⟩, ⟨.polynomial 43, [95, 91, 19], ⟨247, true, (331169/1000000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (331169/1000000)⟩, ⟨245, true, (71347/200000)⟩, ⟨56, true, (328603/1000000)⟩, ⟨45, true, (293697/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨37, true, (328603/1000000)⟩, ⟨25, true, (49057/125000)⟩, ⟨67, true, (142603/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 46, [9, 85, 79], ⟨349, true, (71207/200000)⟩⟩, ⟨.polynomial 48, [89, 88, 18], ⟨137, true, (167401/500000)⟩⟩, ⟨.polynomial 49, [90, 26, 33], ⟨138, true, (40687/125000)⟩⟩, ⟨.polynomial 50, [91, 89, 22], ⟨139, true, (48607/125000)⟩⟩, ⟨.polynomial 51, [84, 83, 22], ⟨149, true, (155063/500000)⟩⟩, ⟨.polynomial 75, [25, 84, 79], ⟨469, true, (331169/1000000)⟩⟩, ⟨.polynomial 71, [84, 82, 23], ⟨156, true, (167401/500000)⟩⟩, ⟨.polynomial 52, [105, 102, 35, 46, 73], ⟨234, true, (64007/500000)⟩⟩]
def state38 : List Endpoint := [⟨234, true, (64007/500000)⟩, ⟨156, true, (167401/500000)⟩, ⟨469, true, (331169/1000000)⟩, ⟨149, true, (155063/500000)⟩, ⟨139, true, (48607/125000)⟩, ⟨138, true, (40687/125000)⟩, ⟨137, true, (167401/500000)⟩, ⟨349, true, (71207/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨234, true, (64007/500000)⟩, ⟨156, true, (167401/500000)⟩, ⟨469, true, (331169/1000000)⟩, ⟨149, true, (155063/500000)⟩, ⟨139, true, (48607/125000)⟩, ⟨138, true, (40687/125000)⟩, ⟨137, true, (167401/500000)⟩, ⟨349, true, (71207/200000)⟩, ⟨247, true, (331169/1000000)⟩, ⟨245, true, (71347/200000)⟩, ⟨56, true, (328603/1000000)⟩, ⟨45, true, (293697/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨37, true, (328603/1000000)⟩, ⟨25, true, (49057/125000)⟩, ⟨478, true, (114223/1000000)⟩, ⟨17, true, (49201/500000)⟩, ⟨468, true, (23027/200000)⟩, ⟨27, true, (25807/125000)⟩, ⟨456, false, (411249/1000000)⟩, ⟨26, true, (125229/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (874539/1000000)⟩, ⟨568, true, (4431/25000)⟩, ⟨69, true, (23979/125000)⟩, ⟨345, true, (125461/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 32, 33, 38, 42, 45, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [25, 5, 63, 62, 35], ⟨358, true, (36539/250000)⟩⟩, ⟨.polynomial 55, [1, 56, 10, 64, 35], ⟨248, true, (5893/40000)⟩⟩, ⟨.polynomial 56, [65, 56, 9, 57, 36], ⟨489, true, (136471/1000000)⟩⟩, ⟨.polynomial 59, [65, 58, 2, 60, 39], ⟨345, true, (3137/25000)⟩⟩, ⟨.polynomial 9, [81, 7, 78, 74, 44], ⟨14, true, (123439/1000000)⟩⟩, ⟨.polynomial 76, [74, 53, 72, 7, 24], ⟨269, true, (137983/1000000)⟩⟩, ⟨.polynomial 72, [4, 30, 3, 26, 74, 79, 45], ⟨46, true, (62689/500000)⟩⟩, ⟨.polynomial 62, [62, 79, 6, 76, 70, 74, 41], ⟨268, true, (100949/1000000)⟩⟩]
def state39 : List Endpoint := [⟨268, true, (100949/1000000)⟩, ⟨46, true, (62689/500000)⟩, ⟨269, true, (137983/1000000)⟩, ⟨14, true, (123439/1000000)⟩, ⟨345, true, (3137/25000)⟩, ⟨489, true, (136471/1000000)⟩, ⟨248, true, (5893/40000)⟩, ⟨358, true, (36539/250000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [18, 12, 56, 36, 38, 69, 30], ⟨69, true, (38591/200000)⟩⟩, ⟨.polynomial 64, [7, 68, 6, 81, 77, 30, 48], ⟨346, true, (126689/1000000)⟩⟩, ⟨.polynomial 65, [65, 16, 9, 63, 73, 61, 44], ⟨178, true, (87219/500000)⟩⟩, ⟨.polynomial 66, [73, 84, 40, 32, 39, 34, 54], ⟨168, true, (55271/500000)⟩⟩, ⟨.polynomial 73, [8, 0, 69, 33, 74, 29, 47], ⟨568, true, (8863/50000)⟩⟩, ⟨.polynomial 67, [33, 6, 82], ⟨24, true, (343607/1000000)⟩⟩, ⟨.polynomial 77, [86, 8, 73], ⟨239, true, (323983/1000000)⟩⟩, ⟨.polynomial 26, [82, 7, 2], ⟨258, true, (371209/1000000)⟩⟩]
def state40 : List Endpoint := [⟨258, true, (371209/1000000)⟩, ⟨239, true, (323983/1000000)⟩, ⟨24, true, (343607/1000000)⟩, ⟨568, true, (8863/50000)⟩, ⟨168, true, (55271/500000)⟩, ⟨178, true, (87219/500000)⟩, ⟨346, true, (126689/1000000)⟩, ⟨69, true, (38591/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [24, 62], ⟨47, true, (107799/1000000)⟩⟩, ⟨.polynomial 33, [13], ⟨135, false, (21863/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 87, 11, 38, 30, 89, 81], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 85, 94, 37, 51, 3], ⟨578, true, (101851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 12, 93, 40, 31, 29, 75], ⟨456, true, (42703/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 13, 94, 41, 16, 91, 52], ⟨146, true, (7669/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 14, 95, 42, 5, 30, 37], ⟨467, true, (145287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 49, 33, 99, 97, 27, 73], ⟨169, true, (101959/500000)⟩⟩]
def state41 : List Endpoint := [⟨169, true, (101959/500000)⟩, ⟨467, true, (145287/1000000)⟩, ⟨146, true, (7669/40000)⟩, ⟨456, true, (42703/250000)⟩, ⟨578, true, (101851/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (21863/25000)⟩, ⟨47, true, (107799/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 51, 99, 37, 98, 28, 74], ⟨179, true, (124391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 6, 98, 101, 41, 31, 14], ⟨167, true, (37221/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 5, 93, 95, 103, 21, 55], ⟨16, true, (99139/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 5, 88, 17, 105, 13, 104], ⟨26, true, (5013/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 29, 89, 54, 62, 65], ⟨456, false, (205583/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 80, 35, 56, 107, 43, 106], ⟨27, true, (207643/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [68, 6, 89, 91, 93, 61, 27], ⟨468, true, (57569/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [69, 7, 90, 92, 13, 81], ⟨156, false, (313123/500000)⟩⟩]
def state42 : List Endpoint := [⟨156, false, (313123/500000)⟩, ⟨468, true, (57569/500000)⟩, ⟨27, true, (207643/1000000)⟩, ⟨456, false, (205583/500000)⟩, ⟨26, true, (5013/40000)⟩, ⟨16, true, (99139/1000000)⟩, ⟨167, true, (37221/250000)⟩, ⟨179, true, (124391/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨156, false, (313123/500000)⟩, ⟨468, true, (57569/500000)⟩, ⟨27, true, (207643/1000000)⟩, ⟨456, false, (205583/500000)⟩, ⟨26, true, (5013/40000)⟩, ⟨16, true, (99139/1000000)⟩, ⟨167, true, (37221/250000)⟩, ⟨179, true, (124391/1000000)⟩, ⟨169, true, (101959/500000)⟩, ⟨467, true, (145287/1000000)⟩, ⟨456, true, (42703/250000)⟩, ⟨578, true, (101851/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (21863/25000)⟩, ⟨47, true, (107799/1000000)⟩, ⟨239, true, (323983/1000000)⟩, ⟨568, true, (8863/50000)⟩, ⟨168, true, (55271/500000)⟩, ⟨178, true, (87219/500000)⟩, ⟨346, true, (126689/1000000)⟩, ⟨69, true, (38591/200000)⟩, ⟨14, true, (123439/1000000)⟩, ⟨345, true, (3137/25000)⟩, ⟨248, true, (5893/40000)⟩, ⟨56, true, (328603/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 27, 28, 30, 42, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [32, 46, 51, 9, 21, 5, 73], ⟨17, true, (98419/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 7, 49, 51, 23, 64, 20], ⟨347, true, (170053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 8, 50, 52, 56, 32, 3], ⟨478, true, (7139/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [38, 21, 14, 53, 27, 8, 75], ⟨67, true, (14271/100000)⟩⟩, ⟨.polynomial 70, [79, 0, 63], ⟨37, true, (32871/100000)⟩⟩, ⟨.polynomial 79, [19, 79, 60], ⟨45, true, (293799/1000000)⟩⟩, ⟨.polynomial 39, [80, 2, 54], ⟨56, true, (32871/100000)⟩⟩, ⟨.polynomial 42, [75, 73, 17], ⟨245, true, (89203/250000)⟩⟩]
def state43 : List Endpoint := [⟨245, true, (89203/250000)⟩, ⟨56, true, (32871/100000)⟩, ⟨45, true, (293799/1000000)⟩, ⟨37, true, (32871/100000)⟩, ⟨67, true, (14271/100000)⟩, ⟨478, true, (7139/62500)⟩, ⟨347, true, (170053/1000000)⟩, ⟨17, true, (98419/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [76, 72, 17], ⟨247, true, (331287/1000000)⟩⟩, ⟨.polynomial 46, [7, 66, 60], ⟨349, true, (356053/1000000)⟩⟩, ⟨.polynomial 48, [70, 69, 16], ⟨137, true, (83721/250000)⟩⟩, ⟨.polynomial 49, [71, 23, 28], ⟨138, true, (81379/250000)⟩⟩, ⟨.polynomial 50, [72, 70, 20], ⟨139, true, (194959/500000)⟩⟩, ⟨.polynomial 51, [65, 64, 20], ⟨149, true, (310391/1000000)⟩⟩, ⟨.polynomial 75, [23, 65, 60], ⟨469, true, (331287/1000000)⟩⟩, ⟨.polynomial 52, [85, 82, 30, 38, 53], ⟨234, true, (128093/1000000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (128093/1000000)⟩, ⟨469, true, (331287/1000000)⟩, ⟨149, true, (310391/1000000)⟩, ⟨139, true, (194959/500000)⟩, ⟨138, true, (81379/250000)⟩, ⟨137, true, (83721/250000)⟩, ⟨349, true, (356053/1000000)⟩, ⟨247, true, (331287/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [38, 4, 78, 77, 50], ⟨358, true, (18271/125000)⟩⟩, ⟨.polynomial 55, [1, 71, 9, 79, 50], ⟨248, true, (147373/1000000)⟩⟩, ⟨.polynomial 56, [80, 71, 8, 72, 51], ⟨489, true, (34119/250000)⟩⟩, ⟨.polynomial 59, [80, 73, 2, 75, 54], ⟨345, true, (31371/250000)⟩⟩, ⟨.polynomial 9, [96, 6, 93, 89, 59], ⟨14, true, (123483/1000000)⟩⟩, ⟨.polynomial 76, [89, 68, 87, 6, 24], ⟨269, true, (69019/500000)⟩⟩, ⟨.polynomial 72, [4, 42, 3, 26, 89, 94, 60], ⟨46, true, (125593/1000000)⟩⟩, ⟨.polynomial 62, [77, 94, 6, 91, 85, 89, 56], ⟨268, true, (100953/1000000)⟩⟩]
def state45 : List Endpoint := [⟨268, true, (100953/1000000)⟩, ⟨46, true, (125593/1000000)⟩, ⟨269, true, (69019/500000)⟩, ⟨14, true, (123483/1000000)⟩, ⟨345, true, (31371/250000)⟩, ⟨489, true, (34119/250000)⟩, ⟨248, true, (147373/1000000)⟩, ⟨358, true, (18271/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 63, [17, 11, 71, 51, 53, 84, 37], ⟨69, true, (96703/500000)⟩⟩, ⟨.polynomial 64, [7, 83, 6, 96, 92, 37, 63], ⟨346, true, (25339/200000)⟩⟩, ⟨.polynomial 65, [80, 15, 9, 78, 88, 76, 59], ⟨178, true, (87233/500000)⟩⟩, ⟨.polynomial 66, [88, 99, 55, 39, 54, 43, 69], ⟨168, true, (22109/200000)⟩⟩, ⟨.polynomial 73, [8, 0, 84, 40, 89, 29, 62], ⟨568, true, (35453/200000)⟩⟩, ⟨.polynomial 67, [33, 6, 97], ⟨24, true, (171959/500000)⟩⟩, ⟨.polynomial 77, [101, 8, 88], ⟨239, true, (162019/500000)⟩⟩, ⟨.polynomial 26, [97, 7, 2], ⟨258, true, (185609/500000)⟩⟩]
def state46 : List Endpoint := [⟨258, true, (185609/500000)⟩, ⟨239, true, (162019/500000)⟩, ⟨24, true, (171959/500000)⟩, ⟨568, true, (35453/200000)⟩, ⟨168, true, (22109/200000)⟩, ⟨178, true, (87233/500000)⟩, ⟨346, true, (25339/200000)⟩, ⟨69, true, (96703/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨258, true, (185609/500000)⟩, ⟨239, true, (162019/500000)⟩, ⟨24, true, (171959/500000)⟩, ⟨168, true, (22109/200000)⟩, ⟨178, true, (87233/500000)⟩, ⟨346, true, (25339/200000)⟩, ⟨69, true, (96703/500000)⟩, ⟨268, true, (100953/1000000)⟩, ⟨14, true, (123483/1000000)⟩, ⟨345, true, (31371/250000)⟩, ⟨248, true, (147373/1000000)⟩, ⟨139, true, (194959/500000)⟩, ⟨137, true, (83721/250000)⟩, ⟨247, true, (331287/1000000)⟩, ⟨245, true, (89203/250000)⟩, ⟨56, true, (32871/100000)⟩, ⟨45, true, (293799/1000000)⟩, ⟨37, true, (32871/100000)⟩, ⟨478, true, (7139/62500)⟩, ⟨17, true, (98419/1000000)⟩, ⟨27, true, (207643/1000000)⟩, ⟨26, true, (5013/40000)⟩, ⟨368, true, (60987/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨15, true, (10811/100000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 4, 5, 6, 7, 8, 11, 12, 14, 19, 21, 23, 24, 25, 26, 27, 29, 31, 34, 36, 44, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 80, [56, 22, 3], ⟨138, true, (325519/1000000)⟩⟩, ⟨.polynomial 78, [14, 42], ⟨47, true, (53919/500000)⟩⟩, ⟨.polynomial 33, [11], ⟨135, false, (218629/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [43, 64, 73, 23, 30, 3], ⟨578, true, (25463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [43, 11, 72, 25, 20, 18, 54], ⟨456, true, (42711/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [44, 12, 73, 26, 13, 70, 31], ⟨146, true, (23971/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 13, 74, 27, 4, 19, 24], ⟨467, true, (36333/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 30, 22, 78, 76, 18, 52], ⟨169, true, (3193/15625)⟩⟩]
def state47 : List Endpoint := [⟨169, true, (3193/15625)⟩, ⟨467, true, (36333/250000)⟩, ⟨146, true, (23971/125000)⟩, ⟨456, true, (42711/250000)⟩, ⟨578, true, (25463/250000)⟩, ⟨135, false, (218629/250000)⟩, ⟨47, true, (53919/500000)⟩, ⟨138, true, (325519/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 32, 78, 25, 77, 19, 53], ⟨179, true, (15563/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 31, 77, 80, 28, 21, 13], ⟨167, true, (148913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [46, 5, 72, 74, 82, 18, 35], ⟨16, true, (19829/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [41, 5, 67, 16, 84, 13, 83], ⟨26, true, (25073/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 4, 66, 68, 9, 57], ⟨156, false, (626243/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [41, 55, 60, 6, 21, 2, 82], ⟨17, true, (49213/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [1, 4, 58, 60, 23, 73, 19], ⟨347, true, (21257/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 19, 11, 61, 30, 4, 83], ⟨67, true, (142741/1000000)⟩⟩]
def state48 : List Endpoint := [⟨67, true, (142741/1000000)⟩, ⟨347, true, (21257/125000)⟩, ⟨17, true, (49213/500000)⟩, ⟨156, false, (626243/1000000)⟩, ⟨26, true, (25073/200000)⟩, ⟨16, true, (19829/200000)⟩, ⟨167, true, (148913/1000000)⟩, ⟨179, true, (15563/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 79, [14, 86, 67], ⟨45, true, (146919/500000)⟩⟩, ⟨.polynomial 39, [87, 1, 61], ⟨56, true, (328741/1000000)⟩⟩, ⟨.polynomial 42, [82, 80, 13], ⟨245, true, (89211/250000)⟩⟩, ⟨.polynomial 43, [83, 79, 12], ⟨247, true, (82833/250000)⟩⟩, ⟨.polynomial 46, [5, 73, 67], ⟨349, true, (44507/125000)⟩⟩, ⟨.polynomial 48, [77, 76, 11], ⟨137, true, (334913/1000000)⟩⟩, ⟨.polynomial 50, [78, 76, 14], ⟨139, true, (24397/62500)⟩⟩, ⟨.polynomial 51, [71, 70, 14], ⟨149, true, (38813/125000)⟩⟩]
def state49 : List Endpoint := [⟨149, true, (38813/125000)⟩, ⟨139, true, (24397/62500)⟩, ⟨137, true, (334913/1000000)⟩, ⟨349, true, (44507/125000)⟩, ⟨247, true, (82833/250000)⟩, ⟨245, true, (89211/250000)⟩, ⟨56, true, (328741/1000000)⟩, ⟨45, true, (146919/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨149, true, (38813/125000)⟩, ⟨139, true, (24397/62500)⟩, ⟨137, true, (334913/1000000)⟩, ⟨349, true, (44507/125000)⟩, ⟨247, true, (82833/250000)⟩, ⟨245, true, (89211/250000)⟩, ⟨56, true, (328741/1000000)⟩, ⟨45, true, (146919/500000)⟩, ⟨17, true, (49213/500000)⟩, ⟨26, true, (25073/200000)⟩, ⟨578, true, (25463/250000)⟩, ⟨138, true, (325519/1000000)⟩, ⟨239, true, (162019/500000)⟩, ⟨69, true, (96703/500000)⟩, ⟨268, true, (100953/1000000)⟩, ⟨345, true, (31371/250000)⟩, ⟨248, true, (147373/1000000)⟩, ⟨478, true, (7139/62500)⟩, ⟨368, true, (60987/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨15, true, (10811/100000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (55341/100000)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 20, 23, 25, 30, 31, 33, 34, 42, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [55, 52, 12, 16, 28], ⟨234, true, (3203/25000)⟩⟩, ⟨.polynomial 53, [16, 12, 50, 49, 26], ⟨358, true, (146171/1000000)⟩⟩, ⟨.polynomial 55, [1, 45, 7, 51, 26], ⟨248, true, (147391/1000000)⟩⟩, ⟨.polynomial 56, [52, 45, 6, 46, 27], ⟨489, true, (136477/1000000)⟩⟩, ⟨.polynomial 59, [52, 47, 2, 48, 30], ⟨345, true, (25097/200000)⟩⟩, ⟨.polynomial 9, [66, 5, 63, 59, 34], ⟨14, true, (61751/500000)⟩⟩, ⟨.polynomial 72, [3, 19, 2, 15, 58, 63, 34], ⟨46, true, (125679/1000000)⟩⟩, ⟨.polynomial 64, [4, 52, 3, 63, 59, 25, 35], ⟨346, true, (126697/1000000)⟩⟩]
def state50 : List Endpoint := [⟨346, true, (126697/1000000)⟩, ⟨46, true, (125679/1000000)⟩, ⟨14, true, (61751/500000)⟩, ⟨345, true, (25097/200000)⟩, ⟨489, true, (136477/1000000)⟩, ⟨248, true, (147391/1000000)⟩, ⟨358, true, (146171/1000000)⟩, ⟨234, true, (3203/25000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [51, 10, 6, 49, 57, 47, 32], ⟨178, true, (43619/250000)⟩⟩, ⟨.polynomial 67, [18, 2, 62], ⟨24, true, (86011/250000)⟩⟩, ⟨.polynomial 78, [14, 44], ⟨47, true, (26963/250000)⟩⟩, ⟨.polynomial 33, [6], ⟨135, false, (174903/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [45, 26, 69, 21, 19, 17, 55], ⟨456, true, (21357/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [46, 27, 70, 22, 7, 67, 35], ⟨146, true, (95893/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 28, 71, 23, 3, 18, 31], ⟨467, true, (36337/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 34, 21, 75, 73, 16, 53], ⟨169, true, (8181/40000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (8181/40000)⟩, ⟨467, true, (36337/250000)⟩, ⟨146, true, (95893/500000)⟩, ⟨456, true, (21357/125000)⟩, ⟨135, false, (174903/200000)⟩, ⟨47, true, (26963/250000)⟩, ⟨24, true, (86011/250000)⟩, ⟨178, true, (43619/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 34, 73, 76, 24, 18, 7], ⟨167, true, (37231/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [47, 4, 68, 70, 78, 11, 38], ⟨16, true, (99147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [43, 4, 65, 10, 80, 8, 79], ⟨26, true, (125381/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 10, 29, 58, 25, 1, 76], ⟨67, true, (571/4000)⟩⟩, ⟨.polynomial 70, [80, 0, 66], ⟨37, true, (263/800)⟩⟩, ⟨.polynomial 43, [74, 71, 6], ⟨247, true, (82837/250000)⟩⟩, ⟨.polynomial 50, [69, 67, 6], ⟨139, true, (15621/40000)⟩⟩, ⟨.polynomial 71, [62, 60, 6], ⟨156, true, (83731/250000)⟩⟩]
def state52 : List Endpoint := [⟨156, true, (83731/250000)⟩, ⟨139, true, (15621/40000)⟩, ⟨247, true, (82837/250000)⟩, ⟨37, true, (263/800)⟩, ⟨67, true, (571/4000)⟩, ⟨26, true, (125381/1000000)⟩, ⟨16, true, (99147/1000000)⟩, ⟨167, true, (37231/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨156, true, (83731/250000)⟩, ⟨139, true, (15621/40000)⟩, ⟨247, true, (82837/250000)⟩, ⟨37, true, (263/800)⟩, ⟨26, true, (125381/1000000)⟩, ⟨135, false, (174903/200000)⟩, ⟨268, true, (100953/1000000)⟩, ⟨478, true, (7139/62500)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 5, 12, 38, 41, 43, 44, 47, 48, 51, 56, 57, 58, 59, 60, 62, 64, 65, 69, 71, 73, 75, 76, 77, 80, 81, 82, 83] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 78, [2, 15], ⟨47, true, (53929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [15, 7, 29, 5, 0, 3, 8], ⟨467, true, (29071/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [15, 11, 32, 5, 31, 3, 20], ⟨179, true, (15571/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [8, 3, 25, 11, 14, 15], ⟨456, false, (411127/1000000)⟩⟩, ⟨.polynomial 51, [24, 23, 1], ⟨149, true, (38821/125000)⟩⟩, ⟨.polynomial 75, [3, 24, 21], ⟨469, true, (66271/200000)⟩⟩, ⟨.polynomial 76, [32, 23, 30, 0, 2], ⟨269, true, (69033/500000)⟩⟩, ⟨.polynomial 13, [32, 23, 0, 26, 17], ⟨279, true, (123281/1000000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (123281/1000000)⟩, ⟨269, true, (69033/500000)⟩, ⟨469, true, (66271/200000)⟩, ⟨149, true, (38821/125000)⟩, ⟨456, false, (411127/1000000)⟩, ⟨179, true, (15571/125000)⟩, ⟨467, true, (29071/200000)⟩, ⟨47, true, (53929/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 77, [35, 1, 29], ⟨239, true, (162033/500000)⟩⟩]
def state54 : List Endpoint := [⟨239, true, (162033/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-162033/500000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-38821/125000),[])]
def factor4 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-69033/500000),[])]
def factor5 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-123281/1000000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (162033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((162033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨149, true, (38821/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((38821/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (69033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((69033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (123281/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((123281/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(552429/1000000)), ((447571/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((261571/1000000),(73941/100000)), ((31/251),(252777/500000)), ((208657/1000000),(73941/100000)), ((258709/500000),(220/251)), ((631517/1000000),1), ((31/251),(31657/55000)), ((31/251),(55341/100000)), ((367493/500000),1)]

def cutGroup0 : List Cut := [⟨0,1,false,(552429/1000000)⟩, ⟨0,2,true,(447571/1000000)⟩, ⟨1,13,true,(88827/125000)⟩, ⟨2,10,true,(631517/1000000)⟩, ⟨3,13,true,(367493/500000)⟩, ⟨4,6,true,(261571/1000000)⟩, ⟨5,8,true,(208657/1000000)⟩, ⟨6,7,false,(252777/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmppmm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  exact coordinate_bounds p hbox hs hstate54


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmppmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmm
