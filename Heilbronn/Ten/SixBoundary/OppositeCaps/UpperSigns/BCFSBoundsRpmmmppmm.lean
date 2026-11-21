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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-107381655899/3451250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((127014951606953/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((9464811469421/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((11042493100137/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  let tb12 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: tb4
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩]) ht4 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (6,2,1) false) :: tb12
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (553493/1000000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 5 1 true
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (553493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((553493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52706729033/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 2 8 true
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(1,[46, 258]), (-1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.1
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.2
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 65, 75, 71, 17], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [72, 40, 70, 43, 16], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 2, [40, 34, 39, 38, 5], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 3, [75, 31, 71, 42, 10], ⟨48, true, (93757/1000000)⟩⟩, ⟨.polynomial 4, [75, 50, 67, 60, 21], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [4, 28, 63, 43, 8], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [58, 63, 53, 2, 56, 68, 22], ⟨456, true, (26327/250000)⟩⟩, ⟨.polynomial 7, [74, 2, 33, 78, 67, 49, 13], ⟨47, true, (20131/200000)⟩⟩]
def state0 : List Endpoint := [⟨47, true, (20131/200000)⟩, ⟨456, true, (26327/250000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨48, true, (93757/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 6, 65, 46, 67, 5, 22], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 9, [85, 35, 55, 76, 72, 60, 10], ⟨27, true, (128681/1000000)⟩⟩, ⟨.polynomial 10, [7, 68, 74, 44, 80, 33, 24], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 11, [1, 74, 57], ⟨25, true, (314681/1000000)⟩⟩, ⟨.polynomial 12, [4, 75, 41], ⟨45, true, (57331/200000)⟩⟩, ⟨.polynomial 13, [68, 60, 10], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 14, [64, 61, 7], ⟨245, true, (72827/250000)⟩⟩, ⟨.polynomial 15, [10, 46, 35], ⟨359, true, (317143/1000000)⟩⟩]
def state1 : List Endpoint := [⟨359, true, (317143/1000000)⟩, ⟨245, true, (72827/250000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (57331/200000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨169, true, (7037/62500)⟩, ⟨27, true, (128681/1000000)⟩, ⟨168, true, (50033/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 48, 5], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 17, [3, 27], ⟨234, true, (51617/500000)⟩⟩, ⟨.polynomial 18, [2, 20], ⟨589, true, (51617/500000)⟩⟩, ⟨.polynomial 19, [13], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 20, [50], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 21, [59], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [40, 72, 88, 96, 39, 34], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [41, 73, 89, 97, 92, 76, 62], ⟨368, true, (118069/1000000)⟩⟩]
def state2 : List Endpoint := [⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨589, true, (51617/500000)⟩, ⟨234, true, (51617/500000)⟩, ⟨139, true, (9331/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [41, 70, 87, 14, 42, 34], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [42, 71, 88, 15, 96, 11], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [43, 72, 89, 16, 22, 74, 54], ⟨478, true, (46551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [43, 70, 84, 101, 14, 12, 55], ⟨456, true, (156331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [44, 71, 85, 102, 20, 77, 1], ⟨467, true, (62179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 26, 93, 99, 87, 12, 52], ⟨169, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 6, 87, 100, 90, 65, 49], ⟨167, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [42, 28, 78, 86, 106, 11, 25], ⟨16, true, (12083/125000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (12083/125000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (62179/500000)⟩, ⟨456, true, (156331/1000000)⟩, ⟨478, true, (46551/500000)⟩, ⟨357, true, (34071/250000)⟩, ⟨247, false, (597/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨16, true, (12083/125000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (62179/500000)⟩, ⟨456, true, (156331/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨589, true, (51617/500000)⟩, ⟨234, true, (51617/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨45, true, (57331/200000)⟩, ⟨25, true, (314681/1000000)⟩, ⟨168, true, (50033/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 23, 26, 30, 32, 33, 35, 36, 37, 38, 40, 41, 43, 44, 45, 46, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 85, 86, 87, 89, 90, 95, 96, 98, 102, 103, 105, 107, 109] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [25, 40, 49, 5, 74, 16, 73], ⟨27, true, (40891/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [25, 36, 47, 6, 12, 19, 67], ⟨17, true, (12083/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [25, 19, 9, 52, 76, 75, 74], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [25, 5, 50, 53, 54, 17], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [26, 6, 51, 54, 29, 42], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [27, 7, 52, 55, 24, 44, 17], ⟨568, true, (130303/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 46, 47, 50, 75, 74, 6], ⟨67, true, (24729/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 8, 44, 47, 62, 61, 60], ⟨347, true, (37021/250000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (37021/250000)⟩, ⟨67, true, (24729/200000)⟩, ⟨568, true, (130303/1000000)⟩, ⟨156, false, (627687/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨17, true, (12083/125000)⟩, ⟨27, true, (40891/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [79, 37], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 23, [80, 39], ⟨58, true, (24029/62500)⟩⟩, ⟨.polynomial 24, [9, 77, 69], ⟨25, true, (87391/250000)⟩⟩, ⟨.polynomial 25, [81, 76, 18], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 26, [79, 5, 49], ⟨56, true, (61929/200000)⟩⟩, ⟨.polynomial 27, [77, 73, 9], ⟨235, true, (80571/250000)⟩⟩, ⟨.polynomial 28, [75, 74, 18], ⟨245, true, (342331/1000000)⟩⟩, ⟨.polynomial 29, [76, 72, 18], ⟨247, true, (155179/500000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (155179/500000)⟩, ⟨245, true, (342331/1000000)⟩, ⟨235, true, (80571/250000)⟩, ⟨56, true, (61929/200000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (87391/250000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [76, 72, 10], ⟨258, true, (316303/1000000)⟩⟩, ⟨.polynomial 31, [22, 63, 52], ⟨359, true, (80571/250000)⟩⟩, ⟨.polynomial 32, [68, 66, 19], ⟨137, true, (309053/1000000)⟩⟩, ⟨.polynomial 33, [69, 26, 36], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 34, [70, 67, 22], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 0, [95, 39, 94, 92, 54], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 35, [96, 73, 0, 8, 53], ⟨123, true, (56687/500000)⟩⟩, ⟨.polynomial 36, [78, 3, 75, 74, 33], ⟨358, true, (71407/500000)⟩⟩]
def state6 : List Endpoint := [⟨358, true, (71407/500000)⟩, ⟨123, true, (56687/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨137, true, (309053/1000000)⟩, ⟨359, true, (80571/250000)⟩, ⟨258, true, (316303/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 2, [75, 71, 6, 74, 46], ⟨356, true, (136977/1000000)⟩⟩, ⟨.polynomial 3, [16, 68, 40, 77, 34], ⟨48, true, (92633/500000)⟩⟩, ⟨.polynomial 37, [39, 69, 11, 78, 35], ⟨248, true, (16927/125000)⟩⟩, ⟨.polynomial 38, [81, 70, 79, 72, 36], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 4, [99, 87, 95, 14, 61], ⟨357, true, (136977/1000000)⟩⟩, ⟨.polynomial 39, [96, 12, 19, 88, 62], ⟨578, true, (94451/1000000)⟩⟩, ⟨.polynomial 40, [81, 73, 6, 75, 50], ⟨345, true, (124369/1000000)⟩⟩, ⟨.polynomial 41, [7, 73, 13, 74, 40], ⟨589, true, (141353/1000000)⟩⟩]
def state7 : List Endpoint := [⟨589, true, (141353/1000000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨578, true, (94451/1000000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (16927/125000)⟩, ⟨48, true, (92633/500000)⟩, ⟨356, true, (136977/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨589, true, (141353/1000000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨578, true, (94451/1000000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (16927/125000)⟩, ⟨48, true, (92633/500000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (71407/500000)⟩, ⟨123, true, (56687/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨137, true, (309053/1000000)⟩, ⟨247, true, (155179/500000)⟩, ⟨245, true, (342331/1000000)⟩, ⟨56, true, (61929/200000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (87391/250000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (37021/250000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨17, true, (12083/125000)⟩, ⟨27, true, (40891/250000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 19, 20, 21, 22, 23, 24, 29, 30, 31, 38, 39, 40, 41, 42, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 105, 106] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [10, 45, 67, 55, 30], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 42, [10, 69, 13, 18, 65, 0, 39], ⟨127, true, (169697/1000000)⟩⟩, ⟨.polynomial 43, [16, 68, 50, 23, 7, 17, 36], ⟨46, true, (1013/10000)⟩⟩, ⟨.polynomial 44, [18, 8, 69, 17, 21, 65, 44], ⟨568, true, (19841/125000)⟩⟩, ⟨.polynomial 45, [52, 69, 12, 66, 60, 65, 31], ⟨268, true, (99933/1000000)⟩⟩, ⟨.polynomial 46, [66, 16, 48, 14, 64, 59, 38], ⟨269, true, (51119/500000)⟩⟩, ⟨.polynomial 47, [76, 53, 5, 26, 16, 55, 39], ⟨47, true, (103367/1000000)⟩⟩, ⟨.polynomial 48, [55, 19, 15, 54, 63, 53, 34], ⟨178, true, (41399/250000)⟩⟩]
def state8 : List Endpoint := [⟨178, true, (41399/250000)⟩, ⟨47, true, (103367/1000000)⟩, ⟨269, true, (51119/500000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨568, true, (19841/125000)⟩, ⟨46, true, (1013/10000)⟩, ⟨127, true, (169697/1000000)⟩, ⟨15, true, (21621/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [63, 74, 7, 33, 18, 4, 46], ⟨168, true, (10777/100000)⟩⟩, ⟨.polynomial 50, [30, 75, 4], ⟨28, true, (155501/500000)⟩⟩, ⟨.polynomial 12, [3, 78, 59], ⟨45, true, (289367/1000000)⟩⟩, ⟨.polynomial 13, [76, 72, 18], ⟨235, true, (322977/1000000)⟩⟩, ⟨.polynomial 51, [77, 6, 64], ⟨239, true, (144119/500000)⟩⟩, ⟨.polynomial 52, [74, 8, 9], ⟨258, true, (351661/1000000)⟩⟩, ⟨.polynomial 15, [17, 65, 56], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 53, [61, 17, 7], ⟨158, true, (353047/1000000)⟩⟩]
def state9 : List Endpoint := [⟨158, true, (353047/1000000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨258, true, (351661/1000000)⟩, ⟨239, true, (144119/500000)⟩, ⟨235, true, (322977/1000000)⟩, ⟨45, true, (289367/1000000)⟩, ⟨28, true, (155501/500000)⟩, ⟨168, true, (10777/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [59, 42], ⟨59, true, (116181/1000000)⟩⟩, ⟨.polynomial 55, [81, 41], ⟨234, true, (116181/1000000)⟩⟩, ⟨.polynomial 56, [0], ⟨123, true, (116181/1000000)⟩⟩, ⟨.polynomial 19, [18], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 21, [21], ⟨135, false, (875631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 83, 18, 42, 37, 84, 77], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 82, 90, 45, 92, 10], ⟨357, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [63, 83, 91, 46, 3, 4, 2], ⟨137, false, (304681/500000)⟩⟩]
def state10 : List Endpoint := [⟨137, false, (304681/500000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨234, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [64, 84, 92, 47, 30, 29, 72], ⟨478, true, (6947/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [65, 85, 93, 48, 43, 11], ⟨578, true, (6201/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 21, 92, 47, 15, 40, 74], ⟨456, true, (167379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 22, 93, 48, 20, 40, 2], ⟨467, true, (17301/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 35, 43, 97, 95, 39, 73], ⟨169, true, (45457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 7, 95, 98, 51, 41, 21], ⟨167, true, (71059/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [66, 37, 91, 95, 101, 10, 29], ⟨16, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 77, 29, 91, 13, 32, 88], ⟨347, true, (152081/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (152081/1000000)⟩, ⟨16, true, (96731/1000000)⟩, ⟨167, true, (71059/500000)⟩, ⟨169, true, (45457/250000)⟩, ⟨467, true, (17301/125000)⟩, ⟨456, true, (167379/1000000)⟩, ⟨578, true, (6201/62500)⟩, ⟨478, true, (6947/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨347, true, (152081/1000000)⟩, ⟨16, true, (96731/1000000)⟩, ⟨167, true, (71059/500000)⟩, ⟨169, true, (45457/250000)⟩, ⟨467, true, (17301/125000)⟩, ⟨456, true, (167379/1000000)⟩, ⟨578, true, (6201/62500)⟩, ⟨137, false, (304681/500000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨158, true, (353047/1000000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨239, true, (144119/500000)⟩, ⟨45, true, (289367/1000000)⟩, ⟨28, true, (155501/500000)⟩, ⟨168, true, (10777/100000)⟩, ⟨178, true, (41399/250000)⟩, ⟨15, true, (21621/200000)⟩, ⟨589, true, (141353/1000000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨358, true, (71407/500000)⟩, ⟨137, true, (309053/1000000)⟩, ⟨56, true, (61929/200000)⟩, ⟨25, true, (87391/250000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 24, 31, 32, 33, 36, 40, 44, 47, 49, 50, 51, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 48, 26, 8, 72, 28, 71], ⟨27, true, (183553/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [11, 49, 27, 9, 59, 51, 25], ⟨478, true, (111907/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [38, 46, 55, 10, 13, 23, 69], ⟨17, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 5, 58, 59, 61, 27, 1], ⟨468, true, (114319/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [39, 23, 13, 60, 76, 75, 22], ⟨26, true, (61191/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [39, 8, 59, 61, 62, 20], ⟨356, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [40, 9, 60, 62, 16, 53], ⟨156, false, (627057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [41, 10, 61, 63, 32, 21, 29], ⟨568, true, (17027/100000)⟩⟩]
def state12 : List Endpoint := [⟨568, true, (17027/100000)⟩, ⟨156, false, (627057/1000000)⟩, ⟨356, true, (13707/100000)⟩, ⟨26, true, (61191/500000)⟩, ⟨468, true, (114319/1000000)⟩, ⟨17, true, (96731/1000000)⟩, ⟨478, true, (111907/1000000)⟩, ⟨27, true, (183553/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [1, 10, 54, 56, 58, 32, 4], ⟨478, true, (4563/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [42, 29, 15, 57, 36, 10, 75], ⟨67, true, (17023/125000)⟩⟩, ⟨.polynomial 24, [9, 78, 70], ⟨25, true, (369553/1000000)⟩⟩, ⟨.polynomial 25, [80, 77, 20], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 26, [80, 2, 58], ⟨56, true, (40273/125000)⟩⟩, ⟨.polynomial 27, [78, 74, 7], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 28, [76, 75, 19], ⟨245, true, (353379/1000000)⟩⟩, ⟨.polynomial 29, [77, 74, 19], ⟨247, true, (40551/125000)⟩⟩]
def state13 : List Endpoint := [⟨247, true, (40551/125000)⟩, ⟨245, true, (353379/1000000)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (40273/125000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (369553/1000000)⟩, ⟨67, true, (17023/125000)⟩, ⟨478, true, (4563/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 31, [24, 69, 60], ⟨359, true, (32307/100000)⟩⟩, ⟨.polynomial 32, [73, 72, 19], ⟨137, true, (164059/500000)⟩⟩, ⟨.polynomial 33, [74, 27, 37], ⟨138, true, (161109/500000)⟩⟩, ⟨.polynomial 34, [75, 73, 22], ⟨139, true, (91957/250000)⟩⟩, ⟨.polynomial 0, [92, 41, 91, 90, 62], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 36, [44, 2, 79, 78, 53], ⟨358, true, (72549/500000)⟩⟩, ⟨.polynomial 2, [79, 76, 5, 78, 56], ⟨356, true, (137083/1000000)⟩⟩, ⟨.polynomial 3, [53, 73, 40, 81, 54], ⟨48, true, (186091/1000000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (186091/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨358, true, (72549/500000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨139, true, (91957/250000)⟩, ⟨138, true, (161109/500000)⟩, ⟨137, true, (164059/500000)⟩, ⟨359, true, (32307/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 4, [94, 84, 92, 10, 66], ⟨357, true, (137083/1000000)⟩⟩, ⟨.polynomial 40, [82, 75, 3, 77, 58], ⟨345, true, (15641/125000)⟩⟩, ⟨.polynomial 5, [5, 73, 93, 83, 60], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 57, [91, 40, 80, 16, 43, 95, 67], ⟨279, true, (13347/125000)⟩⟩, ⟨.polynomial 58, [24, 17, 94, 13, 4, 89, 65], ⟨46, true, (110467/1000000)⟩⟩, ⟨.polynomial 45, [79, 94, 7, 91, 87, 90, 60], ⟨268, true, (100627/1000000)⟩⟩, ⟨.polynomial 47, [100, 79, 3, 30, 9, 81, 40], ⟨47, true, (3249/31250)⟩⟩, ⟨.polynomial 48, [81, 13, 9, 80, 89, 79, 62], ⟨178, true, (34417/200000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (34417/200000)⟩, ⟨47, true, (3249/31250)⟩, ⟨268, true, (100627/1000000)⟩, ⟨46, true, (110467/1000000)⟩, ⟨279, true, (13347/125000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (15641/125000)⟩, ⟨357, true, (137083/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨178, true, (34417/200000)⟩, ⟨47, true, (3249/31250)⟩, ⟨268, true, (100627/1000000)⟩, ⟨46, true, (110467/1000000)⟩, ⟨279, true, (13347/125000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (15641/125000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨139, true, (91957/250000)⟩, ⟨137, true, (164059/500000)⟩, ⟨247, true, (40551/125000)⟩, ⟨245, true, (353379/1000000)⟩, ⟨56, true, (40273/125000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (369553/1000000)⟩, ⟨478, true, (4563/40000)⟩, ⟨568, true, (17027/100000)⟩, ⟨26, true, (61191/500000)⟩, ⟨468, true, (114319/1000000)⟩, ⟨17, true, (96731/1000000)⟩, ⟨27, true, (183553/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 17, 19, 20, 21, 23, 24, 27, 28, 29, 31, 41, 44, 45, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [55, 64, 5, 23, 9, 18, 38], ⟨168, true, (109617/1000000)⟩⟩, ⟨.polynomial 59, [7, 0, 51, 24, 56, 21, 31], ⟨568, true, (176057/1000000)⟩⟩, ⟨.polynomial 50, [21, 66, 4], ⟨28, true, (316009/1000000)⟩⟩, ⟨.polynomial 12, [4, 69, 52], ⟨45, true, (18123/62500)⟩⟩, ⟨.polynomial 13, [67, 63, 12], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 52, [64, 7, 3], ⟨258, true, (92421/250000)⟩⟩, ⟨.polynomial 60, [64, 10, 48], ⟨259, true, (36597/125000)⟩⟩, ⟨.polynomial 15, [14, 58, 49], ⟨359, true, (323083/1000000)⟩⟩]
def state16 : List Endpoint := [⟨359, true, (323083/1000000)⟩, ⟨259, true, (36597/125000)⟩, ⟨258, true, (92421/250000)⟩, ⟨235, true, (323083/1000000)⟩, ⟨45, true, (18123/62500)⟩, ⟨28, true, (316009/1000000)⟩, ⟨568, true, (176057/1000000)⟩, ⟨168, true, (109617/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 61, [20, 49], ⟨47, true, (105599/1000000)⟩⟩, ⟨.polynomial 19, [14], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 21, [16], ⟨135, false, (109359/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 71, 14, 30, 26, 72, 67], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [52, 70, 78, 34, 80, 7], ⟨357, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [53, 71, 79, 35, 3, 37, 2], ⟨137, false, (608807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [54, 72, 80, 36, 41, 8], ⟨578, true, (50823/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [54, 17, 79, 34, 11, 28, 63], ⟨456, true, (84753/500000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (84753/500000)⟩, ⟨578, true, (50823/500000)⟩, ⟨137, false, (608807/1000000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (109359/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨47, true, (105599/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 18, 80, 35, 7, 28, 33], ⟨467, true, (28551/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 25, 31, 84, 82, 27, 62], ⟨169, true, (97011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [55, 6, 82, 85, 39, 29, 18], ⟨167, true, (36573/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [55, 27, 78, 82, 88, 9, 24], ⟨16, true, (24183/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [9, 66, 31, 7, 90, 36, 89], ⟨27, true, (2459/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [55, 63, 72, 8, 11, 26, 86], ⟨17, true, (24183/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 3, 75, 76, 78, 48, 39], ⟨468, true, (114669/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [56, 22, 11, 77, 93, 92, 20], ⟨26, true, (123057/1000000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (123057/1000000)⟩, ⟨468, true, (114669/1000000)⟩, ⟨17, true, (24183/250000)⟩, ⟨27, true, (2459/12500)⟩, ⟨16, true, (24183/250000)⟩, ⟨167, true, (36573/250000)⟩, ⟨169, true, (97011/500000)⟩, ⟨467, true, (28551/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 6, 76, 78, 79, 16], ⟨356, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [57, 7, 77, 79, 14, 70], ⟨156, false, (626503/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [0, 7, 70, 72, 74, 52, 3], ⟨478, true, (57073/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 27, 12, 73, 41, 7, 91], ⟨67, true, (3511/25000)⟩⟩, ⟨.polynomial 24, [7, 94, 86], ⟨25, true, (1196/3125)⟩⟩, ⟨.polynomial 25, [96, 93, 17], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 62, [21, 96, 79], ⟨45, true, (291599/1000000)⟩⟩, ⟨.polynomial 26, [97, 3, 75], ⟨56, true, (8161/25000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (8161/25000)⟩, ⟨45, true, (291599/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨25, true, (1196/3125)⟩, ⟨67, true, (3511/25000)⟩, ⟨478, true, (57073/500000)⟩, ⟨156, false, (626503/1000000)⟩, ⟨356, true, (27417/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨56, true, (8161/25000)⟩, ⟨45, true, (291599/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨25, true, (1196/3125)⟩, ⟨478, true, (57073/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨26, true, (123057/1000000)⟩, ⟨468, true, (114669/1000000)⟩, ⟨17, true, (24183/250000)⟩, ⟨27, true, (2459/12500)⟩, ⟨16, true, (24183/250000)⟩, ⟨167, true, (36573/250000)⟩, ⟨169, true, (97011/500000)⟩, ⟨467, true, (28551/200000)⟩, ⟨456, true, (84753/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (109359/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨259, true, (36597/125000)⟩, ⟨568, true, (176057/1000000)⟩, ⟨168, true, (109617/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (15641/125000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 25, 30, 31, 37, 38, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 27, [60, 56, 5], ⟨235, true, (64617/200000)⟩⟩, ⟨.polynomial 28, [58, 57, 15], ⟨245, true, (177753/500000)⟩⟩, ⟨.polynomial 29, [59, 56, 15], ⟨247, true, (65751/200000)⟩⟩, ⟨.polynomial 31, [18, 51, 42], ⟨359, true, (64617/200000)⟩⟩, ⟨.polynomial 32, [55, 54, 15], ⟨137, true, (83073/250000)⟩⟩, ⟨.polynomial 33, [56, 21, 26], ⟨138, true, (8113/25000)⟩⟩, ⟨.polynomial 34, [57, 55, 18], ⟨139, true, (190011/500000)⟩⟩, ⟨.polynomial 63, [50, 48, 18], ⟨156, true, (83073/250000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (83073/250000)⟩, ⟨139, true, (190011/500000)⟩, ⟨138, true, (8113/25000)⟩, ⟨137, true, (83073/250000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (65751/200000)⟩, ⟨245, true, (177753/500000)⟩, ⟨235, true, (64617/200000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 36, [31, 2, 61, 60, 38], ⟨358, true, (145837/1000000)⟩⟩, ⟨.polynomial 3, [37, 54, 10, 62, 38], ⟨48, true, (186769/1000000)⟩⟩, ⟨.polynomial 40, [62, 55, 1, 57, 41], ⟨345, true, (62687/500000)⟩⟩, ⟨.polynomial 58, [18, 14, 72, 9, 1, 67, 44], ⟨46, true, (112739/1000000)⟩⟩, ⟨.polynomial 45, [57, 72, 3, 69, 65, 68, 41], ⟨268, true, (25213/250000)⟩⟩, ⟨.polynomial 46, [69, 6, 53, 37, 32, 64, 30], ⟨269, true, (108569/1000000)⟩⟩, ⟨.polynomial 48, [59, 9, 5, 58, 67, 57, 43], ⟨178, true, (86789/500000)⟩⟩, ⟨.polynomial 49, [67, 76, 37, 31, 33, 35, 50], ⟨168, true, (27597/250000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (27597/250000)⟩, ⟨178, true, (86789/500000)⟩, ⟨269, true, (108569/1000000)⟩, ⟨268, true, (25213/250000)⟩, ⟨46, true, (112739/1000000)⟩, ⟨345, true, (62687/500000)⟩, ⟨48, true, (186769/1000000)⟩, ⟨358, true, (145837/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 59, [5, 0, 63, 32, 68, 23, 46], ⟨568, true, (88371/500000)⟩⟩, ⟨.polynomial 51, [77, 3, 66], ⟨239, true, (294569/1000000)⟩⟩, ⟨.polynomial 52, [74, 5, 1], ⟨258, true, (185297/500000)⟩⟩, ⟨.polynomial 61, [16, 57], ⟨47, true, (53507/500000)⟩⟩, ⟨.polynomial 21, [9], ⟨135, false, (437313/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 78, 9, 27, 23, 79, 74], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 77, 85, 31, 40, 46, 1], ⟨137, false, (608627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [60, 78, 86, 32, 50, 4], ⟨578, true, (12721/125000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (12721/125000)⟩, ⟨137, false, (608627/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (437313/500000)⟩, ⟨47, true, (53507/500000)⟩, ⟨258, true, (185297/500000)⟩, ⟨239, true, (294569/1000000)⟩, ⟨568, true, (88371/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 11, 85, 30, 25, 22, 69], ⟨456, true, (42553/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 12, 86, 31, 5, 22, 29], ⟨467, true, (72183/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 31, 26, 90, 88, 19, 68], ⟨169, true, (99949/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [61, 5, 88, 91, 35, 22, 12], ⟨167, true, (147209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [7, 20, 79, 33, 95, 31, 94], ⟨26, true, (61903/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [8, 72, 24, 44, 96, 32, 95], ⟨27, true, (203071/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 2, 80, 81, 83, 56, 34], ⟨468, true, (114687/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [63, 4, 80, 82, 10, 73], ⟨156, false, (626323/1000000)⟩⟩]
def state23 : List Endpoint := [⟨156, false, (626323/1000000)⟩, ⟨468, true, (114687/1000000)⟩, ⟨27, true, (203071/1000000)⟩, ⟨26, true, (61903/500000)⟩, ⟨167, true, (147209/1000000)⟩, ⟨169, true, (99949/500000)⟩, ⟨467, true, (72183/500000)⟩, ⟨456, true, (42553/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨156, false, (626323/1000000)⟩, ⟨468, true, (114687/1000000)⟩, ⟨27, true, (203071/1000000)⟩, ⟨26, true, (61903/500000)⟩, ⟨167, true, (147209/1000000)⟩, ⟨169, true, (99949/500000)⟩, ⟨467, true, (72183/500000)⟩, ⟨456, true, (42553/250000)⟩, ⟨578, true, (12721/125000)⟩, ⟨368, true, (24393/200000)⟩, ⟨47, true, (53507/500000)⟩, ⟨239, true, (294569/1000000)⟩, ⟨568, true, (88371/500000)⟩, ⟨168, true, (27597/250000)⟩, ⟨178, true, (86789/500000)⟩, ⟨345, true, (62687/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨235, true, (64617/200000)⟩, ⟨56, true, (8161/25000)⟩, ⟨356, true, (27417/200000)⟩, ⟨17, true, (24183/250000)⟩, ⟨16, true, (24183/250000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 21, 28, 31, 32, 37, 40, 42, 47, 50, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [0, 4, 41, 43, 45, 27, 1], ⟨478, true, (57077/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [33, 15, 9, 44, 19, 22, 62], ⟨67, true, (141729/1000000)⟩⟩, ⟨.polynomial 24, [4, 65, 57], ⟨25, true, (389071/1000000)⟩⟩, ⟨.polynomial 25, [67, 64, 12], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 62, [14, 67, 50], ⟨45, true, (146507/500000)⟩⟩, ⟨.polynomial 26, [68, 3, 46], ⟨56, true, (327729/1000000)⟩⟩, ⟨.polynomial 28, [63, 62, 13], ⟨245, true, (89053/250000)⟩⟩, ⟨.polynomial 29, [64, 61, 13], ⟨247, true, (165183/500000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (165183/500000)⟩, ⟨245, true, (89053/250000)⟩, ⟨56, true, (327729/1000000)⟩, ⟨45, true, (146507/500000)⟩, ⟨38, true, (61593/200000)⟩, ⟨25, true, (389071/1000000)⟩, ⟨67, true, (141729/1000000)⟩, ⟨478, true, (57077/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [59, 58, 12], ⟨137, true, (333209/1000000)⟩⟩, ⟨.polynomial 33, [60, 18, 22], ⟨138, true, (325353/1000000)⟩⟩, ⟨.polynomial 34, [61, 59, 15], ⟨139, true, (192949/500000)⟩⟩, ⟨.polynomial 63, [54, 52, 15], ⟨156, true, (333209/1000000)⟩⟩, ⟨.polynomial 36, [27, 2, 65, 64, 43], ⟨358, true, (36523/250000)⟩⟩, ⟨.polynomial 3, [42, 58, 8, 66, 43], ⟨48, true, (187199/1000000)⟩⟩, ⟨.polynomial 40, [66, 59, 1, 61, 46], ⟨345, true, (125459/1000000)⟩⟩, ⟨.polynomial 57, [74, 41, 63, 12, 26, 78, 50], ⟨279, true, (109519/1000000)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (109519/1000000)⟩, ⟨345, true, (125459/1000000)⟩, ⟨48, true, (187199/1000000)⟩, ⟨358, true, (36523/250000)⟩, ⟨156, true, (333209/1000000)⟩, ⟨139, true, (192949/500000)⟩, ⟨138, true, (325353/1000000)⟩, ⟨137, true, (333209/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [17, 13, 77, 9, 2, 72, 49], ⟨46, true, (7109/62500)⟩⟩, ⟨.polynomial 45, [62, 77, 4, 74, 70, 73, 47], ⟨268, true, (100929/1000000)⟩⟩, ⟨.polynomial 48, [63, 9, 5, 62, 71, 61, 48], ⟨178, true, (86967/500000)⟩⟩, ⟨.polynomial 49, [71, 80, 43, 28, 42, 31, 54], ⟨168, true, (1381/12500)⟩⟩, ⟨.polynomial 59, [5, 0, 67, 29, 72, 21, 51], ⟨568, true, (44203/250000)⟩⟩, ⟨.polynomial 52, [77, 3, 0], ⟨258, true, (370741/1000000)⟩⟩, ⟨.polynomial 60, [77, 6, 61], ⟨259, true, (295519/1000000)⟩⟩, ⟨.polynomial 61, [15, 61], ⟨47, true, (53769/500000)⟩⟩]
def state26 : List Endpoint := [⟨47, true, (53769/500000)⟩, ⟨259, true, (295519/1000000)⟩, ⟨258, true, (370741/1000000)⟩, ⟨568, true, (44203/250000)⟩, ⟨168, true, (1381/12500)⟩, ⟨178, true, (86967/500000)⟩, ⟨268, true, (100929/1000000)⟩, ⟨46, true, (7109/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [9], ⟨135, false, (874541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 82, 8, 28, 21, 83, 78], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [63, 81, 89, 28, 49, 51, 1], ⟨137, false, (121713/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [64, 82, 90, 29, 55, 5], ⟨578, true, (25447/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 10, 89, 31, 23, 21, 73], ⟨456, true, (170601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 48, 23, 93, 91, 18, 71], ⟨169, true, (202517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 4, 91, 94, 50, 21, 11], ⟨167, true, (73707/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [6, 19, 82, 50, 98, 28, 97], ⟨26, true, (31121/250000)⟩⟩]
def state27 : List Endpoint := [⟨26, true, (31121/250000)⟩, ⟨167, true, (73707/500000)⟩, ⟨169, true, (202517/1000000)⟩, ⟨456, true, (170601/1000000)⟩, ⟨578, true, (25447/250000)⟩, ⟨137, false, (121713/200000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (874541/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨26, true, (31121/250000)⟩, ⟨167, true, (73707/500000)⟩, ⟨169, true, (202517/1000000)⟩, ⟨456, true, (170601/1000000)⟩, ⟨578, true, (25447/250000)⟩, ⟨137, false, (121713/200000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (874541/1000000)⟩, ⟨47, true, (53769/500000)⟩, ⟨259, true, (295519/1000000)⟩, ⟨568, true, (44203/250000)⟩, ⟨168, true, (1381/12500)⟩, ⟨178, true, (86967/500000)⟩, ⟨345, true, (125459/1000000)⟩, ⟨137, true, (333209/1000000)⟩, ⟨56, true, (327729/1000000)⟩, ⟨25, true, (389071/1000000)⟩, ⟨478, true, (57077/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨235, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨17, true, (24183/250000)⟩, ⟨16, true, (24183/250000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 23, 26, 29, 31, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [7, 43, 14, 23, 66, 16, 65], ⟨27, true, (102903/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 2, 51, 52, 54, 29, 18], ⟨468, true, (11469/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [35, 14, 6, 45, 17, 24, 62], ⟨67, true, (28419/200000)⟩⟩, ⟨.polynomial 24, [2, 65, 57], ⟨25, true, (195903/500000)⟩⟩, ⟨.polynomial 25, [67, 64, 10], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 62, [13, 67, 51], ⟨45, true, (146769/500000)⟩⟩, ⟨.polynomial 26, [68, 3, 47], ⟨56, true, (65619/200000)⟩⟩, ⟨.polynomial 28, [63, 62, 10], ⟨245, true, (356601/1000000)⟩⟩]
def state28 : List Endpoint := [⟨245, true, (356601/1000000)⟩, ⟨56, true, (65619/200000)⟩, ⟨45, true, (146769/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨25, true, (195903/500000)⟩, ⟨67, true, (28419/200000)⟩, ⟨468, true, (11469/100000)⟩, ⟨27, true, (102903/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [59, 58, 9], ⟨137, true, (166707/500000)⟩⟩, ⟨.polynomial 33, [60, 15, 20], ⟨138, true, (325453/1000000)⟩⟩, ⟨.polynomial 34, [61, 59, 12], ⟨139, true, (388517/1000000)⟩⟩, ⟨.polynomial 36, [24, 1, 64, 63, 43], ⟨358, true, (36537/250000)⟩⟩, ⟨.polynomial 3, [42, 57, 6, 65, 43], ⟨48, true, (93679/500000)⟩⟩, ⟨.polynomial 40, [65, 58, 1, 60, 46], ⟨345, true, (125477/1000000)⟩⟩, ⟨.polynomial 58, [12, 10, 74, 6, 1, 69, 48], ⟨46, true, (114181/1000000)⟩⟩, ⟨.polynomial 45, [60, 74, 3, 71, 68, 70, 46], ⟨268, true, (50473/500000)⟩⟩]
def state29 : List Endpoint := [⟨268, true, (50473/500000)⟩, ⟨46, true, (114181/1000000)⟩, ⟨345, true, (125477/1000000)⟩, ⟨48, true, (93679/500000)⟩, ⟨358, true, (36537/250000)⟩, ⟨139, true, (388517/1000000)⟩, ⟨138, true, (325453/1000000)⟩, ⟨137, true, (166707/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [71, 5, 56, 42, 25, 67, 23], ⟨269, true, (21961/200000)⟩⟩, ⟨.polynomial 48, [62, 8, 5, 61, 70, 60, 48], ⟨178, true, (174013/1000000)⟩⟩, ⟨.polynomial 49, [70, 78, 43, 24, 42, 28, 54], ⟨168, true, (110489/1000000)⟩⟩, ⟨.polynomial 59, [5, 0, 66, 25, 71, 17, 51], ⟨568, true, (88411/500000)⟩⟩, ⟨.polynomial 51, [79, 3, 69], ⟨239, true, (59161/200000)⟩⟩, ⟨.polynomial 52, [76, 5, 1], ⟨258, true, (23173/62500)⟩⟩, ⟨.polynomial 21, [8], ⟨135, false, (874523/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [61, 79, 8, 23, 18, 80, 76], ⟨368, true, (60987/500000)⟩⟩]
def state30 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨135, false, (874523/1000000)⟩, ⟨258, true, (23173/62500)⟩, ⟨239, true, (59161/200000)⟩, ⟨568, true, (88411/500000)⟩, ⟨168, true, (110489/1000000)⟩, ⟨178, true, (174013/1000000)⟩, ⟨269, true, (21961/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨368, true, (60987/500000)⟩, ⟨135, false, (874523/1000000)⟩, ⟨258, true, (23173/62500)⟩, ⟨239, true, (59161/200000)⟩, ⟨568, true, (88411/500000)⟩, ⟨168, true, (110489/1000000)⟩, ⟨178, true, (174013/1000000)⟩, ⟨345, true, (125477/1000000)⟩, ⟨139, true, (388517/1000000)⟩, ⟨137, true, (166707/500000)⟩, ⟨56, true, (65619/200000)⟩, ⟨25, true, (195903/500000)⟩, ⟨27, true, (102903/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨235, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨17, true, (24183/250000)⟩, ⟨16, true, (24183/250000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨58, true, (24029/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 10, 13, 15, 17, 20, 23, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [29, 44, 50, 12, 23, 2], ⟨578, true, (3181/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [29, 16, 11, 52, 50, 9, 34], ⟨169, true, (203619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [29, 2, 50, 53, 18, 11, 8], ⟨167, true, (7373/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [4, 37, 12, 21, 57, 14, 56], ⟨27, true, (5173/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [30, 10, 3, 38, 14, 21, 52], ⟨67, true, (142193/1000000)⟩⟩, ⟨.polynomial 24, [1, 55, 49], ⟨25, true, (9823/25000)⟩⟩, ⟨.polynomial 26, [56, 1, 38], ⟨56, true, (328193/1000000)⟩⟩, ⟨.polynomial 32, [48, 47, 4], ⟨137, true, (16673/50000)⟩⟩]
def state31 : List Endpoint := [⟨137, true, (16673/50000)⟩, ⟨56, true, (328193/1000000)⟩, ⟨25, true, (9823/25000)⟩, ⟨67, true, (142193/1000000)⟩, ⟨27, true, (5173/25000)⟩, ⟨167, true, (7373/50000)⟩, ⟨169, true, (203619/1000000)⟩, ⟨578, true, (3181/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 33, [49, 8, 13], ⟨138, true, (325463/1000000)⟩⟩, ⟨.polynomial 34, [50, 48, 7], ⟨139, true, (389619/1000000)⟩⟩, ⟨.polynomial 36, [17, 1, 53, 52, 35], ⟨358, true, (73079/500000)⟩⟩, ⟨.polynomial 40, [53, 47, 0, 48, 37], ⟨345, true, (125481/1000000)⟩⟩, ⟨.polynomial 57, [58, 34, 50, 6, 15, 62, 40], ⟨279, true, (55029/500000)⟩⟩, ⟨.polynomial 48, [49, 5, 2, 48, 56, 47, 37], ⟨178, true, (17403/100000)⟩⟩, ⟨.polynomial 49, [56, 62, 34, 14, 33, 18, 42], ⟨168, true, (110491/1000000)⟩⟩, ⟨.polynomial 60, [59, 2, 45], ⟨259, true, (148029/500000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (148029/500000)⟩, ⟨168, true, (110491/1000000)⟩, ⟨178, true, (17403/100000)⟩, ⟨279, true, (55029/500000)⟩, ⟨345, true, (125481/1000000)⟩, ⟨358, true, (73079/500000)⟩, ⟨139, true, (389619/1000000)⟩, ⟨138, true, (325463/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [57, 16, 1], ⟨138, true, (65093/200000)⟩⟩, ⟨.polynomial 21, [5], ⟨135, false, (874519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [46, 33, 11, 69, 67, 8, 51], ⟨169, true, (40813/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [46, 19, 67, 70, 35, 11, 5], ⟨167, true, (14747/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [2, 54, 12, 38, 74, 14, 73], ⟨27, true, (207361/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 7, 20, 55, 14, 38, 69], ⟨67, true, (71109/500000)⟩⟩, ⟨.polynomial 24, [1, 72, 66], ⟨25, true, (393361/1000000)⟩⟩, ⟨.polynomial 26, [73, 1, 55], ⟨56, true, (164109/500000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (164109/500000)⟩, ⟨25, true, (393361/1000000)⟩, ⟨67, true, (71109/500000)⟩, ⟨27, true, (207361/1000000)⟩, ⟨167, true, (14747/100000)⟩, ⟨169, true, (40813/200000)⟩, ⟨135, false, (874519/1000000)⟩, ⟨138, true, (65093/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨56, true, (164109/500000)⟩, ⟨25, true, (393361/1000000)⟩, ⟨167, true, (14747/100000)⟩, ⟨169, true, (40813/200000)⟩, ⟨135, false, (874519/1000000)⟩, ⟨138, true, (65093/200000)⟩, ⟨259, true, (148029/500000)⟩, ⟨345, true, (125481/1000000)⟩, ⟨578, true, (3181/31250)⟩, ⟨359, true, (64617/200000)⟩, ⟨235, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨16, true, (24183/250000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 4, 5, 6, 7, 8, 12, 23, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 50, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [32, 31, 2], ⟨137, true, (33347/100000)⟩⟩, ⟨.polynomial 34, [33, 31, 4], ⟨139, true, (78013/200000)⟩⟩, ⟨.polynomial 36, [9, 7, 36, 35, 21], ⟨358, true, (1827/12500)⟩⟩, ⟨.polynomial 46, [39, 1, 26, 19, 9, 35, 7], ⟨269, true, (11003/100000)⟩⟩, ⟨.polynomial 48, [32, 3, 1, 31, 38, 30, 22], ⟨178, true, (87017/500000)⟩⟩, ⟨.polynomial 51, [43, 1, 35], ⟨239, true, (29603/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [27, 17, 6, 48, 46, 4, 31], ⟨169, true, (204241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 33, 6, 20, 52, 8, 51], ⟨27, true, (207533/1000000)⟩⟩]
def state34 : List Endpoint := [⟨27, true, (207533/1000000)⟩, ⟨169, true, (204241/1000000)⟩, ⟨239, true, (29603/100000)⟩, ⟨178, true, (87017/500000)⟩, ⟨269, true, (11003/100000)⟩, ⟨358, true, (1827/12500)⟩, ⟨139, true, (78013/200000)⟩, ⟨137, true, (33347/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [28, 3, 16, 34, 8, 20, 47], ⟨67, true, (8889/62500)⟩⟩, ⟨.polynomial 24, [1, 50, 44], ⟨25, true, (393533/1000000)⟩⟩, ⟨.polynomial 65, [52, 1, 41], ⟨37, true, (10257/31250)⟩⟩, ⟨.polynomial 26, [52, 2, 35], ⟨56, true, (10257/31250)⟩⟩, ⟨.polynomial 34, [44, 42, 5], ⟨139, true, (390241/1000000)⟩⟩, ⟨.polynomial 57, [50, 30, 42, 3, 7, 54, 34], ⟨279, true, (110147/1000000)⟩⟩, ⟨.polynomial 60, [49, 0, 36], ⟨259, true, (296147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [36, 26, 3, 57, 55, 2, 40], ⟨169, true, (51077/250000)⟩⟩]
def state35 : List Endpoint := [⟨169, true, (51077/250000)⟩, ⟨259, true, (296147/1000000)⟩, ⟨279, true, (110147/1000000)⟩, ⟨139, true, (390241/1000000)⟩, ⟨56, true, (10257/31250)⟩, ⟨37, true, (10257/31250)⟩, ⟨25, true, (393533/1000000)⟩, ⟨67, true, (8889/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨169, true, (51077/250000)⟩, ⟨259, true, (296147/1000000)⟩, ⟨139, true, (390241/1000000)⟩, ⟨37, true, (10257/31250)⟩, ⟨135, false, (874519/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨235, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨123, true, (116181/1000000)⟩, ⟨35, false, (220/251)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 5, 20, 25, 26, 27, 29, 30, 31, 32, 37, 38, 39, 41, 45, 46, 48, 50, 52, 55, 56, 57, 59] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [12, 8, 23, 3, 22, 2, 15], ⟨179, true, (62269/500000)⟩⟩, ⟨.polynomial 34, [19, 18, 1], ⟨139, true, (97577/250000)⟩⟩, ⟨.polynomial 46, [22, 0, 16, 13, 3, 20, 6], ⟨269, true, (55033/500000)⟩⟩, ⟨.polynomial 66, [27, 2, 13, 19, 12, 16, 7], ⟨79, true, (3807/31250)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (3807/31250)⟩, ⟨269, true, (55033/500000)⟩, ⟨139, true, (97577/250000)⟩, ⟨179, true, (62269/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[1]), ((-64617/200000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-64617/200000),[])]
def factor3 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-27417/200000),[])]
def factor4 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-27417/200000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-55033/500000),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-3807/31250),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨235, true, (64617/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((64617/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (64617/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((64617/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (27417/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((27417/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (27417/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((27417/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (55033/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((55033/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (3807/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((3807/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(55341/100000)), ((44659/100000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((128199/500000),(73941/100000)), ((31/251),(31629/62500)), ((38899/200000),(73941/100000)), ((258709/500000),(220/251)), ((25227/40000),1), ((31/251),(31657/55000)), ((31/251),(55341/100000)), ((611627/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(55341/100000)), ((44659/100000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((233571/1000000),(73941/100000)), ((31/251),(31629/62500)), ((35657/250000),(73941/100000)), ((258709/500000),(220/251)), ((25227/40000),1), ((31/251),(31657/55000)), ((31/251),(55341/100000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(55341/100000)⟩, ⟨0,2,true,(44659/100000)⟩, ⟨1,10,true,(25227/40000)⟩, ⟨2,12,false,(55341/100000)⟩, ⟨3,6,false,(73941/100000)⟩, ⟨4,8,false,(73941/100000)⟩, ⟨5,6,true,(233571/1000000)⟩, ⟨6,7,false,(31629/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,6,true,(128199/500000)⟩, ⟨8,8,true,(38899/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state36, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  exact coordinate_bounds p hbox hs hstate36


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
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmm
