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

/-! The scalar contradiction of the BC/FS route Rpmmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmp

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (3,7,9) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) true] ++ base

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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  have hf19 : SFact.Holds W (Bracket.fact (3,7,9) true) :=
    Plucker.infer_sound (p := ⟨3,0,6,7,9⟩) ht19
      (by decide : Plucker.infer ⟨3,0,6,7,9⟩ tb19 = some (Bracket.fact (3,7,9) true))
  let tb20 := (Bracket.fact (3,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 9) (W 3) := ⟨Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,3,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (3,8,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 9) (W 3) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb21 := (Bracket.fact (8,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (553493/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52706729033/63001000000)⟩, ⟨345, false, (553493/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (1329069793/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((1329069793/2761000000))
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
    cap_seed hs (3,5,8) false (553493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((553493/1000000))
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
    cap_seed hs (3,4,9) true (52706729033/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52706729033/63001000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(1,[35, 579]), (-1,[57, 359]), (-1,[59, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,3,8,9⟩
def clause : Clause := [[(-1,[35, 589]), (1,[58, 359]), (-1,[59, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (-1,[257, 39]), (-1,[57, 239]), (1,[27, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (3,2,0,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (3,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (9,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (9,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,0,2,5,9⟩
def clause : Clause := [[(-1,[23, 359]), (1,[35, 239]), (-1,[39, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 5 0 4 6 8
def clause : Clause := [[(1,[46, 258]), (-1,[468, 25]), (-1,[68, 245]), (-1,[48, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 6 9 0 2 3 5
def clause : Clause := [[(-1,[23, 569]), (-1,[235, 69]), (1,[35, 269]), (-1,[25, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 69, 45], ⟨37, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [8, 41, 31], ⟨356, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [9, 48, 42], ⟨569, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [10, 48, 32], ⟨379, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [86, 75, 84, 80, 25], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [87, 52, 0, 68, 24], ⟨123, true, (107401/1000000)⟩⟩, ⟨.polynomial 5, [82, 49, 1, 50, 15], ⟨39, true, (19703/125000)⟩⟩, ⟨.polynomial 6, [83, 49, 82, 52, 6], ⟨356, true, (105997/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (105997/1000000)⟩, ⟨39, true, (19703/125000)⟩, ⟨123, true, (107401/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨379, false, (566989/1000000)⟩, ⟨569, false, (566989/1000000)⟩, ⟨356, false, (380989/1000000)⟩, ⟨37, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [84, 48, 1, 0, 15], ⟨36, true, (107903/1000000)⟩⟩, ⟨.polynomial 8, [72, 52, 3, 53, 18], ⟨239, true, (57321/500000)⟩⟩, ⟨.polynomial 9, [60, 48, 58, 54, 20], ⟨358, true, (1849/15625)⟩⟩, ⟨.polynomial 10, [58, 51, 3, 54, 18], ⟨136, true, (19761/200000)⟩⟩, ⟨.polynomial 11, [57, 52, 56, 54, 8], ⟨356, true, (129087/1000000)⟩⟩, ⟨.polynomial 12, [62, 48, 61, 50, 24], ⟨148, true, (11819/100000)⟩⟩, ⟨.polynomial 13, [90, 68, 83, 77, 35], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 14, [91, 47, 86, 59, 24], ⟨59, true, (147273/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (147273/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (11819/100000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨136, true, (19761/200000)⟩, ⟨358, true, (1849/15625)⟩, ⟨239, true, (57321/500000)⟩, ⟨36, true, (107903/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [85, 60, 0, 1, 35], ⟨579, true, (95671/1000000)⟩⟩, ⟨.polynomial 16, [93, 45, 1, 6, 24], ⟨58, true, (8759/31250)⟩⟩, ⟨.polynomial 17, [5, 1, 62, 49, 15], ⟨357, true, (67807/500000)⟩⟩, ⟨.polynomial 18, [14, 51, 84, 66, 24], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 19, [11, 51, 90, 62, 18], ⟨67, true, (94443/1000000)⟩⟩, ⟨.polynomial 20, [95, 56, 3, 69, 29], ⟨48, true, (93973/1000000)⟩⟩, ⟨.polynomial 21, [15, 54, 87, 66, 38], ⟨139, true, (120003/1000000)⟩⟩, ⟨.polynomial 22, [81, 92, 57, 104, 79, 3, 40], ⟨127, true, (138411/1000000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (138411/1000000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨48, true, (93973/1000000)⟩, ⟨67, true, (94443/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67807/500000)⟩, ⟨58, true, (8759/31250)⟩, ⟨579, true, (95671/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 88, 79, 2, 81, 6, 44], ⟨456, true, (105551/1000000)⟩⟩, ⟨.polynomial 24, [101, 78, 69, 105, 9, 19, 39], ⟨39, true, (86541/500000)⟩⟩, ⟨.polynomial 25, [99, 7, 60, 102, 93, 76, 35], ⟨47, true, (10113/100000)⟩⟩, ⟨.polynomial 26, [95, 16, 91, 74, 93, 14, 46], ⟨168, true, (99889/1000000)⟩⟩, ⟨.polynomial 27, [51, 75, 53, 9, 54, 17, 35], ⟨178, true, (117079/1000000)⟩⟩, ⟨.polynomial 28, [110, 68, 83, 3, 98, 19, 36], ⟨27, true, (4341/31250)⟩⟩, ⟨.polynomial 29, [106, 56, 10, 69, 25, 13, 39], ⟨79, true, (119539/1000000)⟩⟩, ⟨.polynomial 30, [1, 100, 85], ⟨25, true, (20307/62500)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (20307/62500)⟩, ⟨79, true, (119539/1000000)⟩, ⟨27, true, (4341/31250)⟩, ⟨178, true, (117079/1000000)⟩, ⟨168, true, (99889/1000000)⟩, ⟨47, true, (10113/100000)⟩, ⟨39, true, (86541/500000)⟩, ⟨456, true, (105551/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (20307/62500)⟩, ⟨79, true, (119539/1000000)⟩, ⟨27, true, (4341/31250)⟩, ⟨178, true, (117079/1000000)⟩, ⟨168, true, (99889/1000000)⟩, ⟨47, true, (10113/100000)⟩, ⟨456, true, (105551/1000000)⟩, ⟨127, true, (138411/1000000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨67, true, (94443/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨357, true, (67807/500000)⟩, ⟨579, true, (95671/1000000)⟩, ⟨59, true, (147273/1000000)⟩, ⟨148, true, (11819/100000)⟩, ⟨356, true, (129087/1000000)⟩, ⟨136, true, (19761/200000)⟩, ⟨36, true, (107903/1000000)⟩, ⟨123, true, (107401/1000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨125, false, (52743206361/63001000000)⟩, ⟨245, false, (69/100)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 23, 26, 32, 33, 34, 35, 36, 38, 39, 41, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 59, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 94, 96, 97, 99, 101, 104, 108, 109, 110, 111, 112, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [17, 9, 51], ⟨37, true, (147673/500000)⟩⟩, ⟨.polynomial 32, [18, 66, 51], ⟨38, true, (293903/1000000)⟩⟩, ⟨.polynomial 33, [7, 70, 48], ⟨45, true, (28713/100000)⟩⟩, ⟨.polynomial 34, [71, 12, 44], ⟨56, true, (280443/1000000)⟩⟩, ⟨.polynomial 35, [68, 64, 19], ⟨235, true, (315087/1000000)⟩⟩, ⟨.polynomial 36, [66, 65, 11], ⟨245, true, (291551/1000000)⟩⟩, ⟨.polynomial 37, [32, 58, 25], ⟨139, false, (615901/1000000)⟩⟩, ⟨.polynomial 38, [22, 32, 56], ⟨569, false, (265451/500000)⟩⟩]
def state4 : List Endpoint := [⟨569, false, (265451/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨245, true, (291551/1000000)⟩, ⟨235, true, (315087/1000000)⟩, ⟨56, true, (280443/1000000)⟩, ⟨45, true, (28713/100000)⟩, ⟨38, true, (293903/1000000)⟩, ⟨37, true, (147673/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [19, 33, 20], ⟨379, false, (65213/125000)⟩⟩, ⟨.polynomial 40, [25, 60, 49], ⟨137, true, (56961/200000)⟩⟩, ⟨.polynomial 41, [51, 22, 49], ⟨569, true, (281671/1000000)⟩⟩, ⟨.polynomial 42, [74, 2], ⟨239, true, (136717/1000000)⟩⟩, ⟨.polynomial 43, [82, 37], ⟨39, true, (7327/40000)⟩⟩, ⟨.polynomial 44, [8, 43], ⟨234, true, (25641/250000)⟩⟩, ⟨.polynomial 45, [66, 35], ⟨349, true, (183719/500000)⟩⟩, ⟨.polynomial 46, [25], ⟨13, true, (21567/200000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (21567/200000)⟩, ⟨349, true, (183719/500000)⟩, ⟨234, true, (25641/250000)⟩, ⟨39, true, (7327/40000)⟩, ⟨239, true, (136717/1000000)⟩, ⟨569, true, (281671/1000000)⟩, ⟨137, true, (56961/200000)⟩, ⟨379, false, (65213/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [63], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 48, [70], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [55, 79, 87, 91, 16, 80, 72], ⟨368, true, (60039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [55, 78, 87, 21, 56, 49], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 79, 88, 22, 90, 15], ⟨357, true, (136007/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [57, 80, 89, 23, 5, 39, 47], ⟨137, false, (152803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,9, false⟩, [58, 81, 90, 24, 9, 10, 47], ⟨379, false, (506893/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 80, 88, 96, 20, 17, 68], ⟨456, true, (156447/1000000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (156447/1000000)⟩, ⟨379, false, (506893/1000000)⟩, ⟨137, false, (152803/250000)⟩, ⟨357, true, (136007/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (60039/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [58, 3, 92, 23, 37, 76], ⟨579, true, (96489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 4, 93, 24, 91, 33, 67], ⟨179, true, (19173/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 7, 91, 43, 93, 16, 29], ⟨167, true, (25701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [60, 8, 92, 44, 28, 75, 65], ⟨679, true, (128589/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [57, 71, 35, 87, 14, 84, 83], ⟨347, true, (7089/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 72, 19, 8, 83, 74, 43], ⟨478, true, (24227/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [55, 19, 79, 45, 14, 40, 96], ⟨16, true, (100381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [56, 20, 80, 46, 84, 39], ⟨136, true, (53143/500000)⟩⟩]
def state7 : List Endpoint := [⟨136, true, (53143/500000)⟩, ⟨16, true, (100381/1000000)⟩, ⟨478, true, (24227/250000)⟩, ⟨347, true, (7089/50000)⟩, ⟨679, true, (128589/1000000)⟩, ⟨167, true, (25701/200000)⟩, ⟨179, true, (19173/200000)⟩, ⟨579, true, (96489/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [57, 21, 81, 47, 58, 74], ⟨156, false, (602037/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [58, 8, 81, 12, 108, 33, 104], ⟨27, true, (11183/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 9, 82, 13, 18, 44, 100], ⟨17, true, (100397/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 8, 86, 3, 89, 49, 5], ⟨468, true, (12189/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [60, 40, 17, 4, 111, 110, 108], ⟨26, true, (121651/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [14, 9, 86, 88, 8, 22], ⟨346, true, (46713/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [15, 10, 87, 89, 17, 90], ⟨356, true, (152281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 82, 83, 85, 108, 35, 8], ⟨67, true, (62239/500000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (62239/500000)⟩, ⟨356, true, (152281/1000000)⟩, ⟨346, true, (46713/500000)⟩, ⟨26, true, (121651/1000000)⟩, ⟨468, true, (12189/125000)⟩, ⟨17, true, (100397/1000000)⟩, ⟨27, true, (11183/62500)⟩, ⟨156, false, (602037/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (62239/500000)⟩, ⟨356, true, (152281/1000000)⟩, ⟨346, true, (46713/500000)⟩, ⟨26, true, (121651/1000000)⟩, ⟨468, true, (12189/125000)⟩, ⟨17, true, (100397/1000000)⟩, ⟨27, true, (11183/62500)⟩, ⟨156, false, (602037/1000000)⟩, ⟨136, true, (53143/500000)⟩, ⟨679, true, (128589/1000000)⟩, ⟨167, true, (25701/200000)⟩, ⟨179, true, (19173/200000)⟩, ⟨579, true, (96489/1000000)⟩, ⟨456, true, (156447/1000000)⟩, ⟨379, false, (506893/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (60039/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (25641/250000)⟩, ⟨39, true, (7327/40000)⟩, ⟨569, false, (265451/500000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨45, true, (28713/100000)⟩, ⟨168, true, (99889/1000000)⟩, ⟨139, true, (120003/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨459, false, (1329069793/2761000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 26, 27, 32, 33, 37, 44, 48, 50, 59, 60, 61, 62, 63, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 114, 115] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 10, 44, 46, 57, 56, 2], ⟨347, true, (2359/15625)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [22, 10, 13, 45, 2, 54], ⟨357, true, (74623/500000)⟩⟩, ⟨.polynomial 49, [70, 39], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 50, [71, 41], ⟨58, true, (24029/62500)⟩⟩, ⟨.polynomial 51, [57, 33], ⟨349, true, (54391/125000)⟩⟩, ⟨.polynomial 52, [11, 72, 64], ⟨25, true, (5702/15625)⟩⟩, ⟨.polynomial 53, [73, 6, 50], ⟨56, true, (155239/500000)⟩⟩, ⟨.polynomial 54, [71, 67, 8], ⟨235, true, (338281/1000000)⟩⟩]
def state9 : List Endpoint := [⟨235, true, (338281/1000000)⟩, ⟨56, true, (155239/500000)⟩, ⟨25, true, (5702/15625)⟩, ⟨349, true, (54391/125000)⟩, ⟨58, true, (24029/62500)⟩, ⟨34, true, (322933/1000000)⟩, ⟨357, true, (74623/500000)⟩, ⟨347, true, (2359/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [69, 68, 21], ⟨245, true, (342447/1000000)⟩⟩, ⟨.polynomial 1, [41, 10, 60], ⟨569, false, (126927/250000)⟩⟩, ⟨.polynomial 56, [18, 62, 20], ⟨137, true, (327791/1000000)⟩⟩, ⟨.polynomial 57, [19, 27, 35], ⟨138, true, (326253/1000000)⟩⟩, ⟨.polynomial 58, [64, 63, 21], ⟨379, true, (314589/1000000)⟩⟩, ⟨.polynomial 3, [83, 39, 82, 81, 54], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 59, [84, 67, 34, 6, 53], ⟨239, true, (36083/250000)⟩⟩, ⟨.polynomial 7, [83, 66, 35, 16, 47], ⟨36, true, (122759/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (122759/1000000)⟩, ⟨239, true, (36083/250000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨379, true, (314589/1000000)⟩, ⟨138, true, (326253/1000000)⟩, ⟨137, true, (327791/1000000)⟩, ⟨569, false, (126927/250000)⟩, ⟨245, true, (342447/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [73, 4, 71, 70, 34], ⟨358, true, (145403/1000000)⟩⟩, ⟨.polynomial 10, [71, 68, 18, 42, 49], ⟨136, true, (109983/1000000)⟩⟩, ⟨.polynomial 11, [16, 69, 71, 70, 32], ⟨356, true, (15471/100000)⟩⟩, ⟨.polynomial 61, [16, 67, 42, 74, 36], ⟨48, true, (185411/1000000)⟩⟩, ⟨.polynomial 62, [39, 68, 11, 75, 37], ⟨248, true, (8453/62500)⟩⟩, ⟨.polynomial 12, [77, 69, 76, 71, 38], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 14, [90, 67, 48, 75, 55], ⟨59, true, (159019/1000000)⟩⟩, ⟨.polynomial 15, [90, 76, 0, 21, 62], ⟨579, true, (100713/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (100713/1000000)⟩, ⟨59, true, (159019/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (8453/62500)⟩, ⟨48, true, (185411/1000000)⟩, ⟨356, true, (15471/100000)⟩, ⟨136, true, (109983/1000000)⟩, ⟨358, true, (145403/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [78, 72, 7, 74, 52], ⟨345, true, (12523/100000)⟩⟩, ⟨.polynomial 17, [6, 1, 78, 69, 15], ⟨357, true, (157813/1000000)⟩⟩, ⟨.polynomial 18, [12, 71, 92, 80, 48], ⟨15, true, (121111/1000000)⟩⟩, ⟨.polynomial 21, [47, 72, 93, 80, 63], ⟨139, true, (123603/1000000)⟩⟩, ⟨.polynomial 64, [91, 5, 15, 22, 13, 95, 67], ⟨279, true, (196911/1000000)⟩⟩, ⟨.polynomial 65, [22, 8, 94, 20, 25, 90, 71], ⟨568, true, (9927/62500)⟩⟩, ⟨.polynomial 66, [78, 94, 13, 91, 85, 90, 47], ⟨268, true, (1259/12500)⟩⟩, ⟨.polynomial 28, [25, 18, 90, 51, 98, 16, 63], ⟨27, true, (12057/62500)⟩⟩]
def state12 : List Endpoint := [⟨27, true, (12057/62500)⟩, ⟨268, true, (1259/12500)⟩, ⟨568, true, (9927/62500)⟩, ⟨279, true, (196911/1000000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨357, true, (157813/1000000)⟩, ⟨345, true, (12523/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [36, 52, 97, 27, 12, 83, 63], ⟨46, true, (27381/250000)⟩⟩, ⟨.polynomial 68, [101, 80, 6, 32, 19, 82, 66], ⟨47, true, (26491/250000)⟩⟩, ⟨.polynomial 69, [82, 23, 17, 81, 89, 80, 51], ⟨178, true, (86039/500000)⟩⟩, ⟨.polynomial 70, [89, 100, 8, 51, 21, 5, 74], ⟨168, true, (27453/250000)⟩⟩, ⟨.polynomial 29, [104, 47, 9, 23, 22, 12, 69], ⟨79, true, (131791/1000000)⟩⟩, ⟨.polynomial 30, [5, 104, 96], ⟨25, true, (11841/31250)⟩⟩, ⟨.polynomial 31, [22, 38, 90], ⟨37, true, (340237/1000000)⟩⟩, ⟨.polynomial 32, [23, 104, 55], ⟨38, true, (335837/1000000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (335837/1000000)⟩, ⟨37, true, (340237/1000000)⟩, ⟨25, true, (11841/31250)⟩, ⟨79, true, (131791/1000000)⟩, ⟨168, true, (27453/250000)⟩, ⟨178, true, (86039/500000)⟩, ⟨47, true, (26491/250000)⟩, ⟨46, true, (27381/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨38, true, (335837/1000000)⟩, ⟨37, true, (340237/1000000)⟩, ⟨25, true, (11841/31250)⟩, ⟨79, true, (131791/1000000)⟩, ⟨168, true, (27453/250000)⟩, ⟨178, true, (86039/500000)⟩, ⟨47, true, (26491/250000)⟩, ⟨46, true, (27381/250000)⟩, ⟨268, true, (1259/12500)⟩, ⟨279, true, (196911/1000000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨357, true, (157813/1000000)⟩, ⟨345, true, (12523/100000)⟩, ⟨579, true, (100713/1000000)⟩, ⟨59, true, (159019/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨356, true, (15471/100000)⟩, ⟨136, true, (109983/1000000)⟩, ⟨36, true, (122759/1000000)⟩, ⟨379, true, (314589/1000000)⟩, ⟨245, true, (342447/1000000)⟩, ⟨56, true, (155239/500000)⟩, ⟨349, true, (54391/125000)⟩, ⟨26, true, (121651/1000000)⟩, ⟨17, true, (100397/1000000)⟩, ⟨679, true, (128589/1000000)⟩, ⟨167, true, (25701/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨39, true, (7327/40000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 27, 31, 33, 35, 43, 45, 49, 50, 55, 57, 58, 60, 62, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [6, 67, 51], ⟨45, true, (72991/250000)⟩⟩, ⟨.polynomial 38, [18, 38, 53], ⟨569, false, (505279/1000000)⟩⟩, ⟨.polynomial 40, [20, 55, 29], ⟨137, true, (10359/31250)⟩⟩, ⟨.polynomial 41, [50, 17, 29], ⟨569, true, (161151/500000)⟩⟩, ⟨.polynomial 71, [6, 42], ⟨29, true, (10001/100000)⟩⟩, ⟨.polynomial 72, [68, 33], ⟨234, true, (116181/1000000)⟩⟩, ⟨.polynomial 46, [17], ⟨13, true, (121111/1000000)⟩⟩, ⟨.polynomial 48, [20], ⟨135, false, (87477/100000)⟩⟩]
def state14 : List Endpoint := [⟨135, false, (87477/100000)⟩, ⟨13, true, (121111/1000000)⟩, ⟨234, true, (116181/1000000)⟩, ⟨29, true, (10001/100000)⟩, ⟨569, true, (161151/500000)⟩, ⟨137, true, (10359/31250)⟩, ⟨569, false, (505279/1000000)⟩, ⟨45, true, (72991/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [53, 69, 15, 32, 8, 70, 64], ⟨368, true, (12573/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 17, 74, 33, 8, 30, 59], ⟨456, true, (4203/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [52, 22, 77, 11, 3, 2], ⟨137, false, (120529/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [53, 23, 78, 12, 22, 66], ⟨157, true, (47721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [54, 24, 79, 13, 27, 66], ⟨579, true, (102267/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [54, 4, 78, 32, 38, 10, 18], ⟨167, true, (153023/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [55, 5, 79, 33, 17, 34, 60], ⟨679, true, (34319/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [53, 2, 24, 74, 9, 28, 38], ⟨347, true, (157939/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (157939/1000000)⟩, ⟨679, true, (34319/250000)⟩, ⟨167, true, (153023/1000000)⟩, ⟨579, true, (102267/1000000)⟩, ⟨157, true, (47721/500000)⟩, ⟨137, false, (120529/200000)⟩, ⟨456, true, (4203/25000)⟩, ⟨368, true, (12573/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [8, 4, 13, 28, 72, 66, 32], ⟨478, true, (114789/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [54, 13, 69, 34, 86, 19, 12], ⟨26, true, (16219/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [55, 14, 70, 35, 86, 49], ⟨36, true, (123349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [56, 15, 71, 36, 12, 30, 85], ⟨16, true, (13563/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [57, 16, 72, 37, 75, 30], ⟨136, true, (11111/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [58, 17, 73, 38, 13, 69], ⟨156, false, (56789/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [59, 9, 42, 34, 91, 24, 17], ⟨27, true, (213919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 10, 43, 35, 16, 34, 89], ⟨17, true, (54281/500000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (54281/500000)⟩, ⟨27, true, (213919/1000000)⟩, ⟨156, false, (56789/100000)⟩, ⟨136, true, (11111/100000)⟩, ⟨16, true, (13563/125000)⟩, ⟨36, true, (123349/1000000)⟩, ⟨26, true, (16219/125000)⟩, ⟨478, true, (114789/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [61, 11, 44, 36, 61], ⟨379, false, (492909/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [14, 11, 78, 4, 81, 41, 8], ⟨468, true, (14457/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 11, 78, 79, 10, 49], ⟨346, true, (111897/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 12, 79, 80, 39, 81], ⟨356, true, (40179/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 16, 77, 79, 35, 50, 8], ⟨67, true, (141307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 15, 76, 17, 79, 45, 3], ⟨478, true, (116587/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [28, 15, 17, 77, 43, 3, 53], ⟨347, true, (43753/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [29, 16, 18, 78, 3, 85], ⟨357, true, (160263/1000000)⟩⟩]
def state17 : List Endpoint := [⟨357, true, (160263/1000000)⟩, ⟨347, true, (43753/250000)⟩, ⟨478, true, (116587/1000000)⟩, ⟨67, true, (141307/1000000)⟩, ⟨356, true, (40179/250000)⟩, ⟨346, true, (111897/1000000)⟩, ⟨468, true, (14457/125000)⟩, ⟨379, false, (492909/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨357, true, (160263/1000000)⟩, ⟨347, true, (43753/250000)⟩, ⟨478, true, (116587/1000000)⟩, ⟨67, true, (141307/1000000)⟩, ⟨356, true, (40179/250000)⟩, ⟨346, true, (111897/1000000)⟩, ⟨468, true, (14457/125000)⟩, ⟨17, true, (54281/500000)⟩, ⟨27, true, (213919/1000000)⟩, ⟨136, true, (11111/100000)⟩, ⟨36, true, (123349/1000000)⟩, ⟨26, true, (16219/125000)⟩, ⟨679, true, (34319/250000)⟩, ⟨167, true, (153023/1000000)⟩, ⟨579, true, (102267/1000000)⟩, ⟨157, true, (47721/500000)⟩, ⟨456, true, (4203/25000)⟩, ⟨368, true, (12573/100000)⟩, ⟨135, false, (87477/100000)⟩, ⟨13, true, (121111/1000000)⟩, ⟨45, true, (72991/250000)⟩, ⟨168, true, (27453/250000)⟩, ⟨46, true, (27381/250000)⟩, ⟨139, true, (123603/1000000)⟩, ⟨15, true, (121111/1000000)⟩, ⟨345, true, (12523/100000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨139, false, (615901/1000000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 31, 36, 39, 42, 43, 45, 55, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [8, 64, 56], ⟨25, true, (399919/1000000)⟩⟩, ⟨.polynomial 73, [11, 23, 6], ⟨34, true, (34477/100000)⟩⟩, ⟨.polynomial 74, [12, 5, 52], ⟨37, true, (44707/125000)⟩⟩, ⟨.polynomial 53, [67, 6, 47], ⟨56, true, (327307/1000000)⟩⟩, ⟨.polynomial 55, [62, 61, 20], ⟨245, true, (8853/25000)⟩⟩, ⟨.polynomial 1, [39, 9, 54], ⟨569, false, (499273/1000000)⟩⟩, ⟨.polynomial 2, [40, 6, 20], ⟨379, false, (490459/1000000)⟩⟩, ⟨.polynomial 56, [16, 57, 20], ⟨137, true, (357133/1000000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (357133/1000000)⟩, ⟨379, false, (490459/1000000)⟩, ⟨569, false, (499273/1000000)⟩, ⟨245, true, (8853/25000)⟩, ⟨56, true, (327307/1000000)⟩, ⟨37, true, (44707/125000)⟩, ⟨34, true, (34477/100000)⟩, ⟨25, true, (399919/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [17, 25, 29], ⟨138, true, (86663/250000)⟩⟩, ⟨.polynomial 58, [59, 58, 21], ⟨379, true, (80819/250000)⟩⟩, ⟨.polynomial 75, [58, 56, 25], ⟨145, true, (140721/500000)⟩⟩, ⟨.polynomial 76, [26, 55, 24], ⟨156, true, (68293/200000)⟩⟩, ⟨.polynomial 5, [77, 35, 31, 63, 30], ⟨39, true, (6067/31250)⟩⟩, ⟨.polynomial 7, [78, 62, 0, 17, 47], ⟨36, true, (7947/62500)⟩⟩, ⟨.polynomial 60, [39, 5, 67, 66, 42], ⟨358, true, (149727/1000000)⟩⟩, ⟨.polynomial 10, [67, 64, 19, 38, 49], ⟨136, true, (3503/31250)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (3503/31250)⟩, ⟨358, true, (149727/1000000)⟩, ⟨36, true, (7947/62500)⟩, ⟨39, true, (6067/31250)⟩, ⟨156, true, (68293/200000)⟩, ⟨145, true, (140721/500000)⟩, ⟨379, true, (80819/250000)⟩, ⟨138, true, (86663/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 11, [16, 65, 67, 66, 9], ⟨356, true, (161983/1000000)⟩⟩, ⟨.polynomial 61, [15, 64, 37, 70, 44], ⟨48, true, (193517/1000000)⟩⟩, ⟨.polynomial 12, [72, 65, 71, 7, 45], ⟨148, true, (107263/500000)⟩⟩, ⟨.polynomial 77, [43, 19, 83, 71, 58], ⟨157, true, (95781/1000000)⟩⟩, ⟨.polynomial 14, [85, 65, 44, 71, 38], ⟨59, true, (33973/200000)⟩⟩, ⟨.polynomial 15, [85, 72, 0, 21, 60], ⟨579, true, (20939/200000)⟩⟩, ⟨.polynomial 63, [74, 69, 7, 11, 53], ⟨345, true, (127103/1000000)⟩⟩, ⟨.polynomial 17, [6, 1, 74, 67, 17], ⟨357, true, (81619/500000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (81619/500000)⟩, ⟨345, true, (127103/1000000)⟩, ⟨579, true, (20939/200000)⟩, ⟨59, true, (33973/200000)⟩, ⟨157, true, (95781/1000000)⟩, ⟨148, true, (107263/500000)⟩, ⟨48, true, (193517/1000000)⟩, ⟨356, true, (161983/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [43, 69, 87, 76, 53], ⟨15, true, (3077/25000)⟩⟩, ⟨.polynomial 21, [12, 70, 88, 76, 62], ⟨139, true, (125149/1000000)⟩⟩, ⟨.polynomial 78, [71, 23, 0, 90, 77, 33, 44], ⟨79, true, (8591/62500)⟩⟩, ⟨.polynomial 66, [74, 88, 12, 85, 80, 84, 54], ⟨268, true, (51017/500000)⟩⟩, ⟨.polynomial 67, [34, 15, 90, 54, 10, 77, 61], ⟨46, true, (14659/125000)⟩⟩, ⟨.polynomial 68, [94, 75, 4, 30, 48, 77, 47], ⟨47, true, (111281/1000000)⟩⟩, ⟨.polynomial 79, [11, 13, 21, 46, 83, 18, 58], ⟨568, true, (10817/62500)⟩⟩, ⟨.polynomial 69, [78, 23, 16, 77, 84, 11, 58], ⟨178, true, (36631/200000)⟩⟩]
def state21 : List Endpoint := [⟨178, true, (36631/200000)⟩, ⟨568, true, (10817/62500)⟩, ⟨47, true, (111281/1000000)⟩, ⟨46, true, (14659/125000)⟩, ⟨268, true, (51017/500000)⟩, ⟨79, true, (8591/62500)⟩, ⟨139, true, (125149/1000000)⟩, ⟨15, true, (3077/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [84, 94, 7, 49, 51, 1, 71], ⟨168, true, (57603/500000)⟩⟩, ⟨.polynomial 80, [10, 0, 22, 50, 85, 39, 61], ⟨568, true, (22589/125000)⟩⟩, ⟨.polynomial 31, [20, 37, 84], ⟨37, true, (361459/1000000)⟩⟩, ⟨.polynomial 32, [21, 97, 52], ⟨38, true, (172941/500000)⟩⟩, ⟨.polynomial 33, [6, 100, 84], ⟨45, true, (297281/1000000)⟩⟩, ⟨.polynomial 37, [55, 88, 67], ⟨139, false, (614177/1000000)⟩⟩, ⟨.polynomial 38, [21, 72, 87], ⟨569, false, (249003/500000)⟩⟩, ⟨.polynomial 40, [23, 89, 52], ⟨137, true, (358119/1000000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (358119/1000000)⟩, ⟨569, false, (249003/500000)⟩, ⟨139, false, (614177/1000000)⟩, ⟨45, true, (297281/1000000)⟩, ⟨38, true, (172941/500000)⟩, ⟨37, true, (361459/1000000)⟩, ⟨568, true, (22589/125000)⟩, ⟨168, true, (57603/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨137, true, (358119/1000000)⟩, ⟨569, false, (249003/500000)⟩, ⟨139, false, (614177/1000000)⟩, ⟨45, true, (297281/1000000)⟩, ⟨38, true, (172941/500000)⟩, ⟨37, true, (361459/1000000)⟩, ⟨568, true, (22589/125000)⟩, ⟨168, true, (57603/500000)⟩, ⟨178, true, (36631/200000)⟩, ⟨46, true, (14659/125000)⟩, ⟨268, true, (51017/500000)⟩, ⟨79, true, (8591/62500)⟩, ⟨139, true, (125149/1000000)⟩, ⟨15, true, (3077/25000)⟩, ⟨357, true, (81619/500000)⟩, ⟨345, true, (127103/1000000)⟩, ⟨579, true, (20939/200000)⟩, ⟨59, true, (33973/200000)⟩, ⟨157, true, (95781/1000000)⟩, ⟨148, true, (107263/500000)⟩, ⟨356, true, (161983/1000000)⟩, ⟨36, true, (7947/62500)⟩, ⟨39, true, (6067/31250)⟩, ⟨379, true, (80819/250000)⟩, ⟨245, true, (8853/25000)⟩, ⟨56, true, (327307/1000000)⟩, ⟨25, true, (399919/1000000)⟩, ⟨347, true, (43753/250000)⟩, ⟨478, true, (116587/1000000)⟩, ⟨17, true, (54281/500000)⟩, ⟨26, true, (16219/125000)⟩, ⟨679, true, (34319/250000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 30, 35, 36, 39, 41, 42, 47, 51, 52, 66, 67, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 81, [51, 49, 18], ⟨145, true, (281781/1000000)⟩⟩, ⟨.polynomial 41, [48, 17, 32], ⟨569, true, (334971/1000000)⟩⟩, ⟨.polynomial 71, [28, 40], ⟨29, true, (21111/200000)⟩⟩, ⟨.polynomial 46, [16], ⟨13, true, (3077/25000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (718219/1000000)⟩⟩, ⟨.polynomial 48, [20], ⟨135, false, (872897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 67, 15, 36, 10, 68, 62], ⟨368, true, (31771/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [50, 17, 72, 37, 10, 31, 57], ⟨456, true, (171403/1000000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (171403/1000000)⟩, ⟨368, true, (31771/250000)⟩, ⟨135, false, (872897/1000000)⟩, ⟨134, false, (718219/1000000)⟩, ⟨13, true, (3077/25000)⟩, ⟨29, true, (21111/200000)⟩, ⟨569, true, (334971/1000000)⟩, ⟨145, true, (281781/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [50, 22, 75, 13, 4, 2], ⟨137, false, (594789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [51, 23, 76, 14, 22, 64], ⟨157, true, (48279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [52, 24, 77, 15, 27, 64], ⟨579, true, (13159/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 4, 76, 32, 40, 11, 19], ⟨167, true, (82681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [53, 5, 77, 33, 23, 35, 58], ⟨679, true, (70011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [50, 11, 65, 33, 82, 39, 10], ⟨26, true, (133607/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [51, 12, 66, 34, 82, 36], ⟨36, true, (63739/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [52, 13, 67, 35, 11, 28, 81], ⟨16, true, (6881/62500)⟩⟩]
def state24 : List Endpoint := [⟨16, true, (6881/62500)⟩, ⟨36, true, (63739/500000)⟩, ⟨26, true, (133607/1000000)⟩, ⟨679, true, (70011/500000)⟩, ⟨167, true, (82681/500000)⟩, ⟨579, true, (13159/125000)⟩, ⟨157, true, (48279/500000)⟩, ⟨137, false, (594789/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [53, 14, 68, 36, 71, 28], ⟨136, true, (28159/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [54, 15, 69, 37, 11, 65], ⟨156, false, (69663/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [55, 7, 41, 32, 87, 44, 15], ⟨27, true, (227489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [56, 8, 42, 33, 15, 32, 85], ⟨17, true, (110119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [57, 9, 43, 34, 57], ⟨379, false, (484479/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 9, 74, 4, 77, 40, 49], ⟨468, true, (29117/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 9, 74, 75, 49, 54], ⟨346, true, (117121/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 10, 75, 76, 37, 77], ⟨356, true, (82277/500000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (82277/500000)⟩, ⟨346, true, (117121/1000000)⟩, ⟨468, true, (29117/250000)⟩, ⟨379, false, (484479/1000000)⟩, ⟨17, true, (110119/1000000)⟩, ⟨27, true, (227489/1000000)⟩, ⟨156, false, (69663/125000)⟩, ⟨136, true, (28159/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 14, 73, 75, 33, 49, 8], ⟨67, true, (29279/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 13, 72, 15, 75, 44, 3], ⟨478, true, (23469/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [27, 13, 15, 73, 41, 3, 58], ⟨347, true, (179313/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [28, 14, 16, 74, 3, 81], ⟨357, true, (32877/200000)⟩⟩, ⟨.polynomial 52, [9, 95, 87], ⟨25, true, (413489/1000000)⟩⟩, ⟨.polynomial 73, [14, 38, 6], ⟨34, true, (361871/1000000)⟩⟩, ⟨.polynomial 74, [15, 5, 83], ⟨37, true, (366873/1000000)⟩⟩, ⟨.polynomial 53, [98, 6, 78], ⟨56, true, (66479/200000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (66479/200000)⟩, ⟨37, true, (366873/1000000)⟩, ⟨34, true, (361871/1000000)⟩, ⟨25, true, (413489/1000000)⟩, ⟨357, true, (32877/200000)⟩, ⟨347, true, (179313/1000000)⟩, ⟨478, true, (23469/200000)⟩, ⟨67, true, (29279/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨56, true, (66479/200000)⟩, ⟨37, true, (366873/1000000)⟩, ⟨34, true, (361871/1000000)⟩, ⟨25, true, (413489/1000000)⟩, ⟨357, true, (32877/200000)⟩, ⟨347, true, (179313/1000000)⟩, ⟨478, true, (23469/200000)⟩, ⟨67, true, (29279/200000)⟩, ⟨356, true, (82277/500000)⟩, ⟨468, true, (29117/250000)⟩, ⟨17, true, (110119/1000000)⟩, ⟨27, true, (227489/1000000)⟩, ⟨136, true, (28159/250000)⟩, ⟨26, true, (133607/1000000)⟩, ⟨679, true, (70011/500000)⟩, ⟨167, true, (82681/500000)⟩, ⟨579, true, (13159/125000)⟩, ⟨157, true, (48279/500000)⟩, ⟨456, true, (171403/1000000)⟩, ⟨368, true, (31771/250000)⟩, ⟨135, false, (872897/1000000)⟩, ⟨134, false, (718219/1000000)⟩, ⟨13, true, (3077/25000)⟩, ⟨139, false, (614177/1000000)⟩, ⟨45, true, (297281/1000000)⟩, ⟨568, true, (22589/125000)⟩, ⟨168, true, (57603/500000)⟩, ⟨139, true, (125149/1000000)⟩, ⟨15, true, (3077/25000)⟩, ⟨345, true, (127103/1000000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 34, 35, 38, 39, 44, 45, 47, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [58, 57, 18], ⟨245, true, (357403/1000000)⟩⟩, ⟨.polynomial 1, [35, 9, 50], ⟨569, false, (99087/200000)⟩⟩, ⟨.polynomial 2, [36, 6, 18], ⟨379, false, (120833/250000)⟩⟩, ⟨.polynomial 56, [15, 53, 18], ⟨137, true, (185499/500000)⟩⟩, ⟨.polynomial 57, [16, 23, 30], ⟨138, true, (177463/500000)⟩⟩, ⟨.polynomial 58, [55, 54, 19], ⟨379, true, (163011/500000)⟩⟩, ⟨.polynomial 75, [54, 52, 23], ⟨145, true, (141279/500000)⟩⟩, ⟨.polynomial 5, [72, 34, 29, 58, 27], ⟨39, true, (39471/200000)⟩⟩]
def state27 : List Endpoint := [⟨39, true, (39471/200000)⟩, ⟨145, true, (141279/500000)⟩, ⟨379, true, (163011/500000)⟩, ⟨138, true, (177463/500000)⟩, ⟨137, true, (185499/500000)⟩, ⟨379, false, (120833/250000)⟩, ⟨569, false, (99087/200000)⟩, ⟨245, true, (357403/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 7, [73, 57, 0, 16, 42], ⟨36, true, (128843/1000000)⟩⟩, ⟨.polynomial 60, [38, 4, 62, 61, 30], ⟨358, true, (6107/40000)⟩⟩, ⟨.polynomial 10, [62, 59, 18, 37, 44], ⟨136, true, (113063/1000000)⟩⟩, ⟨.polynomial 11, [15, 60, 62, 61, 8], ⟨356, true, (33033/200000)⟩⟩, ⟨.polynomial 61, [14, 59, 36, 65, 43], ⟨48, true, (20033/100000)⟩⟩, ⟨.polynomial 12, [67, 60, 66, 6, 44], ⟨148, true, (42973/200000)⟩⟩, ⟨.polynomial 77, [42, 18, 78, 66, 53], ⟨157, true, (1209/12500)⟩⟩, ⟨.polynomial 14, [80, 60, 43, 66, 35], ⟨59, true, (34359/200000)⟩⟩]
def state28 : List Endpoint := [⟨59, true, (34359/200000)⟩, ⟨157, true, (1209/12500)⟩, ⟨148, true, (42973/200000)⟩, ⟨48, true, (20033/100000)⟩, ⟨356, true, (33033/200000)⟩, ⟨136, true, (113063/1000000)⟩, ⟨358, true, (6107/40000)⟩, ⟨36, true, (128843/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 15, [80, 67, 0, 20, 55], ⟨579, true, (1654/15625)⟩⟩, ⟨.polynomial 63, [69, 64, 7, 10, 50], ⟨345, true, (64147/500000)⟩⟩, ⟨.polynomial 17, [6, 1, 69, 62, 16], ⟨357, true, (165563/1000000)⟩⟩, ⟨.polynomial 18, [41, 64, 82, 71, 42], ⟨15, true, (30931/250000)⟩⟩, ⟨.polynomial 21, [12, 65, 83, 71, 57], ⟨139, true, (62801/500000)⟩⟩, ⟨.polynomial 78, [66, 22, 0, 85, 72, 31, 41], ⟨79, true, (140019/1000000)⟩⟩, ⟨.polynomial 82, [31, 25, 84, 21, 9, 79, 58], ⟨46, true, (119563/1000000)⟩⟩, ⟨.polynomial 66, [70, 84, 13, 81, 76, 80, 54], ⟨268, true, (10293/100000)⟩⟩]
def state29 : List Endpoint := [⟨268, true, (10293/100000)⟩, ⟨46, true, (119563/1000000)⟩, ⟨79, true, (140019/1000000)⟩, ⟨139, true, (62801/500000)⟩, ⟨15, true, (30931/250000)⟩, ⟨357, true, (165563/1000000)⟩, ⟨345, true, (64147/500000)⟩, ⟨579, true, (1654/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 68, [89, 70, 4, 29, 46, 72, 44], ⟨47, true, (28117/250000)⟩⟩, ⟨.polynomial 83, [11, 6, 20, 73, 78, 10, 46], ⟨578, true, (27003/250000)⟩⟩, ⟨.polynomial 69, [73, 22, 16, 72, 79, 11, 57], ⟨178, true, (3771/20000)⟩⟩, ⟨.polynomial 70, [79, 89, 7, 46, 49, 52, 66], ⟨168, true, (116951/1000000)⟩⟩, ⟨.polynomial 80, [10, 0, 21, 47, 80, 37, 49], ⟨568, true, (45857/250000)⟩⟩, ⟨.polynomial 31, [20, 36, 79], ⟨37, true, (184119/500000)⟩⟩, ⟨.polynomial 32, [21, 92, 49], ⟨38, true, (348927/1000000)⟩⟩, ⟨.polynomial 33, [6, 95, 79], ⟨45, true, (74617/250000)⟩⟩]
def state30 : List Endpoint := [⟨45, true, (74617/250000)⟩, ⟨38, true, (348927/1000000)⟩, ⟨37, true, (184119/500000)⟩, ⟨568, true, (45857/250000)⟩, ⟨168, true, (116951/1000000)⟩, ⟨178, true, (3771/20000)⟩, ⟨578, true, (27003/250000)⟩, ⟨47, true, (28117/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [52, 83, 64], ⟨139, false, (38269/62500)⟩⟩, ⟨.polynomial 38, [21, 67, 82], ⟨569, false, (61853/125000)⟩⟩, ⟨.polynomial 40, [23, 84, 49], ⟨137, true, (14857/40000)⟩⟩, ⟨.polynomial 81, [83, 81, 20], ⟨145, true, (1767/6250)⟩⟩, ⟨.polynomial 41, [80, 19, 50], ⟨569, true, (169439/500000)⟩⟩, ⟨.polynomial 71, [40, 72], ⟨29, true, (6821/62500)⟩⟩, ⟨.polynomial 46, [18], ⟨13, true, (30931/250000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (4483/6250)⟩⟩]
def state31 : List Endpoint := [⟨134, false, (4483/6250)⟩, ⟨13, true, (30931/250000)⟩, ⟨29, true, (6821/62500)⟩, ⟨569, true, (169439/500000)⟩, ⟨145, true, (1767/6250)⟩, ⟨137, true, (14857/40000)⟩, ⟨569, false, (61853/125000)⟩, ⟨139, false, (38269/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨134, false, (4483/6250)⟩, ⟨13, true, (30931/250000)⟩, ⟨29, true, (6821/62500)⟩, ⟨569, true, (169439/500000)⟩, ⟨137, true, (14857/40000)⟩, ⟨569, false, (61853/125000)⟩, ⟨139, false, (38269/62500)⟩, ⟨45, true, (74617/250000)⟩, ⟨38, true, (348927/1000000)⟩, ⟨37, true, (184119/500000)⟩, ⟨568, true, (45857/250000)⟩, ⟨168, true, (116951/1000000)⟩, ⟨178, true, (3771/20000)⟩, ⟨578, true, (27003/250000)⟩, ⟨268, true, (10293/100000)⟩, ⟨46, true, (119563/1000000)⟩, ⟨79, true, (140019/1000000)⟩, ⟨139, true, (62801/500000)⟩, ⟨15, true, (30931/250000)⟩, ⟨357, true, (165563/1000000)⟩, ⟨345, true, (64147/500000)⟩, ⟨59, true, (34359/200000)⟩, ⟨148, true, (42973/200000)⟩, ⟨356, true, (33033/200000)⟩, ⟨36, true, (128843/1000000)⟩, ⟨39, true, (39471/200000)⟩, ⟨379, true, (163011/500000)⟩, ⟨245, true, (357403/1000000)⟩, ⟨56, true, (66479/200000)⟩, ⟨25, true, (413489/1000000)⟩, ⟨347, true, (179313/1000000)⟩, ⟨478, true, (23469/200000)⟩, ⟨17, true, (110119/1000000)⟩, ⟨27, true, (227489/1000000)⟩, ⟨26, true, (133607/1000000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 31, 32, 34, 39, 40, 43, 45, 46, 50, 51, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [20], ⟨135, false, (435853/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 64, 16, 35, 9, 65, 59], ⟨368, true, (63747/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [48, 63, 71, 35, 4, 42], ⟨279, false, (5353/10000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 17, 70, 37, 10, 30, 55], ⟨456, true, (10779/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [48, 23, 73, 13, 5, 3], ⟨137, false, (118237/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [49, 24, 74, 14, 23, 62], ⟨157, true, (97007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [50, 25, 75, 15, 27, 62], ⟨579, true, (106087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [50, 5, 74, 31, 39, 11, 19], ⟨167, true, (21237/125000)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (21237/125000)⟩, ⟨579, true, (106087/1000000)⟩, ⟨157, true, (97007/1000000)⟩, ⟨137, false, (118237/200000)⟩, ⟨456, true, (10779/62500)⟩, ⟨279, false, (5353/10000)⟩, ⟨368, true, (63747/500000)⟩, ⟨135, false, (435853/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [51, 6, 75, 32, 24, 34, 56], ⟨679, true, (28213/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [48, 12, 63, 32, 80, 38, 11], ⟨26, true, (68061/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [49, 13, 64, 33, 80, 35], ⟨36, true, (129003/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [50, 14, 65, 34, 12, 29, 79], ⟨16, true, (110621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [51, 15, 66, 35, 69, 29], ⟨136, true, (7079/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [52, 16, 67, 36, 12, 63], ⟨156, false, (552439/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [53, 7, 40, 33, 85, 43, 16], ⟨27, true, (23531/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [54, 8, 41, 34, 16, 33, 83], ⟨17, true, (110631/1000000)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (110631/1000000)⟩, ⟨27, true, (23531/100000)⟩, ⟨156, false, (552439/1000000)⟩, ⟨136, true, (7079/62500)⟩, ⟨16, true, (110621/1000000)⟩, ⟨36, true, (129003/1000000)⟩, ⟨26, true, (68061/500000)⟩, ⟨679, true, (28213/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [55, 9, 42, 35, 55], ⟨379, false, (481339/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 9, 72, 4, 75, 39, 48], ⟨468, true, (58417/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 9, 72, 73, 48, 53], ⟨346, true, (29679/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 10, 73, 74, 38, 75], ⟨356, true, (166077/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 12, 69, 14, 72, 42, 2], ⟨478, true, (1177/10000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 33, 34, 15, 49, 9, 88], ⟨67, true, (74523/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [27, 13, 15, 71, 42, 3, 57], ⟨347, true, (90457/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [28, 14, 16, 72, 3, 79], ⟨357, true, (4151/25000)⟩⟩]
def state34 : List Endpoint := [⟨357, true, (4151/25000)⟩, ⟨347, true, (90457/500000)⟩, ⟨67, true, (74523/500000)⟩, ⟨478, true, (1177/10000)⟩, ⟨356, true, (166077/1000000)⟩, ⟨346, true, (29679/250000)⟩, ⟨468, true, (58417/500000)⟩, ⟨379, false, (481339/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [9, 93, 85], ⟨25, true, (42131/100000)⟩⟩, ⟨.polynomial 73, [14, 40, 6], ⟨34, true, (183641/500000)⟩⟩, ⟨.polynomial 74, [15, 4, 81], ⟨37, true, (371049/1000000)⟩⟩, ⟨.polynomial 53, [96, 5, 76], ⟨56, true, (167523/500000)⟩⟩, ⟨.polynomial 55, [91, 90, 24], ⟨245, true, (5601/15625)⟩⟩, ⟨.polynomial 1, [68, 9, 83], ⟨569, false, (61739/125000)⟩⟩, ⟨.polynomial 2, [69, 6, 23], ⟨379, false, (240431/500000)⟩⟩, ⟨.polynomial 56, [18, 86, 23], ⟨137, true, (2351/6250)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (2351/6250)⟩, ⟨379, false, (240431/500000)⟩, ⟨569, false, (61739/125000)⟩, ⟨245, true, (5601/15625)⟩, ⟨56, true, (167523/500000)⟩, ⟨37, true, (371049/1000000)⟩, ⟨34, true, (183641/500000)⟩, ⟨25, true, (42131/100000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨137, true, (2351/6250)⟩, ⟨379, false, (240431/500000)⟩, ⟨569, false, (61739/125000)⟩, ⟨245, true, (5601/15625)⟩, ⟨56, true, (167523/500000)⟩, ⟨37, true, (371049/1000000)⟩, ⟨34, true, (183641/500000)⟩, ⟨25, true, (42131/100000)⟩, ⟨357, true, (4151/25000)⟩, ⟨347, true, (90457/500000)⟩, ⟨67, true, (74523/500000)⟩, ⟨478, true, (1177/10000)⟩, ⟨356, true, (166077/1000000)⟩, ⟨468, true, (58417/500000)⟩, ⟨17, true, (110631/1000000)⟩, ⟨27, true, (23531/100000)⟩, ⟨136, true, (7079/62500)⟩, ⟨26, true, (68061/500000)⟩, ⟨679, true, (28213/200000)⟩, ⟨167, true, (21237/125000)⟩, ⟨157, true, (97007/1000000)⟩, ⟨279, false, (5353/10000)⟩, ⟨368, true, (63747/500000)⟩, ⟨135, false, (435853/500000)⟩, ⟨134, false, (4483/6250)⟩, ⟨13, true, (30931/250000)⟩, ⟨139, false, (38269/62500)⟩, ⟨45, true, (74617/250000)⟩, ⟨568, true, (45857/250000)⟩, ⟨168, true, (116951/1000000)⟩, ⟨139, true, (62801/500000)⟩, ⟨15, true, (30931/250000)⟩, ⟨345, true, (64147/500000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 22, 23, 24, 26, 29, 30, 31, 32, 33, 38, 39, 42, 43, 49, 50, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [16, 22, 29], ⟨138, true, (357709/1000000)⟩⟩, ⟨.polynomial 58, [54, 53, 19], ⟨379, true, (65413/200000)⟩⟩, ⟨.polynomial 75, [53, 51, 22], ⟨145, true, (283007/1000000)⟩⟩, ⟨.polynomial 5, [71, 33, 28, 57, 26], ⟨39, true, (99249/500000)⟩⟩, ⟨.polynomial 7, [72, 56, 0, 16, 41], ⟨36, true, (64747/500000)⟩⟩, ⟨.polynomial 60, [37, 4, 61, 60, 29], ⟨358, true, (76981/500000)⟩⟩, ⟨.polynomial 10, [61, 58, 18, 36, 43], ⟨136, true, (14177/125000)⟩⟩, ⟨.polynomial 11, [15, 59, 61, 60, 8], ⟨356, true, (83167/500000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (83167/500000)⟩, ⟨136, true, (14177/125000)⟩, ⟨358, true, (76981/500000)⟩, ⟨36, true, (64747/500000)⟩, ⟨39, true, (99249/500000)⟩, ⟨145, true, (283007/1000000)⟩, ⟨379, true, (65413/200000)⟩, ⟨138, true, (357709/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [14, 58, 35, 64, 42], ⟨48, true, (40467/200000)⟩⟩, ⟨.polynomial 12, [66, 59, 65, 6, 43], ⟨148, true, (215001/1000000)⟩⟩, ⟨.polynomial 77, [41, 18, 77, 65, 52], ⟨157, true, (48537/500000)⟩⟩, ⟨.polynomial 14, [79, 59, 42, 65, 34], ⟨59, true, (86271/500000)⟩⟩, ⟨.polynomial 15, [79, 66, 0, 20, 54], ⟨579, true, (53161/500000)⟩⟩, ⟨.polynomial 63, [68, 63, 7, 10, 49], ⟨345, true, (12881/100000)⟩⟩, ⟨.polynomial 17, [6, 1, 68, 61, 16], ⟨357, true, (2081/12500)⟩⟩, ⟨.polynomial 18, [40, 63, 81, 70, 41], ⟨15, true, (621/5000)⟩⟩]
def state37 : List Endpoint := [⟨15, true, (621/5000)⟩, ⟨357, true, (2081/12500)⟩, ⟨345, true, (12881/100000)⟩, ⟨579, true, (53161/500000)⟩, ⟨59, true, (86271/500000)⟩, ⟨157, true, (48537/500000)⟩, ⟨148, true, (215001/1000000)⟩, ⟨48, true, (40467/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [12, 64, 82, 70, 56], ⟨139, true, (125763/1000000)⟩⟩, ⟨.polynomial 78, [65, 22, 0, 84, 71, 31, 40], ⟨79, true, (141081/1000000)⟩⟩, ⟨.polynomial 82, [31, 25, 83, 21, 9, 78, 57], ⟨46, true, (121177/1000000)⟩⟩, ⟨.polynomial 66, [69, 83, 13, 80, 75, 79, 53], ⟨268, true, (103321/1000000)⟩⟩, ⟨.polynomial 68, [88, 69, 4, 29, 45, 71, 43], ⟨47, true, (113017/1000000)⟩⟩, ⟨.polynomial 83, [11, 6, 20, 72, 77, 10, 45], ⟨578, true, (108867/1000000)⟩⟩, ⟨.polynomial 69, [72, 22, 16, 71, 78, 11, 56], ⟨178, true, (95309/500000)⟩⟩, ⟨.polynomial 70, [78, 88, 7, 45, 48, 51, 65], ⟨168, true, (58797/500000)⟩⟩]
def state38 : List Endpoint := [⟨168, true, (58797/500000)⟩, ⟨178, true, (95309/500000)⟩, ⟨578, true, (108867/1000000)⟩, ⟨47, true, (113017/1000000)⟩, ⟨268, true, (103321/1000000)⟩, ⟨46, true, (121177/1000000)⟩, ⟨79, true, (141081/1000000)⟩, ⟨139, true, (125763/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 80, [10, 0, 21, 46, 79, 37, 48], ⟨568, true, (184463/1000000)⟩⟩, ⟨.polynomial 31, [20, 35, 78], ⟨37, true, (18577/50000)⟩⟩, ⟨.polynomial 32, [21, 91, 48], ⟨38, true, (87497/250000)⟩⟩, ⟨.polynomial 33, [6, 94, 78], ⟨45, true, (299017/1000000)⟩⟩, ⟨.polynomial 37, [51, 82, 63], ⟨139, false, (611113/1000000)⟩⟩, ⟨.polynomial 38, [21, 66, 81], ⟨569, false, (98731/200000)⟩⟩, ⟨.polynomial 40, [23, 83, 49], ⟨137, true, (47039/125000)⟩⟩, ⟨.polynomial 81, [82, 80, 20], ⟨145, true, (141537/500000)⟩⟩]
def state39 : List Endpoint := [⟨145, true, (141537/500000)⟩, ⟨137, true, (47039/125000)⟩, ⟨569, false, (98731/200000)⟩, ⟨139, false, (611113/1000000)⟩, ⟨45, true, (299017/1000000)⟩, ⟨38, true, (87497/250000)⟩, ⟨37, true, (18577/50000)⟩, ⟨568, true, (184463/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [79, 19, 50], ⟨569, true, (340387/1000000)⟩⟩, ⟨.polynomial 84, [48, 54], ⟨29, true, (5609/50000)⟩⟩, ⟨.polynomial 46, [18], ⟨13, true, (621/5000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (358463/500000)⟩⟩, ⟨.polynomial 48, [22], ⟨135, false, (87119/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 98, 18, 54, 10, 99, 93], ⟨368, true, (127637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [82, 97, 105, 53, 4, 76], ⟨279, false, (534889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [82, 19, 104, 56, 11, 42, 89], ⟨456, true, (86437/500000)⟩⟩]
def state40 : List Endpoint := [⟨456, true, (86437/500000)⟩, ⟨279, false, (534889/1000000)⟩, ⟨368, true, (127637/1000000)⟩, ⟨135, false, (87119/100000)⟩, ⟨134, false, (358463/500000)⟩, ⟨13, true, (621/5000)⟩, ⟨29, true, (5609/50000)⟩, ⟨569, true, (340387/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨456, true, (86437/500000)⟩, ⟨279, false, (534889/1000000)⟩, ⟨368, true, (127637/1000000)⟩, ⟨135, false, (87119/100000)⟩, ⟨134, false, (358463/500000)⟩, ⟨13, true, (621/5000)⟩, ⟨29, true, (5609/50000)⟩, ⟨569, true, (340387/1000000)⟩, ⟨137, true, (47039/125000)⟩, ⟨569, false, (98731/200000)⟩, ⟨139, false, (611113/1000000)⟩, ⟨45, true, (299017/1000000)⟩, ⟨37, true, (18577/50000)⟩, ⟨568, true, (184463/1000000)⟩, ⟨168, true, (58797/500000)⟩, ⟨178, true, (95309/500000)⟩, ⟨578, true, (108867/1000000)⟩, ⟨46, true, (121177/1000000)⟩, ⟨79, true, (141081/1000000)⟩, ⟨139, true, (125763/1000000)⟩, ⟨15, true, (621/5000)⟩, ⟨357, true, (2081/12500)⟩, ⟨345, true, (12881/100000)⟩, ⟨59, true, (86271/500000)⟩, ⟨148, true, (215001/1000000)⟩, ⟨356, true, (83167/500000)⟩, ⟨36, true, (64747/500000)⟩, ⟨39, true, (99249/500000)⟩, ⟨379, true, (65413/200000)⟩, ⟨56, true, (167523/500000)⟩, ⟨25, true, (42131/100000)⟩, ⟨347, true, (90457/500000)⟩, ⟨478, true, (1177/10000)⟩, ⟨17, true, (110631/1000000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 30, 32, 35, 36, 38, 44, 47, 49, 51, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [43, 21, 68, 12, 5, 3], ⟨137, false, (58969/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [44, 22, 69, 13, 21, 57], ⟨157, true, (48613/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [45, 23, 70, 14, 25, 57], ⟨579, true, (13301/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 5, 69, 29, 36, 11, 18], ⟨167, true, (171553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [46, 6, 70, 30, 22, 32, 51], ⟨679, true, (141481/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [43, 12, 58, 30, 75, 35, 11], ⟨26, true, (27557/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [44, 13, 59, 31, 75, 33], ⟨36, true, (64781/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [45, 14, 60, 32, 12, 27, 74], ⟨16, true, (110957/1000000)⟩⟩]
def state41 : List Endpoint := [⟨16, true, (110957/1000000)⟩, ⟨36, true, (64781/500000)⟩, ⟨26, true, (27557/200000)⟩, ⟨679, true, (141481/1000000)⟩, ⟨167, true, (171553/1000000)⟩, ⟨579, true, (13301/125000)⟩, ⟨157, true, (48613/500000)⟩, ⟨137, false, (58969/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [46, 15, 61, 33, 64, 27], ⟨136, true, (22699/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [47, 16, 62, 34, 12, 58], ⟨156, false, (550603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [48, 7, 38, 31, 80, 40, 16], ⟨27, true, (59961/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 8, 39, 32, 16, 31, 78], ⟨17, true, (1387/12500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [50, 9, 40, 33, 50], ⟨379, false, (480101/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 9, 67, 4, 70, 37, 45], ⟨468, true, (58497/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 9, 67, 68, 45, 48], ⟨346, true, (119333/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 10, 68, 69, 36, 70], ⟨356, true, (83341/500000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (83341/500000)⟩, ⟨346, true, (119333/1000000)⟩, ⟨468, true, (58497/500000)⟩, ⟨379, false, (480101/1000000)⟩, ⟨17, true, (1387/12500)⟩, ⟨27, true, (59961/250000)⟩, ⟨156, false, (550603/1000000)⟩, ⟨136, true, (22699/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 12, 64, 14, 67, 40, 2], ⟨478, true, (117843/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [54, 32, 33, 15, 46, 9, 83], ⟨67, true, (150299/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [27, 13, 15, 66, 40, 3, 52], ⟨347, true, (181541/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [28, 14, 16, 67, 3, 74], ⟨357, true, (166671/1000000)⟩⟩, ⟨.polynomial 52, [9, 88, 80], ⟨25, true, (106461/250000)⟩⟩, ⟨.polynomial 73, [14, 38, 6], ⟨34, true, (46259/125000)⟩⟩, ⟨.polynomial 74, [15, 4, 76], ⟨37, true, (372861/1000000)⟩⟩, ⟨.polynomial 53, [91, 5, 71], ⟨56, true, (336299/1000000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (336299/1000000)⟩, ⟨37, true, (372861/1000000)⟩, ⟨34, true, (46259/125000)⟩, ⟨25, true, (106461/250000)⟩, ⟨357, true, (166671/1000000)⟩, ⟨347, true, (181541/1000000)⟩, ⟨67, true, (150299/1000000)⟩, ⟨478, true, (117843/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 55, [86, 85, 24], ⟨245, true, (179437/500000)⟩⟩, ⟨.polynomial 1, [63, 9, 78], ⟨569, false, (493307/1000000)⟩⟩, ⟨.polynomial 2, [64, 6, 23], ⟨379, false, (47991/100000)⟩⟩, ⟨.polynomial 56, [18, 81, 23], ⟨137, true, (5907/15625)⟩⟩, ⟨.polynomial 57, [19, 30, 42], ⟨138, true, (179363/500000)⟩⟩, ⟨.polynomial 58, [83, 82, 24], ⟨379, true, (327481/1000000)⟩⟩, ⟨.polynomial 75, [82, 80, 28], ⟨145, true, (141613/500000)⟩⟩, ⟨.polynomial 5, [100, 50, 36, 86, 34], ⟨39, true, (199123/1000000)⟩⟩]
def state44 : List Endpoint := [⟨39, true, (199123/1000000)⟩, ⟨145, true, (141613/500000)⟩, ⟨379, true, (327481/1000000)⟩, ⟨138, true, (179363/500000)⟩, ⟨137, true, (5907/15625)⟩, ⟨379, false, (47991/100000)⟩, ⟨569, false, (493307/1000000)⟩, ⟨245, true, (179437/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨39, true, (199123/1000000)⟩, ⟨145, true, (141613/500000)⟩, ⟨379, true, (327481/1000000)⟩, ⟨138, true, (179363/500000)⟩, ⟨137, true, (5907/15625)⟩, ⟨379, false, (47991/100000)⟩, ⟨569, false, (493307/1000000)⟩, ⟨245, true, (179437/500000)⟩, ⟨56, true, (336299/1000000)⟩, ⟨37, true, (372861/1000000)⟩, ⟨34, true, (46259/125000)⟩, ⟨25, true, (106461/250000)⟩, ⟨357, true, (166671/1000000)⟩, ⟨347, true, (181541/1000000)⟩, ⟨67, true, (150299/1000000)⟩, ⟨478, true, (117843/1000000)⟩, ⟨356, true, (83341/500000)⟩, ⟨468, true, (58497/500000)⟩, ⟨17, true, (1387/12500)⟩, ⟨27, true, (59961/250000)⟩, ⟨26, true, (27557/200000)⟩, ⟨679, true, (141481/1000000)⟩, ⟨167, true, (171553/1000000)⟩, ⟨279, false, (534889/1000000)⟩, ⟨368, true, (127637/1000000)⟩, ⟨135, false, (87119/100000)⟩, ⟨134, false, (358463/500000)⟩, ⟨13, true, (621/5000)⟩, ⟨139, false, (611113/1000000)⟩, ⟨45, true, (299017/1000000)⟩, ⟨568, true, (184463/1000000)⟩, ⟨139, true, (125763/1000000)⟩, ⟨15, true, (621/5000)⟩, ⟨345, true, (12881/100000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 26, 27, 28, 33, 34, 35, 36, 37, 42, 43, 45, 51, 52, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 7, [69, 53, 0, 16, 38], ⟨36, true, (2028/15625)⟩⟩, ⟨.polynomial 60, [34, 4, 58, 57, 27], ⟨358, true, (77239/500000)⟩⟩, ⟨.polynomial 10, [58, 55, 18, 33, 40], ⟨136, true, (113553/1000000)⟩⟩, ⟨.polynomial 11, [15, 56, 58, 57, 8], ⟨356, true, (83393/500000)⟩⟩, ⟨.polynomial 61, [14, 55, 33, 61, 39], ⟨48, true, (4067/20000)⟩⟩, ⟨.polynomial 12, [63, 56, 62, 6, 40], ⟨148, true, (53767/250000)⟩⟩, ⟨.polynomial 77, [38, 18, 74, 62, 49], ⟨157, true, (97253/1000000)⟩⟩, ⟨.polynomial 14, [76, 56, 39, 62, 32], ⟨59, true, (5407/31250)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (5407/31250)⟩, ⟨157, true, (97253/1000000)⟩, ⟨148, true, (53767/250000)⟩, ⟨48, true, (4067/20000)⟩, ⟨356, true, (83393/500000)⟩, ⟨136, true, (113553/1000000)⟩, ⟨358, true, (77239/500000)⟩, ⟨36, true, (2028/15625)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 15, [76, 63, 0, 20, 51], ⟨579, true, (53269/500000)⟩⟩, ⟨.polynomial 63, [65, 60, 7, 10, 46], ⟨345, true, (2016/15625)⟩⟩, ⟨.polynomial 17, [6, 1, 65, 58, 16], ⟨357, true, (33371/200000)⟩⟩, ⟨.polynomial 18, [38, 60, 78, 67, 39], ⟨15, true, (62257/500000)⟩⟩, ⟨.polynomial 21, [12, 61, 79, 67, 53], ⟨139, true, (125851/1000000)⟩⟩, ⟨.polynomial 78, [62, 22, 0, 81, 68, 31, 38], ⟨79, true, (141629/1000000)⟩⟩, ⟨.polynomial 82, [31, 25, 80, 21, 9, 75, 54], ⟨46, true, (2441/20000)⟩⟩, ⟨.polynomial 66, [66, 80, 13, 77, 72, 76, 50], ⟨268, true, (51739/500000)⟩⟩]
def state46 : List Endpoint := [⟨268, true, (51739/500000)⟩, ⟨46, true, (2441/20000)⟩, ⟨79, true, (141629/1000000)⟩, ⟨139, true, (125851/1000000)⟩, ⟨15, true, (62257/500000)⟩, ⟨357, true, (33371/200000)⟩, ⟨345, true, (2016/15625)⟩, ⟨579, true, (53269/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 68, [85, 66, 4, 29, 43, 68, 41], ⟨47, true, (113289/1000000)⟩⟩, ⟨.polynomial 83, [11, 6, 20, 69, 74, 10, 43], ⟨578, true, (27301/250000)⟩⟩, ⟨.polynomial 69, [69, 22, 16, 68, 75, 11, 53], ⟨178, true, (191403/1000000)⟩⟩, ⟨.polynomial 70, [75, 85, 7, 43, 46, 49, 62], ⟨168, true, (117907/1000000)⟩⟩, ⟨.polynomial 80, [10, 0, 21, 44, 76, 37, 46], ⟨568, true, (2889/15625)⟩⟩, ⟨.polynomial 31, [20, 35, 75], ⟨37, true, (373091/1000000)⟩⟩, ⟨.polynomial 32, [21, 88, 46], ⟨38, true, (350429/1000000)⟩⟩, ⟨.polynomial 33, [6, 91, 75], ⟨45, true, (299289/1000000)⟩⟩]
def state47 : List Endpoint := [⟨45, true, (299289/1000000)⟩, ⟨38, true, (350429/1000000)⟩, ⟨37, true, (373091/1000000)⟩, ⟨568, true, (2889/15625)⟩, ⟨168, true, (117907/1000000)⟩, ⟨178, true, (191403/1000000)⟩, ⟨578, true, (27301/250000)⟩, ⟨47, true, (113289/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 37, [49, 79, 60], ⟨139, false, (610597/1000000)⟩⟩, ⟨.polynomial 38, [21, 63, 78], ⟨569, false, (493203/1000000)⟩⟩, ⟨.polynomial 40, [23, 80, 48], ⟨137, true, (189053/500000)⟩⟩, ⟨.polynomial 81, [79, 77, 20], ⟨145, true, (283253/1000000)⟩⟩, ⟨.polynomial 41, [76, 19, 49], ⟨569, true, (341019/1000000)⟩⟩, ⟨.polynomial 84, [48, 52], ⟨29, true, (57219/500000)⟩⟩, ⟨.polynomial 46, [18], ⟨13, true, (62257/500000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (716747/1000000)⟩⟩]
def state48 : List Endpoint := [⟨134, false, (716747/1000000)⟩, ⟨13, true, (62257/500000)⟩, ⟨29, true, (57219/500000)⟩, ⟨569, true, (341019/1000000)⟩, ⟨145, true, (283253/1000000)⟩, ⟨137, true, (189053/500000)⟩, ⟨569, false, (493203/1000000)⟩, ⟨139, false, (610597/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 48, [22], ⟨135, false, (13609/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 95, 18, 53, 10, 96, 90], ⟨368, true, (7981/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [79, 94, 102, 53, 4, 73], ⟨279, false, (106917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [79, 19, 101, 55, 11, 42, 86], ⟨456, true, (34609/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [79, 25, 104, 14, 5, 3], ⟨137, false, (294527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 26, 105, 15, 25, 93], ⟨157, true, (97339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [81, 27, 106, 16, 30, 93], ⟨579, true, (53287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [81, 5, 105, 38, 57, 12, 20], ⟨167, true, (172263/1000000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (172263/1000000)⟩, ⟨579, true, (53287/500000)⟩, ⟨157, true, (97339/1000000)⟩, ⟨137, false, (294527/500000)⟩, ⟨456, true, (34609/200000)⟩, ⟨279, false, (106917/200000)⟩, ⟨368, true, (7981/62500)⟩, ⟨135, false, (13609/15625)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨167, true, (172263/1000000)⟩, ⟨579, true, (53287/500000)⟩, ⟨157, true, (97339/1000000)⟩, ⟨137, false, (294527/500000)⟩, ⟨456, true, (34609/200000)⟩, ⟨279, false, (106917/200000)⟩, ⟨368, true, (7981/62500)⟩, ⟨135, false, (13609/15625)⟩, ⟨134, false, (716747/1000000)⟩, ⟨13, true, (62257/500000)⟩, ⟨29, true, (57219/500000)⟩, ⟨569, true, (341019/1000000)⟩, ⟨569, false, (493203/1000000)⟩, ⟨139, false, (610597/1000000)⟩, ⟨45, true, (299289/1000000)⟩, ⟨568, true, (2889/15625)⟩, ⟨168, true, (117907/1000000)⟩, ⟨178, true, (191403/1000000)⟩, ⟨578, true, (27301/250000)⟩, ⟨46, true, (2441/20000)⟩, ⟨79, true, (141629/1000000)⟩, ⟨139, true, (125851/1000000)⟩, ⟨15, true, (62257/500000)⟩, ⟨357, true, (33371/200000)⟩, ⟨345, true, (2016/15625)⟩, ⟨148, true, (53767/250000)⟩, ⟨356, true, (83393/500000)⟩, ⟨36, true, (2028/15625)⟩, ⟨39, true, (199123/1000000)⟩, ⟨379, true, (327481/1000000)⟩, ⟨56, true, (336299/1000000)⟩, ⟨25, true, (106461/250000)⟩, ⟨347, true, (181541/1000000)⟩, ⟨478, true, (117843/1000000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 34, 36, 39, 40, 42, 48, 51, 53, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [42, 6, 66, 27, 20, 29, 47], ⟨679, true, (5667/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [39, 12, 54, 27, 71, 32, 11], ⟨26, true, (138857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [40, 13, 55, 28, 71, 30], ⟨36, true, (6491/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [41, 14, 56, 29, 12, 25, 70], ⟨16, true, (27791/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [42, 15, 57, 30, 60, 25], ⟨136, true, (11359/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [43, 16, 58, 31, 12, 54], ⟨156, false, (137471/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 7, 35, 29, 76, 37, 16], ⟨27, true, (242507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 8, 36, 30, 16, 29, 74], ⟨17, true, (55583/500000)⟩⟩]
def state50 : List Endpoint := [⟨17, true, (55583/500000)⟩, ⟨27, true, (242507/1000000)⟩, ⟨156, false, (137471/250000)⟩, ⟨136, true, (11359/100000)⟩, ⟨16, true, (27791/250000)⟩, ⟨36, true, (6491/50000)⟩, ⟨26, true, (138857/1000000)⟩, ⟨679, true, (5667/40000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [46, 9, 37, 31, 46], ⟨379, false, (11989/25000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 9, 63, 4, 66, 34, 42], ⟨468, true, (58531/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 9, 63, 64, 42, 44], ⟨346, true, (119589/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 10, 64, 65, 34, 66], ⟨356, true, (166943/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 12, 60, 14, 63, 37, 2], ⟨478, true, (7369/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 30, 31, 15, 43, 9, 79], ⟨67, true, (30169/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [26, 13, 15, 62, 38, 3, 48], ⟨347, true, (90899/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [27, 14, 16, 63, 3, 70], ⟨357, true, (20867/125000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (20867/125000)⟩, ⟨347, true, (90899/500000)⟩, ⟨67, true, (30169/200000)⟩, ⟨478, true, (7369/62500)⟩, ⟨356, true, (166943/1000000)⟩, ⟨346, true, (119589/1000000)⟩, ⟨468, true, (58531/500000)⟩, ⟨379, false, (11989/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 52, [9, 84, 76], ⟨25, true, (428507/1000000)⟩⟩, ⟨.polynomial 73, [14, 36, 6], ⟨34, true, (371459/1000000)⟩⟩, ⟨.polynomial 74, [15, 4, 72], ⟨37, true, (74733/200000)⟩⟩, ⟨.polynomial 53, [87, 5, 67], ⟨56, true, (67369/200000)⟩⟩, ⟨.polynomial 55, [82, 81, 24], ⟨245, true, (71809/200000)⟩⟩, ⟨.polynomial 1, [59, 9, 74], ⟨569, false, (246523/500000)⟩⟩, ⟨.polynomial 2, [60, 6, 23], ⟨379, false, (479479/1000000)⟩⟩, ⟨.polynomial 56, [18, 77, 23], ⟨137, true, (378853/1000000)⟩⟩]
def state52 : List Endpoint := [⟨137, true, (378853/1000000)⟩, ⟨379, false, (479479/1000000)⟩, ⟨569, false, (246523/500000)⟩, ⟨245, true, (71809/200000)⟩, ⟨56, true, (67369/200000)⟩, ⟨37, true, (74733/200000)⟩, ⟨34, true, (371459/1000000)⟩, ⟨25, true, (428507/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 57, [19, 30, 40], ⟨138, true, (359193/1000000)⟩⟩, ⟨.polynomial 58, [79, 78, 24], ⟨379, true, (13107/40000)⟩⟩, ⟨.polynomial 75, [78, 76, 28], ⟨145, true, (283339/1000000)⟩⟩, ⟨.polynomial 5, [96, 48, 36, 82, 34], ⟨39, true, (49873/250000)⟩⟩, ⟨.polynomial 7, [97, 81, 0, 16, 66], ⟨36, true, (129943/1000000)⟩⟩, ⟨.polynomial 60, [53, 4, 86, 85, 37], ⟨358, true, (38677/250000)⟩⟩, ⟨.polynomial 10, [86, 83, 18, 51, 68], ⟨136, true, (7101/62500)⟩⟩, ⟨.polynomial 11, [15, 84, 86, 85, 8], ⟨356, true, (166987/1000000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (166987/1000000)⟩, ⟨136, true, (7101/62500)⟩, ⟨358, true, (38677/250000)⟩, ⟨36, true, (129943/1000000)⟩, ⟨39, true, (49873/250000)⟩, ⟨145, true, (283339/1000000)⟩, ⟨379, true, (13107/40000)⟩, ⟨138, true, (359193/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨356, true, (166987/1000000)⟩, ⟨136, true, (7101/62500)⟩, ⟨358, true, (38677/250000)⟩, ⟨36, true, (129943/1000000)⟩, ⟨39, true, (49873/250000)⟩, ⟨145, true, (283339/1000000)⟩, ⟨379, true, (13107/40000)⟩, ⟨138, true, (359193/1000000)⟩, ⟨137, true, (378853/1000000)⟩, ⟨569, false, (246523/500000)⟩, ⟨245, true, (71809/200000)⟩, ⟨56, true, (67369/200000)⟩, ⟨37, true, (74733/200000)⟩, ⟨34, true, (371459/1000000)⟩, ⟨25, true, (428507/1000000)⟩, ⟨357, true, (20867/125000)⟩, ⟨347, true, (90899/500000)⟩, ⟨67, true, (30169/200000)⟩, ⟨478, true, (7369/62500)⟩, ⟨468, true, (58531/500000)⟩, ⟨17, true, (55583/500000)⟩, ⟨27, true, (242507/1000000)⟩, ⟨26, true, (138857/1000000)⟩, ⟨679, true, (5667/40000)⟩, ⟨167, true, (172263/1000000)⟩, ⟨279, false, (106917/200000)⟩, ⟨368, true, (7981/62500)⟩, ⟨135, false, (13609/15625)⟩, ⟨134, false, (716747/1000000)⟩, ⟨13, true, (62257/500000)⟩, ⟨139, false, (610597/1000000)⟩, ⟨45, true, (299289/1000000)⟩, ⟨568, true, (2889/15625)⟩, ⟨15, true, (62257/500000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 30, 31, 32, 37, 38, 39, 40, 41, 45, 46, 47, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 61, [13, 51, 31, 57, 35], ⟨48, true, (101927/500000)⟩⟩, ⟨.polynomial 12, [59, 52, 58, 6, 36], ⟨148, true, (107551/500000)⟩⟩, ⟨.polynomial 77, [35, 17, 70, 58, 45], ⟨157, true, (97351/1000000)⟩⟩, ⟨.polynomial 14, [72, 52, 36, 58, 30], ⟨59, true, (43329/250000)⟩⟩, ⟨.polynomial 15, [72, 59, 0, 19, 47], ⟨579, true, (53323/500000)⟩⟩, ⟨.polynomial 63, [61, 56, 7, 10, 42], ⟨345, true, (129123/1000000)⟩⟩, ⟨.polynomial 17, [6, 1, 61, 54, 15], ⟨357, true, (167023/1000000)⟩⟩, ⟨.polynomial 18, [36, 56, 74, 63, 37], ⟨15, true, (124667/1000000)⟩⟩]
def state54 : List Endpoint := [⟨15, true, (124667/1000000)⟩, ⟨357, true, (167023/1000000)⟩, ⟨345, true, (129123/1000000)⟩, ⟨579, true, (53323/500000)⟩, ⟨59, true, (43329/250000)⟩, ⟨157, true, (97351/1000000)⟩, ⟨148, true, (107551/500000)⟩, ⟨48, true, (101927/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 21, [12, 57, 75, 63, 49], ⟨139, true, (125903/1000000)⟩⟩, ⟨.polynomial 78, [58, 21, 0, 77, 64, 29, 36], ⟨79, true, (887/6250)⟩⟩, ⟨.polynomial 82, [29, 24, 76, 20, 9, 71, 50], ⟨46, true, (122533/1000000)⟩⟩, ⟨.polynomial 66, [62, 76, 13, 73, 68, 72, 46], ⟨268, true, (25887/250000)⟩⟩, ⟨.polynomial 68, [81, 62, 4, 28, 41, 64, 39], ⟨47, true, (113419/1000000)⟩⟩, ⟨.polynomial 83, [11, 6, 20, 65, 70, 10, 41], ⟨578, true, (54681/500000)⟩⟩, ⟨.polynomial 69, [65, 22, 16, 64, 71, 11, 49], ⟨178, true, (191747/1000000)⟩⟩, ⟨.polynomial 70, [71, 81, 7, 41, 44, 47, 58], ⟨168, true, (23613/200000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (23613/200000)⟩, ⟨178, true, (191747/1000000)⟩, ⟨578, true, (54681/500000)⟩, ⟨47, true, (113419/1000000)⟩, ⟨268, true, (25887/250000)⟩, ⟨46, true, (122533/1000000)⟩, ⟨79, true, (887/6250)⟩, ⟨139, true, (125903/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 80, [10, 0, 21, 42, 72, 35, 44], ⟨568, true, (23137/125000)⟩⟩, ⟨.polynomial 31, [20, 34, 71], ⟨37, true, (93447/250000)⟩⟩, ⟨.polynomial 32, [21, 84, 44], ⟨38, true, (350639/1000000)⟩⟩, ⟨.polynomial 33, [6, 87, 71], ⟨45, true, (299419/1000000)⟩⟩, ⟨.polynomial 37, [47, 75, 56], ⟨139, false, (610383/1000000)⟩⟩, ⟨.polynomial 38, [21, 59, 74], ⟨569, false, (246501/500000)⟩⟩, ⟨.polynomial 40, [23, 76, 46], ⟨137, true, (378879/1000000)⟩⟩, ⟨.polynomial 81, [75, 73, 20], ⟨145, true, (283351/1000000)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (283351/1000000)⟩, ⟨137, true, (378879/1000000)⟩, ⟨569, false, (246501/500000)⟩, ⟨139, false, (610383/1000000)⟩, ⟨45, true, (299419/1000000)⟩, ⟨38, true, (350639/1000000)⟩, ⟨37, true, (93447/250000)⟩, ⟨568, true, (23137/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 41, [72, 19, 47], ⟨569, true, (341321/1000000)⟩⟩, ⟨.polynomial 84, [46, 50], ⟨29, true, (115781/1000000)⟩⟩, ⟨.polynomial 46, [18], ⟨13, true, (124667/1000000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (716649/1000000)⟩⟩, ⟨.polynomial 48, [22], ⟨135, false, (870877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 91, 18, 51, 10, 92, 86], ⟨368, true, (5109/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [75, 90, 98, 51, 4, 69], ⟨279, false, (133601/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 19, 97, 53, 11, 41, 82], ⟨456, true, (173121/1000000)⟩⟩]
def state57 : List Endpoint := [⟨456, true, (173121/1000000)⟩, ⟨279, false, (133601/250000)⟩, ⟨368, true, (5109/40000)⟩, ⟨135, false, (870877/1000000)⟩, ⟨134, false, (716649/1000000)⟩, ⟨13, true, (124667/1000000)⟩, ⟨29, true, (115781/1000000)⟩, ⟨569, true, (341321/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨456, true, (173121/1000000)⟩, ⟨279, false, (133601/250000)⟩, ⟨368, true, (5109/40000)⟩, ⟨135, false, (870877/1000000)⟩, ⟨134, false, (716649/1000000)⟩, ⟨13, true, (124667/1000000)⟩, ⟨29, true, (115781/1000000)⟩, ⟨569, true, (341321/1000000)⟩, ⟨137, true, (378879/1000000)⟩, ⟨569, false, (246501/500000)⟩, ⟨139, false, (610383/1000000)⟩, ⟨45, true, (299419/1000000)⟩, ⟨37, true, (93447/250000)⟩, ⟨568, true, (23137/125000)⟩, ⟨168, true, (23613/200000)⟩, ⟨178, true, (191747/1000000)⟩, ⟨578, true, (54681/500000)⟩, ⟨46, true, (122533/1000000)⟩, ⟨79, true, (887/6250)⟩, ⟨139, true, (125903/1000000)⟩, ⟨15, true, (124667/1000000)⟩, ⟨357, true, (167023/1000000)⟩, ⟨345, true, (129123/1000000)⟩, ⟨59, true, (43329/250000)⟩, ⟨148, true, (107551/500000)⟩, ⟨356, true, (166987/1000000)⟩, ⟨36, true, (129943/1000000)⟩, ⟨39, true, (49873/250000)⟩, ⟨379, true, (13107/40000)⟩, ⟨56, true, (67369/200000)⟩, ⟨25, true, (428507/1000000)⟩, ⟨347, true, (90899/500000)⟩, ⟨478, true, (7369/62500)⟩, ⟨17, true, (55583/500000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 30, 32, 35, 36, 38, 43, 46, 48, 50, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [43, 21, 68, 12, 5, 3], ⟨137, false, (117753/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [44, 22, 69, 13, 21, 57], ⟨157, true, (6087/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [45, 23, 70, 14, 25, 57], ⟨579, true, (106663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 5, 69, 29, 36, 11, 18], ⟨167, true, (172613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [46, 6, 70, 30, 22, 32, 51], ⟨679, true, (141773/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [43, 12, 58, 30, 75, 35, 11], ⟨26, true, (139489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [44, 13, 59, 31, 75, 33], ⟨36, true, (25991/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [45, 14, 60, 32, 12, 27, 74], ⟨16, true, (22253/200000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (22253/200000)⟩, ⟨36, true, (25991/200000)⟩, ⟨26, true, (139489/1000000)⟩, ⟨679, true, (141773/1000000)⟩, ⟨167, true, (172613/1000000)⟩, ⟨579, true, (106663/1000000)⟩, ⟨157, true, (6087/62500)⟩, ⟨137, false, (117753/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [46, 15, 61, 33, 64, 27], ⟨136, true, (22727/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [47, 16, 62, 34, 12, 58], ⟨156, false, (274781/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [48, 7, 38, 31, 80, 40, 16], ⟨27, true, (122027/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 8, 39, 32, 16, 31, 78], ⟨17, true, (55633/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [50, 9, 40, 33, 50], ⟨379, false, (479303/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 9, 67, 4, 70, 37, 45], ⟨468, true, (117093/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 9, 67, 68, 45, 48], ⟨346, true, (119703/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 10, 68, 69, 36, 70], ⟨356, true, (33413/200000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (33413/200000)⟩, ⟨346, true, (119703/1000000)⟩, ⟨468, true, (117093/1000000)⟩, ⟨379, false, (479303/1000000)⟩, ⟨17, true, (55633/500000)⟩, ⟨27, true, (122027/500000)⟩, ⟨156, false, (274781/500000)⟩, ⟨136, true, (22727/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 12, 64, 14, 67, 40, 2], ⟨478, true, (29483/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [54, 32, 33, 15, 46, 9, 83], ⟨67, true, (75543/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [27, 13, 15, 66, 40, 3, 52], ⟨347, true, (181913/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [28, 14, 16, 67, 3, 74], ⟨357, true, (167061/1000000)⟩⟩, ⟨.polynomial 52, [9, 88, 80], ⟨25, true, (215027/500000)⟩⟩, ⟨.polynomial 73, [14, 38, 6], ⟨34, true, (372191/1000000)⟩⟩, ⟨.polynomial 74, [15, 4, 76], ⟨37, true, (374041/1000000)⟩⟩, ⟨.polynomial 53, [91, 5, 71], ⟨56, true, (168543/500000)⟩⟩]
def state60 : List Endpoint := [⟨56, true, (168543/500000)⟩, ⟨37, true, (374041/1000000)⟩, ⟨34, true, (372191/1000000)⟩, ⟨25, true, (215027/500000)⟩, ⟨357, true, (167061/1000000)⟩, ⟨347, true, (181913/1000000)⟩, ⟨67, true, (75543/500000)⟩, ⟨478, true, (29483/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 55, [86, 85, 24], ⟨245, true, (359121/1000000)⟩⟩, ⟨.polynomial 1, [63, 9, 78], ⟨569, false, (123231/250000)⟩⟩, ⟨.polynomial 2, [64, 6, 23], ⟨379, false, (95853/200000)⟩⟩, ⟨.polynomial 56, [18, 81, 23], ⟨137, true, (23703/62500)⟩⟩, ⟨.polynomial 57, [19, 30, 42], ⟨138, true, (14377/40000)⟩⟩, ⟨.polynomial 58, [83, 82, 24], ⟨379, true, (327773/1000000)⟩⟩, ⟨.polynomial 75, [82, 80, 28], ⟨145, true, (4428/15625)⟩⟩, ⟨.polynomial 5, [100, 50, 36, 86, 34], ⟨39, true, (99839/500000)⟩⟩]
def state61 : List Endpoint := [⟨39, true, (99839/500000)⟩, ⟨145, true, (4428/15625)⟩, ⟨379, true, (327773/1000000)⟩, ⟨138, true, (14377/40000)⟩, ⟨137, true, (23703/62500)⟩, ⟨379, false, (95853/200000)⟩, ⟨569, false, (123231/250000)⟩, ⟨245, true, (359121/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨39, true, (99839/500000)⟩, ⟨145, true, (4428/15625)⟩, ⟨379, true, (327773/1000000)⟩, ⟨138, true, (14377/40000)⟩, ⟨137, true, (23703/62500)⟩, ⟨379, false, (95853/200000)⟩, ⟨569, false, (123231/250000)⟩, ⟨245, true, (359121/1000000)⟩, ⟨56, true, (168543/500000)⟩, ⟨37, true, (374041/1000000)⟩, ⟨34, true, (372191/1000000)⟩, ⟨25, true, (215027/500000)⟩, ⟨357, true, (167061/1000000)⟩, ⟨347, true, (181913/1000000)⟩, ⟨67, true, (75543/500000)⟩, ⟨478, true, (29483/250000)⟩, ⟨356, true, (33413/200000)⟩, ⟨468, true, (117093/1000000)⟩, ⟨17, true, (55633/500000)⟩, ⟨27, true, (122027/500000)⟩, ⟨26, true, (139489/1000000)⟩, ⟨679, true, (141773/1000000)⟩, ⟨167, true, (172613/1000000)⟩, ⟨279, false, (133601/250000)⟩, ⟨368, true, (5109/40000)⟩, ⟨135, false, (870877/1000000)⟩, ⟨134, false, (716649/1000000)⟩, ⟨13, true, (124667/1000000)⟩, ⟨139, false, (610383/1000000)⟩, ⟨45, true, (299419/1000000)⟩, ⟨568, true, (23137/125000)⟩, ⟨139, true, (125903/1000000)⟩, ⟨15, true, (124667/1000000)⟩, ⟨345, true, (129123/1000000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 26, 27, 28, 33, 34, 35, 36, 37, 42, 43, 45, 51, 52, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 7, [69, 53, 0, 16, 38], ⟨36, true, (4063/31250)⟩⟩, ⟨.polynomial 60, [34, 4, 58, 57, 27], ⟨358, true, (7741/50000)⟩⟩, ⟨.polynomial 10, [58, 55, 18, 33, 40], ⟨136, true, (7103/62500)⟩⟩, ⟨.polynomial 11, [15, 56, 58, 57, 8], ⟨356, true, (83543/500000)⟩⟩, ⟨.polynomial 61, [14, 55, 33, 61, 39], ⟨48, true, (51029/250000)⟩⟩, ⟨.polynomial 12, [63, 56, 62, 6, 40], ⟨148, true, (107559/500000)⟩⟩, ⟨.polynomial 77, [38, 18, 74, 62, 49], ⟨157, true, (48699/500000)⟩⟩, ⟨.polynomial 14, [76, 56, 39, 62, 32], ⟨59, true, (86729/500000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (86729/500000)⟩, ⟨157, true, (48699/500000)⟩, ⟨148, true, (107559/500000)⟩, ⟨48, true, (51029/250000)⟩, ⟨356, true, (83543/500000)⟩, ⟨136, true, (7103/62500)⟩, ⟨358, true, (7741/50000)⟩, ⟨36, true, (4063/31250)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 15, [76, 63, 0, 20, 51], ⟨579, true, (106697/1000000)⟩⟩, ⟨.polynomial 63, [65, 60, 7, 10, 46], ⟨345, true, (12917/100000)⟩⟩, ⟨.polynomial 17, [6, 1, 65, 58, 16], ⟨357, true, (2611/15625)⟩⟩, ⟨.polynomial 18, [38, 60, 78, 67, 39], ⟨15, true, (62367/500000)⟩⟩, ⟨.polynomial 21, [12, 61, 79, 67, 53], ⟨139, true, (125929/1000000)⟩⟩, ⟨.polynomial 78, [62, 22, 0, 81, 68, 31, 38], ⟨79, true, (71029/500000)⟩⟩, ⟨.polynomial 82, [31, 25, 80, 21, 9, 75, 54], ⟨46, true, (122803/1000000)⟩⟩, ⟨.polynomial 66, [66, 80, 13, 77, 72, 76, 50], ⟨268, true, (51791/500000)⟩⟩]
def state63 : List Endpoint := [⟨268, true, (51791/500000)⟩, ⟨46, true, (122803/1000000)⟩, ⟨79, true, (71029/500000)⟩, ⟨139, true, (125929/1000000)⟩, ⟨15, true, (62367/500000)⟩, ⟨357, true, (2611/15625)⟩, ⟨345, true, (12917/100000)⟩, ⟨579, true, (106697/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 68, [85, 66, 4, 29, 43, 68, 41], ⟨47, true, (113479/1000000)⟩⟩, ⟨.polynomial 83, [11, 6, 20, 69, 74, 10, 43], ⟨578, true, (54721/500000)⟩⟩, ⟨.polynomial 69, [69, 22, 16, 68, 75, 11, 53], ⟨178, true, (47979/250000)⟩⟩, ⟨.polynomial 70, [75, 85, 7, 43, 46, 49, 62], ⟨168, true, (5907/50000)⟩⟩, ⟨.polynomial 80, [10, 0, 21, 44, 76, 37, 46], ⟨568, true, (185193/1000000)⟩⟩, ⟨.polynomial 31, [20, 35, 75], ⟨37, true, (187051/500000)⟩⟩, ⟨.polynomial 32, [21, 88, 46], ⟨38, true, (350741/1000000)⟩⟩, ⟨.polynomial 33, [6, 91, 75], ⟨45, true, (299479/1000000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (299479/1000000)⟩, ⟨38, true, (350741/1000000)⟩, ⟨37, true, (187051/500000)⟩, ⟨568, true, (185193/1000000)⟩, ⟨168, true, (5907/50000)⟩, ⟨178, true, (47979/250000)⟩, ⟨578, true, (54721/500000)⟩, ⟨47, true, (113479/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 37, [49, 79, 60], ⟨139, false, (152571/250000)⟩⟩, ⟨.polynomial 38, [21, 63, 78], ⟨569, false, (492903/1000000)⟩⟩, ⟨.polynomial 40, [23, 80, 48], ⟨137, true, (379261/1000000)⟩⟩, ⟨.polynomial 81, [79, 77, 20], ⟨145, true, (141699/500000)⟩⟩, ⟨.polynomial 41, [76, 19, 49], ⟨569, true, (34147/100000)⟩⟩, ⟨.polynomial 84, [48, 52], ⟨29, true, (58281/500000)⟩⟩, ⟨.polynomial 46, [18], ⟨13, true, (62367/500000)⟩⟩, ⟨.polynomial 47, [3], ⟨134, false, (358301/500000)⟩⟩]
def state65 : List Endpoint := [⟨134, false, (358301/500000)⟩, ⟨13, true, (62367/500000)⟩, ⟨29, true, (58281/500000)⟩, ⟨569, true, (34147/100000)⟩, ⟨145, true, (141699/500000)⟩, ⟨137, true, (379261/1000000)⟩, ⟨569, false, (492903/1000000)⟩, ⟨139, false, (152571/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 48, [22], ⟨135, false, (87083/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [79, 95, 18, 53, 10, 96, 90], ⟨368, true, (127739/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [79, 94, 102, 53, 4, 73], ⟨279, false, (534299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [79, 19, 101, 55, 11, 42, 86], ⟨456, true, (43289/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [79, 25, 104, 14, 5, 3], ⟨137, false, (588627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [80, 26, 105, 15, 25, 93], ⟨157, true, (97417/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [81, 27, 106, 16, 30, 93], ⟨579, true, (53353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [81, 5, 105, 38, 57, 12, 20], ⟨167, true, (34557/200000)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (34557/200000)⟩, ⟨579, true, (53353/500000)⟩, ⟨157, true, (97417/1000000)⟩, ⟨137, false, (588627/1000000)⟩, ⟨456, true, (43289/250000)⟩, ⟨279, false, (534299/1000000)⟩, ⟨368, true, (127739/1000000)⟩, ⟨135, false, (87083/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨167, true, (34557/200000)⟩, ⟨579, true, (53353/500000)⟩, ⟨157, true, (97417/1000000)⟩, ⟨137, false, (588627/1000000)⟩, ⟨456, true, (43289/250000)⟩, ⟨279, false, (534299/1000000)⟩, ⟨368, true, (127739/1000000)⟩, ⟨135, false, (87083/100000)⟩, ⟨134, false, (358301/500000)⟩, ⟨13, true, (62367/500000)⟩, ⟨29, true, (58281/500000)⟩, ⟨569, true, (34147/100000)⟩, ⟨569, false, (492903/1000000)⟩, ⟨139, false, (152571/250000)⟩, ⟨45, true, (299479/1000000)⟩, ⟨568, true, (185193/1000000)⟩, ⟨168, true, (5907/50000)⟩, ⟨178, true, (47979/250000)⟩, ⟨578, true, (54721/500000)⟩, ⟨46, true, (122803/1000000)⟩, ⟨79, true, (71029/500000)⟩, ⟨139, true, (125929/1000000)⟩, ⟨15, true, (62367/500000)⟩, ⟨357, true, (2611/15625)⟩, ⟨345, true, (12917/100000)⟩, ⟨148, true, (107559/500000)⟩, ⟨356, true, (83543/500000)⟩, ⟨36, true, (4063/31250)⟩, ⟨39, true, (99839/500000)⟩, ⟨379, true, (327773/1000000)⟩, ⟨56, true, (168543/500000)⟩, ⟨25, true, (215027/500000)⟩, ⟨347, true, (181913/1000000)⟩, ⟨478, true, (29483/250000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 34, 36, 39, 40, 42, 48, 51, 53, 55, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [41, 6, 64, 27, 20, 29, 45], ⟨679, true, (141821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [39, 12, 52, 27, 69, 32, 11], ⟨26, true, (139857/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [40, 13, 53, 28, 69, 30], ⟨36, true, (65011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [41, 14, 54, 29, 12, 25, 68], ⟨16, true, (11131/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [42, 15, 55, 30, 58, 25], ⟨136, true, (113657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [43, 16, 56, 31, 12, 52], ⟨156, false, (109881/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [44, 7, 35, 29, 74, 37, 16], ⟨27, true, (244947/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 8, 36, 30, 16, 29, 72], ⟨17, true, (11131/100000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (11131/100000)⟩, ⟨27, true, (244947/1000000)⟩, ⟨156, false, (109881/200000)⟩, ⟨136, true, (113657/1000000)⟩, ⟨16, true, (11131/100000)⟩, ⟨36, true, (65011/500000)⟩, ⟨26, true, (139857/1000000)⟩, ⟨679, true, (141821/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [46, 9, 37, 31, 46], ⟨379, false, (479179/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 9, 61, 4, 64, 34, 42], ⟨468, true, (29277/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 9, 61, 62, 42, 44], ⟨346, true, (29939/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 10, 62, 63, 34, 64], ⟨356, true, (41781/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 12, 58, 14, 61, 37, 2], ⟨478, true, (58973/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 30, 31, 15, 43, 9, 77], ⟨67, true, (75599/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [26, 13, 15, 60, 38, 3, 48], ⟨347, true, (11373/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [27, 14, 16, 61, 3, 68], ⟨357, true, (83561/500000)⟩⟩]
def state68 : List Endpoint := [⟨357, true, (83561/500000)⟩, ⟨347, true, (11373/62500)⟩, ⟨67, true, (75599/500000)⟩, ⟨478, true, (58973/500000)⟩, ⟨356, true, (41781/250000)⟩, ⟨346, true, (29939/250000)⟩, ⟨468, true, (29277/250000)⟩, ⟨379, false, (479179/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 52, [9, 82, 74], ⟨25, true, (430947/1000000)⟩⟩, ⟨.polynomial 73, [14, 36, 6], ⟨34, true, (372581/1000000)⟩⟩, ⟨.polynomial 74, [15, 4, 70], ⟨37, true, (18711/50000)⟩⟩, ⟨.polynomial 53, [85, 5, 65], ⟨56, true, (168599/500000)⟩⟩, ⟨.polynomial 55, [80, 79, 24], ⟨245, true, (89789/250000)⟩⟩, ⟨.polynomial 1, [59, 9, 72], ⟨569, false, (98573/200000)⟩⟩, ⟨.polynomial 2, [60, 6, 23], ⟨379, false, (479161/1000000)⟩⟩, ⟨.polynomial 56, [18, 75, 23], ⟨137, true, (189721/500000)⟩⟩]
def state69 : List Endpoint := [⟨137, true, (189721/500000)⟩, ⟨379, false, (479161/1000000)⟩, ⟨569, false, (98573/200000)⟩, ⟨245, true, (89789/250000)⟩, ⟨56, true, (168599/500000)⟩, ⟨37, true, (18711/50000)⟩, ⟨34, true, (372581/1000000)⟩, ⟨25, true, (430947/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 57, [19, 30, 40], ⟨138, true, (22471/62500)⟩⟩, ⟨.polynomial 58, [77, 76, 24], ⟨379, true, (327821/1000000)⟩⟩, ⟨.polynomial 75, [76, 74, 28], ⟨145, true, (283417/1000000)⟩⟩, ⟨.polynomial 5, [94, 48, 36, 80, 34], ⟨39, true, (199763/1000000)⟩⟩, ⟨.polynomial 7, [95, 79, 0, 16, 66], ⟨36, true, (130051/1000000)⟩⟩, ⟨.polynomial 60, [53, 4, 84, 83, 37], ⟨358, true, (77437/500000)⟩⟩, ⟨.polynomial 10, [84, 81, 18, 51, 68], ⟨136, true, (1776/15625)⟩⟩, ⟨.polynomial 11, [15, 82, 84, 83, 8], ⟨356, true, (83567/500000)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (83567/500000)⟩, ⟨136, true, (1776/15625)⟩, ⟨358, true, (77437/500000)⟩, ⟨36, true, (130051/1000000)⟩, ⟨39, true, (199763/1000000)⟩, ⟨145, true, (283417/1000000)⟩, ⟨379, true, (327821/1000000)⟩, ⟨138, true, (22471/62500)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨356, true, (83567/500000)⟩, ⟨136, true, (1776/15625)⟩, ⟨358, true, (77437/500000)⟩, ⟨36, true, (130051/1000000)⟩, ⟨39, true, (199763/1000000)⟩, ⟨145, true, (283417/1000000)⟩, ⟨379, true, (327821/1000000)⟩, ⟨138, true, (22471/62500)⟩, ⟨137, true, (189721/500000)⟩, ⟨569, false, (98573/200000)⟩, ⟨245, true, (89789/250000)⟩, ⟨56, true, (168599/500000)⟩, ⟨37, true, (18711/50000)⟩, ⟨34, true, (372581/1000000)⟩, ⟨25, true, (430947/1000000)⟩, ⟨357, true, (83561/500000)⟩, ⟨347, true, (11373/62500)⟩, ⟨67, true, (75599/500000)⟩, ⟨478, true, (58973/500000)⟩, ⟨468, true, (29277/250000)⟩, ⟨17, true, (11131/100000)⟩, ⟨27, true, (244947/1000000)⟩, ⟨26, true, (139857/1000000)⟩, ⟨679, true, (141821/1000000)⟩, ⟨167, true, (34557/200000)⟩, ⟨279, false, (534299/1000000)⟩, ⟨368, true, (127739/1000000)⟩, ⟨135, false, (87083/100000)⟩, ⟨134, false, (358301/500000)⟩, ⟨13, true, (62367/500000)⟩, ⟨139, false, (152571/250000)⟩, ⟨45, true, (299479/1000000)⟩, ⟨568, true, (185193/1000000)⟩, ⟨15, true, (62367/500000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 30, 31, 32, 37, 38, 39, 40, 41, 45, 46, 47, 54, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [13, 49, 31, 55, 35], ⟨48, true, (204253/1000000)⟩⟩, ⟨.polynomial 12, [57, 50, 56, 6, 36], ⟨148, true, (107563/500000)⟩⟩, ⟨.polynomial 77, [35, 17, 68, 56, 44], ⟨157, true, (97419/1000000)⟩⟩, ⟨.polynomial 14, [70, 50, 36, 56, 30], ⟨59, true, (173521/1000000)⟩⟩, ⟨.polynomial 15, [70, 57, 0, 19, 46], ⟨579, true, (106721/1000000)⟩⟩, ⟨.polynomial 63, [59, 54, 7, 10, 42], ⟨345, true, (129193/1000000)⟩⟩, ⟨.polynomial 17, [6, 1, 59, 52, 15], ⟨357, true, (83571/500000)⟩⟩, ⟨.polynomial 18, [36, 54, 72, 61, 37], ⟨15, true, (24953/200000)⟩⟩]
def state71 : List Endpoint := [⟨15, true, (24953/200000)⟩, ⟨357, true, (83571/500000)⟩, ⟨345, true, (129193/1000000)⟩, ⟨579, true, (106721/1000000)⟩, ⟨59, true, (173521/1000000)⟩, ⟨157, true, (97419/1000000)⟩, ⟨148, true, (107563/500000)⟩, ⟨48, true, (204253/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 21, [12, 55, 73, 61, 48], ⟨139, true, (125941/1000000)⟩⟩, ⟨.polynomial 78, [56, 21, 0, 75, 62, 29, 36], ⟨79, true, (71061/500000)⟩⟩, ⟨.polynomial 82, [29, 24, 74, 20, 9, 69, 49], ⟨46, true, (24591/200000)⟩⟩, ⟨.polynomial 66, [60, 74, 13, 71, 66, 70, 46], ⟨268, true, (51799/500000)⟩⟩, ⟨.polynomial 68, [79, 60, 4, 28, 41, 62, 39], ⟨47, true, (113507/1000000)⟩⟩, ⟨.polynomial 83, [11, 6, 20, 63, 68, 10, 41], ⟨578, true, (109479/1000000)⟩⟩, ⟨.polynomial 69, [63, 22, 16, 62, 69, 11, 49], ⟨178, true, (191997/1000000)⟩⟩, ⟨.polynomial 70, [69, 79, 7, 41, 44, 47, 57], ⟨168, true, (59087/500000)⟩⟩]
def state72 : List Endpoint := [⟨168, true, (59087/500000)⟩, ⟨178, true, (191997/1000000)⟩, ⟨578, true, (109479/1000000)⟩, ⟨47, true, (113507/1000000)⟩, ⟨268, true, (51799/500000)⟩, ⟨46, true, (24591/200000)⟩, ⟨79, true, (71061/500000)⟩, ⟨139, true, (125941/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 31, [19, 33, 68], ⟨37, true, (374249/1000000)⟩⟩, ⟨.polynomial 32, [20, 81, 43], ⟨38, true, (35079/100000)⟩⟩, ⟨.polynomial 33, [5, 84, 68], ⟨45, true, (299507/1000000)⟩⟩, ⟨.polynomial 37, [46, 72, 55], ⟨139, false, (610237/1000000)⟩⟩, ⟨.polynomial 38, [20, 58, 71], ⟨569, false, (98571/200000)⟩⟩, ⟨.polynomial 40, [22, 73, 45], ⟨137, true, (379449/1000000)⟩⟩, ⟨.polynomial 81, [72, 70, 19], ⟨145, true, (283419/1000000)⟩⟩, ⟨.polynomial 41, [69, 18, 46], ⟨569, true, (170771/500000)⟩⟩]
def state73 : List Endpoint := [⟨569, true, (170771/500000)⟩, ⟨145, true, (283419/1000000)⟩, ⟨137, true, (379449/1000000)⟩, ⟨569, false, (98571/200000)⟩, ⟨139, false, (610237/1000000)⟩, ⟨45, true, (299507/1000000)⟩, ⟨38, true, (35079/100000)⟩, ⟨37, true, (374249/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 84, [45, 49], ⟨29, true, (58507/500000)⟩⟩, ⟨.polynomial 85, [36, 4], ⟨69, true, (21843/125000)⟩⟩, ⟨.polynomial 46, [18], ⟨13, true, (24953/200000)⟩⟩, ⟨.polynomial 47, [4], ⟨134, false, (716581/1000000)⟩⟩, ⟨.polynomial 48, [22], ⟨135, false, (870807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 89, 18, 51, 11, 90, 84], ⟨368, true, (25549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 18, 94, 52, 11, 40, 79], ⟨456, true, (173173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [73, 24, 97, 14, 4, 2], ⟨137, false, (588561/1000000)⟩⟩]
def state74 : List Endpoint := [⟨137, false, (588561/1000000)⟩, ⟨456, true, (173173/1000000)⟩, ⟨368, true, (25549/200000)⟩, ⟨135, false, (870807/1000000)⟩, ⟨134, false, (716581/1000000)⟩, ⟨13, true, (24953/200000)⟩, ⟨69, true, (21843/125000)⟩, ⟨29, true, (58507/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨137, false, (588561/1000000)⟩, ⟨456, true, (173173/1000000)⟩, ⟨368, true, (25549/200000)⟩, ⟨135, false, (870807/1000000)⟩, ⟨134, false, (716581/1000000)⟩, ⟨13, true, (24953/200000)⟩, ⟨69, true, (21843/125000)⟩, ⟨29, true, (58507/500000)⟩, ⟨569, true, (170771/500000)⟩, ⟨137, true, (379449/1000000)⟩, ⟨569, false, (98571/200000)⟩, ⟨139, false, (610237/1000000)⟩, ⟨45, true, (299507/1000000)⟩, ⟨37, true, (374249/1000000)⟩, ⟨168, true, (59087/500000)⟩, ⟨178, true, (191997/1000000)⟩, ⟨578, true, (109479/1000000)⟩, ⟨46, true, (24591/200000)⟩, ⟨79, true, (71061/500000)⟩, ⟨139, true, (125941/1000000)⟩, ⟨15, true, (24953/200000)⟩, ⟨357, true, (83571/500000)⟩, ⟨345, true, (129193/1000000)⟩, ⟨59, true, (173521/1000000)⟩, ⟨148, true, (107563/500000)⟩, ⟨356, true, (83567/500000)⟩, ⟨36, true, (130051/1000000)⟩, ⟨39, true, (199763/1000000)⟩, ⟨379, true, (327821/1000000)⟩, ⟨56, true, (168599/500000)⟩, ⟨25, true, (430947/1000000)⟩, ⟨347, true, (11373/62500)⟩, ⟨478, true, (58973/500000)⟩, ⟨17, true, (11131/100000)⟩, ⟨349, true, (54391/125000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 30, 32, 35, 36, 38, 43, 46, 48, 50, 52, 66, 67, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [41, 21, 63, 13, 20, 52], ⟨157, true, (24357/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [42, 22, 64, 14, 24, 52], ⟨579, true, (4269/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [43, 23, 65, 15, 64, 21, 47], ⟨179, true, (19299/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [43, 5, 64, 29, 36, 12, 18], ⟨167, true, (34573/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [44, 6, 65, 30, 22, 32, 47], ⟨679, true, (141843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [42, 13, 54, 30, 70, 35, 12], ⟨26, true, (140069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,3, false⟩, [43, 14, 55, 31, 70, 33], ⟨36, true, (65027/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [44, 15, 56, 32, 12, 27, 69], ⟨16, true, (111331/1000000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (111331/1000000)⟩, ⟨36, true, (65027/500000)⟩, ⟨26, true, (140069/1000000)⟩, ⟨679, true, (141843/1000000)⟩, ⟨167, true, (34573/200000)⟩, ⟨179, true, (19299/200000)⟩, ⟨579, true, (4269/40000)⟩, ⟨157, true, (24357/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [45, 16, 57, 33, 60, 27], ⟨136, true, (28417/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [46, 7, 37, 30, 74, 39, 16], ⟨27, true, (245459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 8, 38, 31, 15, 30, 72], ⟨17, true, (111331/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [48, 9, 39, 32, 48], ⟨379, false, (239561/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 8, 62, 3, 65, 36, 44], ⟨468, true, (23423/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [1, 8, 62, 63, 44, 47], ⟨346, true, (119781/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [2, 9, 63, 64, 35, 65], ⟨356, true, (10447/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [51, 30, 31, 14, 44, 7, 76], ⟨67, true, (151251/1000000)⟩⟩]
def state76 : List Endpoint := [⟨67, true, (151251/1000000)⟩, ⟨356, true, (10447/62500)⟩, ⟨346, true, (119781/1000000)⟩, ⟨468, true, (23423/200000)⟩, ⟨379, false, (239561/500000)⟩, ⟨17, true, (111331/1000000)⟩, ⟨27, true, (245459/1000000)⟩, ⟨136, true, (28417/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,4, false⟩, [26, 11, 14, 60, 38, 2, 50], ⟨347, true, (90997/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [27, 12, 15, 61, 2, 68], ⟨357, true, (167151/1000000)⟩⟩, ⟨.polynomial 52, [8, 81, 73], ⟨25, true, (431459/1000000)⟩⟩, ⟨.polynomial 73, [12, 36, 5], ⟨34, true, (37279/100000)⟩⟩, ⟨.polynomial 74, [13, 4, 70], ⟨37, true, (74861/200000)⟩⟩, ⟨.polynomial 54, [81, 77, 6], ⟨235, true, (5518/15625)⟩⟩, ⟨.polynomial 55, [79, 78, 23], ⟨245, true, (359173/1000000)⟩⟩, ⟨.polynomial 1, [60, 8, 72], ⟨569, false, (492837/1000000)⟩⟩]
def state77 : List Endpoint := [⟨569, false, (492837/1000000)⟩, ⟨245, true, (359173/1000000)⟩, ⟨235, true, (5518/15625)⟩, ⟨37, true, (74861/200000)⟩, ⟨34, true, (37279/100000)⟩, ⟨25, true, (431459/1000000)⟩, ⟨357, true, (167151/1000000)⟩, ⟨347, true, (90997/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 2, [61, 6, 22], ⟨379, false, (479113/1000000)⟩⟩, ⟨.polynomial 57, [16, 27, 39], ⟨138, true, (359587/1000000)⟩⟩, ⟨.polynomial 58, [76, 75, 21], ⟨379, true, (327843/1000000)⟩⟩, ⟨.polynomial 75, [75, 73, 26], ⟨145, true, (70857/250000)⟩⟩, ⟨.polynomial 86, [72, 26, 23], ⟨569, true, (5337/15625)⟩⟩, ⟨.polynomial 59, [94, 80, 56, 7, 70], ⟨239, true, (154123/1000000)⟩⟩, ⟨.polynomial 5, [94, 49, 35, 81, 33], ⟨39, true, (199803/1000000)⟩⟩, ⟨.polynomial 7, [95, 80, 0, 16, 68], ⟨36, true, (130067/1000000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (130067/1000000)⟩, ⟨39, true, (199803/1000000)⟩, ⟨239, true, (154123/1000000)⟩, ⟨569, true, (5337/15625)⟩, ⟨145, true, (70857/250000)⟩, ⟨379, true, (327843/1000000)⟩, ⟨138, true, (359587/1000000)⟩, ⟨379, false, (479113/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨36, true, (130067/1000000)⟩, ⟨39, true, (199803/1000000)⟩, ⟨239, true, (154123/1000000)⟩, ⟨569, true, (5337/15625)⟩, ⟨145, true, (70857/250000)⟩, ⟨379, true, (327843/1000000)⟩, ⟨138, true, (359587/1000000)⟩, ⟨379, false, (479113/1000000)⟩, ⟨569, false, (492837/1000000)⟩, ⟨245, true, (359173/1000000)⟩, ⟨235, true, (5518/15625)⟩, ⟨37, true, (74861/200000)⟩, ⟨34, true, (37279/100000)⟩, ⟨25, true, (431459/1000000)⟩, ⟨357, true, (167151/1000000)⟩, ⟨347, true, (90997/500000)⟩, ⟨67, true, (151251/1000000)⟩, ⟨468, true, (23423/200000)⟩, ⟨17, true, (111331/1000000)⟩, ⟨26, true, (140069/1000000)⟩, ⟨179, true, (19299/200000)⟩, ⟨368, true, (25549/200000)⟩, ⟨135, false, (870807/1000000)⟩, ⟨134, false, (716581/1000000)⟩, ⟨13, true, (24953/200000)⟩, ⟨69, true, (21843/125000)⟩, ⟨139, false, (610237/1000000)⟩, ⟨45, true, (299507/1000000)⟩, ⟨15, true, (24953/200000)⟩, ⟨345, true, (129193/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨359, false, (189/251)⟩, ⟨258, false, (52706729033/63001000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 26, 29, 34, 35, 36, 37, 38, 43, 44, 52, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 60, [29, 6, 48, 47, 23], ⟨358, true, (154899/1000000)⟩⟩, ⟨.polynomial 11, [15, 45, 47, 46, 8], ⟨356, true, (41789/250000)⟩⟩, ⟨.polynomial 61, [14, 44, 29, 50, 32], ⟨48, true, (8173/40000)⟩⟩, ⟨.polynomial 77, [31, 17, 61, 50, 39], ⟨157, true, (97429/1000000)⟩⟩, ⟨.polynomial 14, [63, 44, 32, 50, 26], ⟨59, true, (3471/20000)⟩⟩, ⟨.polynomial 15, [63, 51, 0, 19, 41], ⟨579, true, (106733/1000000)⟩⟩, ⟨.polynomial 63, [53, 48, 5, 10, 37], ⟨345, true, (129203/1000000)⟩⟩, ⟨.polynomial 17, [5, 1, 53, 46, 15], ⟨357, true, (4179/25000)⟩⟩]
def state79 : List Endpoint := [⟨357, true, (4179/25000)⟩, ⟨345, true, (129203/1000000)⟩, ⟨579, true, (106733/1000000)⟩, ⟨59, true, (3471/20000)⟩, ⟨157, true, (97429/1000000)⟩, ⟨48, true, (8173/40000)⟩, ⟨356, true, (41789/250000)⟩, ⟨358, true, (154899/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 18, [32, 48, 65, 55, 34], ⟨15, true, (124779/1000000)⟩⟩, ⟨.polynomial 21, [10, 49, 66, 55, 43], ⟨139, true, (62973/500000)⟩⟩, ⟨.polynomial 64, [64, 5, 15, 23, 12, 68, 46], ⟨279, true, (232979/1000000)⟩⟩, ⟨.polynomial 78, [51, 22, 1, 69, 57, 29, 33], ⟨79, true, (17769/125000)⟩⟩, ⟨.polynomial 82, [29, 25, 68, 21, 9, 63, 45], ⟨46, true, (769/6250)⟩⟩, ⟨.polynomial 66, [55, 68, 12, 65, 61, 64, 43], ⟨268, true, (51803/500000)⟩⟩, ⟨.polynomial 68, [73, 55, 5, 29, 38, 57, 36], ⟨47, true, (1419/12500)⟩⟩, ⟨.polynomial 87, [75, 18, 25, 40, 28, 59, 51], ⟨269, true, (38107/250000)⟩⟩]
def state80 : List Endpoint := [⟨269, true, (38107/250000)⟩, ⟨47, true, (1419/12500)⟩, ⟨268, true, (51803/500000)⟩, ⟨46, true, (769/6250)⟩, ⟨79, true, (17769/125000)⟩, ⟨279, true, (232979/1000000)⟩, ⟨139, true, (62973/500000)⟩, ⟨15, true, (124779/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨269, true, (38107/250000)⟩, ⟨47, true, (1419/12500)⟩, ⟨268, true, (51803/500000)⟩, ⟨46, true, (769/6250)⟩, ⟨79, true, (17769/125000)⟩, ⟨279, true, (232979/1000000)⟩, ⟨357, true, (4179/25000)⟩, ⟨345, true, (129203/1000000)⟩, ⟨579, true, (106733/1000000)⟩, ⟨59, true, (3471/20000)⟩, ⟨157, true, (97429/1000000)⟩, ⟨48, true, (8173/40000)⟩, ⟨356, true, (41789/250000)⟩, ⟨36, true, (130067/1000000)⟩, ⟨379, true, (327843/1000000)⟩, ⟨245, true, (359173/1000000)⟩, ⟨25, true, (431459/1000000)⟩, ⟨67, true, (151251/1000000)⟩, ⟨26, true, (140069/1000000)⟩, ⟨179, true, (19299/200000)⟩, ⟨368, true, (25549/200000)⟩, ⟨359, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 21, 25, 29, 32, 35, 36, 37, 48, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 88, [18, 40, 2], ⟨28, true, (13467/40000)⟩⟩, ⟨.polynomial 89, [24, 43, 7], ⟨37, false, (123267/200000)⟩⟩, ⟨.polynomial 31, [15, 19, 33], ⟨37, true, (187159/500000)⟩⟩, ⟨.polynomial 32, [16, 43, 23], ⟨38, true, (87703/250000)⟩⟩, ⟨.polynomial 33, [5, 46, 33], ⟨45, true, (936/3125)⟩⟩, ⟨.polynomial 35, [44, 41, 17], ⟨235, true, (88289/250000)⟩⟩, ⟨.polynomial 90, [41, 11, 14], ⟨259, true, (54089/125000)⟩⟩, ⟨.polynomial 38, [19, 28, 37], ⟨569, false, (492833/1000000)⟩⟩]
def state81 : List Endpoint := [⟨569, false, (492833/1000000)⟩, ⟨259, true, (54089/125000)⟩, ⟨235, true, (88289/250000)⟩, ⟨45, true, (936/3125)⟩, ⟨38, true, (87703/250000)⟩, ⟨37, true, (187159/500000)⟩, ⟨37, false, (123267/200000)⟩, ⟨28, true, (13467/40000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 81, [37, 35, 18], ⟨145, true, (283429/1000000)⟩⟩, ⟨.polynomial 48, [16], ⟨135, false, (870797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [34, 47, 13, 28, 6, 48, 43], ⟨368, true, (31937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,9, false⟩, [34, 17, 53, 8, 20, 43], ⟨579, true, (21347/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [34, 1, 52, 25, 16, 26, 37], ⟨679, true, (141853/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,5, true⟩, [34, 1, 27, 19, 34], ⟨357, false, (318411/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [35, 2, 28, 20, 35], ⟨379, false, (239547/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 2, 45, 46, 21, 47], ⟨356, true, (33433/200000)⟩⟩]
def state82 : List Endpoint := [⟨356, true, (33433/200000)⟩, ⟨379, false, (239547/500000)⟩, ⟨357, false, (318411/1000000)⟩, ⟨679, true, (141853/1000000)⟩, ⟨579, true, (21347/200000)⟩, ⟨368, true, (31937/250000)⟩, ⟨135, false, (870797/1000000)⟩, ⟨145, true, (283429/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,5, false⟩, [8, 3, 4, 42, 0, 48], ⟨357, true, (41791/250000)⟩⟩]
def state83 : List Endpoint := [⟨357, true, (41791/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[1]), ((-88289/250000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-54089/125000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((716571/1000000),[])]
def factor5 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-21347/200000),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-19299/200000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-33433/200000),[])]
def factor11 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-41791/250000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((318411/1000000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-38107/250000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-232979/1000000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-327843/1000000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,3,8,5) [6, 7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (-1,[4, 11]), (1,[0, 4]), (1,[10]), ((-93/125),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (3,8,5,9) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (1,[4, 13]), (-1,[2, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (3,8,7,9) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), ((-449/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation31
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (1338649/1000000)
end CoordinateRelation31
def factor31 : Polynomial := [((220/251),[2, 11]), ((116000899/251000000),[0, 2]), ((-116000899/251000000),[0, 10]), ((-1338649/1000000),[4, 11]), ((1338649/1000000),[10]), ((-1338649/1000000),[2])]
namespace CoordinateRelation32
def terms : SignedPoly := earSupportTerms (3,7,9,1,0) true (88209/62500)
end CoordinateRelation32
def factor32 : Polynomial := [((-795009/1000000),[2, 5]), ((795009/1000000),[0, 2]), ((-88209/62500),[0, 8]), ((88209/62500),[5, 8])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (130439241/100000000)
end CoordinateRelation33
def factor33 : Polynomial := [((870797/1000000),[2, 11]), ((-43359541/100000000),[5, 10]), ((43359541/100000000),[2, 5]), ((-130439241/100000000),[4, 11]), ((130439241/100000000),[10]), ((-130439241/100000000),[2])]
def factor34 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-13467/40000),[])]
def factor35 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-431459/1000000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-87703/250000),[])]
def factor37 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-8173/40000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [((640827/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨235, true, (88289/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((88289/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (54089/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((54089/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨359, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (283429/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((283429/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (21347/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((21347/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (19299/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((19299/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (33433/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((33433/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (41791/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((41791/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (318411/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((318411/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (38107/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((38107/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (232979/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((232979/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (327843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((327843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (0,3,8,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,9) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (342/625) (1338649/1000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (342/625) (936/3125) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (936/3125)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor31
    norm_num [CoordinateRelation31.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 7 9 1 0 true (229/400) (1553/5000) (3049/10000) (88209/62500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,7,9) true (229/400) (327843/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨379, true, (327843/1000000)⟩) (by decide +kernel)))
      (square_floor hs (7,9,1) true (1553/5000) (19299/200000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨179, true, (19299/200000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,0) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨19, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    have hU := hb (⟨37, false, (123267/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,7)) ≤ (((123267/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,1)) :=
      Bracket.read_sound (b := (0,3,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (5323/10000) (130439241/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (5323/10000) (283429/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (283429/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (870797/1000000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((870797/1000000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨28, true, (13467/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((13467/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (431459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((431459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (87703/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((87703/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (8173/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((8173/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (359173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((359173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((293357/1000000),(364519/1000000)), ((46079/250000),(46979/100000)), ((780049/1000000),(862313/1000000)), ((68909/125000),(383151/500000)), ((780049/1000000),(862313/1000000)), ((10037/12500),(437061/500000)), ((35007/100000),(70933/100000)), ((31/251),(241291/500000)), ((439401/1000000),(709331/1000000)), ((265753/500000),(8423/10000)), ((233733/250000),1), ((346947/1000000),(376129/1000000)), ((160133/1000000),(36499/200000)), ((34713/50000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(523339/1000000)), ((476661/1000000),(220/251)), ((23343/55000),(15979/20000)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((14519/62500),(752987/1000000)), ((31/251),(515841/1000000)), ((35657/250000),(75299/100000)), ((258709/500000),(220/251)), ((164127/250000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((611627/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(523339/1000000)⟩, ⟨0,2,true,(476661/1000000)⟩, ⟨1,4,true,(556217/1000000)⟩, ⟨1,12,false,(443783/1000000)⟩, ⟨2,10,true,(164127/250000)⟩, ⟨3,4,true,(780049/1000000)⟩, ⟨3,12,false,(36499/200000)⟩, ⟨4,3,false,(15979/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(523339/1000000)), ((476661/1000000),(220/251)), ((23343/55000),(15979/20000)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((241089/1000000),(70933/100000)), ((31/251),(515841/1000000)), ((78807/250000),(709331/1000000)), ((258709/500000),(214563/250000)), ((164127/250000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((611627/1000000),1)]
def cutGroup1 : List Cut := [⟨5,9,false,(214563/250000)⟩, ⟨6,8,true,(187603/1000000)⟩, ⟨7,6,true,(241089/1000000)⟩, ⟨8,6,false,(375181/500000)⟩, ⟨9,8,false,(93749/125000)⟩, ⟨10,6,false,(70933/100000)⟩, ⟨11,8,false,(709331/1000000)⟩, ⟨12,8,true,(78807/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(523339/1000000)), ((780049/1000000),(220/251)), ((23343/55000),(15979/20000)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((35007/100000),(70933/100000)), ((31/251),(241291/500000)), ((375537/1000000),(709331/1000000)), ((258709/500000),(8423/10000)), ((164127/250000),1), ((31/251),(31657/55000)), ((31/251),(36499/200000)), ((611627/1000000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(275933/1000000)⟩, ⟨14,8,true,(171599/500000)⟩, ⟨15,9,false,(8423/10000)⟩, ⟨16,7,false,(241291/500000)⟩, ⟨17,6,true,(37199/125000)⟩, ⟨18,6,true,(35007/100000)⟩, ⟨19,8,true,(375537/1000000)⟩, ⟨20,2,true,(780049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(364519/1000000)), ((31/251),(523339/1000000)), ((780049/1000000),(862313/1000000)), ((546327/1000000),(15979/20000)), ((780049/1000000),(862313/1000000)), ((158277/250000),(437061/500000)), ((35007/100000),(70933/100000)), ((31/251),(241291/500000)), ((375537/1000000),(709331/1000000)), ((258709/500000),(8423/10000)), ((164127/250000),1), ((31/251),(376129/1000000)), ((61949/500000),(36499/200000)), ((611627/1000000),1)]
def cutGroup3 : List Cut := [⟨21,2,false,(862313/1000000)⟩, ⟨21,3,true,(546327/1000000)⟩, ⟨21,11,false,(376129/1000000)⟩, ⟨22,4,false,(862313/1000000)⟩, ⟨23,5,false,(437061/500000)⟩, ⟨24,0,false,(364519/1000000)⟩, ⟨24,5,true,(158277/250000)⟩, ⟨24,12,true,(61949/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((8893/62500),(364519/1000000)), ((61949/500000),(523339/1000000)), ((780049/1000000),(862313/1000000)), ((546327/1000000),(15979/20000)), ((780049/1000000),(862313/1000000)), ((158277/250000),(437061/500000)), ((35007/100000),(70933/100000)), ((31/251),(241291/500000)), ((375537/1000000),(709331/1000000)), ((265753/500000),(8423/10000)), ((205657/250000),1), ((18793/125000),(376129/1000000)), ((61949/500000),(36499/200000)), ((34713/50000),1)]
def cutGroup4 : List Cut := [⟨25,1,true,(61949/500000)⟩, ⟨26,0,true,(8893/62500)⟩, ⟨26,11,true,(18793/125000)⟩, ⟨27,10,true,(724763/1000000)⟩, ⟨28,10,true,(798001/1000000)⟩, ⟨29,9,true,(265753/500000)⟩, ⟨30,13,true,(34713/50000)⟩, ⟨31,10,true,(205657/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((293357/1000000),(364519/1000000)), ((46079/250000),(523339/1000000)), ((780049/1000000),(862313/1000000)), ((68909/125000),(15979/20000)), ((780049/1000000),(862313/1000000)), ((158277/250000),(437061/500000)), ((35007/100000),(70933/100000)), ((31/251),(241291/500000)), ((439401/1000000),(709331/1000000)), ((265753/500000),(8423/10000)), ((233733/250000),1), ((346947/1000000),(376129/1000000)), ((61949/500000),(36499/200000)), ((34713/50000),1)]
def cutGroup5 : List Cut := [⟨32,8,true,(439401/1000000)⟩, ⟨33,10,true,(829423/1000000)⟩, ⟨34,0,true,(293357/1000000)⟩, ⟨34,10,true,(181389/200000)⟩, ⟨35,1,true,(46079/250000)⟩, ⟨36,10,true,(233733/250000)⟩, ⟨36,11,true,(346947/1000000)⟩, ⟨37,3,true,(68909/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨38,5,true,(10037/12500)⟩, ⟨38,12,true,(160133/1000000)⟩, ⟨0,1,false,(509157/1000000)⟩, ⟨39,1,false,(46979/100000)⟩, ⟨39,3,false,(383151/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state83, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor2.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor2 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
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
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  exact coordinate_false p hbox hs hstate83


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
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9))) : False := by
  have hbox := BoundsRpmmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmp
