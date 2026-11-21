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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmm

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmppmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-954186916899/13805000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((6461211324817/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((118042770769167/1380500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1942413105589/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((11501963297197/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-123188390137/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (3,7,9) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (21821036967/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21821036967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21821036967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (44447166223/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44447166223/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 4 5 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52698450049/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52698450049/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (138875499/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((138875499/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 4 9 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 2 8 true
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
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
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [98, 83, 95, 91, 25], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [94, 85, 93, 86, 27], ⟨89, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [99, 62, 97, 67, 18], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [96, 68, 0, 69, 29], ⟨289, true, (73633/250000)⟩⟩, ⟨.polynomial 4, [76, 69, 75, 70, 16], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [73, 66, 70, 69, 22], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [97, 60, 95, 62, 29], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 7, [96, 59, 95, 0, 29], ⟨389, true, (63177/500000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (63177/500000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨289, true, (73633/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨89, true, (125347/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 54, 60, 59, 15], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [4, 45, 74, 63, 20], ⟨248, true, (55797/500000)⟩⟩, ⟨.polynomial 10, [65, 46, 64, 49, 21], ⟨148, true, (172581/1000000)⟩⟩, ⟨.polynomial 11, [102, 74, 92, 85, 36], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [103, 45, 95, 64, 22], ⟨59, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [108, 52, 90, 82, 26], ⟨14, true, (59117/500000)⟩⟩, ⟨.polynomial 14, [13, 47, 91, 67, 21], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 15, [104, 51, 13, 69, 21], ⟨48, true, (129707/1000000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (129707/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (59117/500000)⟩, ⟨59, true, (103239/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (172581/1000000)⟩, ⟨248, true, (55797/500000)⟩, ⟨356, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 55, 93, 81, 35], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 17, [82, 44, 13, 54, 20], ⟨279, true, (130309/1000000)⟩⟩, ⟨.polynomial 18, [72, 5, 54, 109, 10, 105, 29], ⟨58, true, (142551/500000)⟩⟩, ⟨.polynomial 19, [58, 113, 2, 105, 84, 99, 35], ⟨69, true, (719/6250)⟩⟩, ⟨.polynomial 20, [10, 0, 56, 114, 85, 95, 32], ⟨46, true, (58943/500000)⟩⟩, ⟨.polynomial 21, [91, 96, 85, 5, 89, 2, 45], ⟨456, true, (56051/500000)⟩⟩, ⟨.polynomial 22, [49, 92, 58, 85, 59, 84, 36], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 23, [9, 11, 63, 114, 102, 79, 33], ⟨47, true, (104431/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (104431/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨456, true, (56051/500000)⟩, ⟨46, true, (58943/500000)⟩, ⟨69, true, (719/6250)⟩, ⟨58, true, (142551/500000)⟩, ⟨279, true, (130309/1000000)⟩, ⟨129, true, (55607/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 17, 99, 77, 102, 15, 46], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 25, [15, 71, 61, 98, 90, 72, 37], ⟨346, true, (2877/25000)⟩⟩, ⟨.polynomial 26, [122, 66, 89, 12, 107, 95, 31], ⟨27, true, (66379/500000)⟩⟩, ⟨.polynomial 27, [72, 60, 54, 80, 19, 61, 29], ⟨379, true, (50601/500000)⟩⟩, ⟨.polynomial 28, [19, 105, 110, 76, 118, 61, 50], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 29, [94, 104, 113, 87, 26, 67, 55], ⟨689, true, (72529/500000)⟩⟩, ⟨.polynomial 30, [99, 57, 69, 87, 13, 7, 45], ⟨178, true, (146959/1000000)⟩⟩, ⟨.polynomial 31, [122, 59, 16, 3, 30, 61, 41], ⟨79, true, (48671/500000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (48671/500000)⟩, ⟨178, true, (146959/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨169, true, (7037/62500)⟩, ⟨379, true, (50601/500000)⟩, ⟨27, true, (66379/500000)⟩, ⟨346, true, (2877/25000)⟩, ⟨168, true, (50033/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨79, true, (48671/500000)⟩, ⟨178, true, (146959/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨169, true, (7037/62500)⟩, ⟨27, true, (66379/500000)⟩, ⟨346, true, (2877/25000)⟩, ⟨168, true, (50033/500000)⟩, ⟨47, true, (104431/1000000)⟩, ⟨478, true, (6461/62500)⟩, ⟨456, true, (56051/500000)⟩, ⟨46, true, (58943/500000)⟩, ⟨279, true, (130309/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (59117/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (172581/1000000)⟩, ⟨248, true, (55797/500000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 104, 105, 107, 108, 109, 113, 114, 121, 122, 123, 126, 127, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 45, 63, 48, 19, 46, 23], ⟨379, true, (1511/12500)⟩⟩, ⟨.polynomial 33, [90, 11, 78], ⟨24, true, (151943/500000)⟩⟩, ⟨.polynomial 34, [6, 86, 75], ⟨25, true, (159379/500000)⟩⟩, ⟨.polynomial 35, [90, 13, 8], ⟨34, true, (162983/500000)⟩⟩, ⟨.polynomial 36, [11, 88, 63], ⟨45, true, (290431/1000000)⟩⟩, ⟨.polynomial 37, [12, 5, 59], ⟨49, true, (294773/1000000)⟩⟩, ⟨.polynomial 38, [86, 80, 24], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 39, [84, 81, 16], ⟨245, true, (149051/500000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (149051/500000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨49, true, (294773/1000000)⟩, ⟨45, true, (290431/1000000)⟩, ⟨34, true, (162983/500000)⟩, ⟨25, true, (159379/500000)⟩, ⟨24, true, (151943/500000)⟩, ⟨379, true, (1511/12500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 19, 56], ⟨259, true, (316309/1000000)⟩⟩, ⟨.polynomial 41, [24, 8, 57], ⟨359, true, (345023/1000000)⟩⟩, ⟨.polynomial 42, [75, 72, 16], ⟨138, true, (143033/500000)⟩⟩, ⟨.polynomial 43, [76, 72, 14], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 44, [20, 66, 57], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 45, [65, 62, 14], ⟨158, true, (332959/1000000)⟩⟩, ⟨.polynomial 46, [27], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 47, [75], ⟨134, false, (721/1000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨158, true, (332959/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (9331/31250)⟩, ⟨138, true, (143033/500000)⟩, ⟨359, true, (345023/1000000)⟩, ⟨259, true, (316309/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [82], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [61, 94, 27, 106, 60, 56], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 95, 28, 107, 104, 97, 85], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 92, 103, 23, 107, 12], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 91, 101, 109, 15, 12, 78], ⟨456, true, (158039/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 92, 102, 110, 35, 99, 37], ⟨146, true, (176487/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 93, 103, 111, 29, 98, 30], ⟨467, true, (131923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [65, 94, 104, 112, 17, 98, 10], ⟨469, true, (569/1600)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (569/1600)⟩, ⟨467, true, (131923/1000000)⟩, ⟨146, true, (176487/1000000)⟩, ⟨456, true, (158039/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 42, 109, 111, 107, 12, 75], ⟨169, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 84, 109, 32, 108, 80, 76], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [8, 76, 108, 110, 22, 95, 31], ⟨347, true, (37311/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [9, 77, 109, 111, 113, 46, 8], ⟨378, true, (143057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [65, 89, 48, 108, 98, 0, 73], ⟨678, true, (12469/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 8, 103, 106, 119, 43, 42], ⟨16, true, (123/1250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [66, 9, 104, 107, 105, 21], ⟨269, true, (34043/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 9, 96, 36, 122, 29, 121], ⟨26, true, (120201/1000000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (120201/1000000)⟩, ⟨269, true, (34043/250000)⟩, ⟨16, true, (123/1250)⟩, ⟨678, true, (12469/100000)⟩, ⟨378, true, (143057/1000000)⟩, ⟨347, true, (37311/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (79221/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 86, 31, 5, 17, 46, 115], ⟨17, true, (19659/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [63, 86, 98, 51, 16, 59], ⟨456, false, (428699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 86, 98, 14, 125, 31, 124], ⟨27, true, (164861/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [63, 41, 16, 100, 34, 9, 80], ⟨679, true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 11, 97, 101, 102, 26], ⟨356, true, (70021/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [64, 12, 98, 102, 104, 53, 24], ⟨468, true, (65097/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [65, 13, 99, 103, 57, 24, 85], ⟨568, true, (42159/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [66, 14, 100, 104, 68, 61], ⟨569, false, (24337/40000)⟩⟩]
def state8 : List Endpoint := [⟨569, false, (24337/40000)⟩, ⟨568, true, (42159/250000)⟩, ⟨468, true, (65097/500000)⟩, ⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (164861/1000000)⟩, ⟨456, false, (428699/1000000)⟩, ⟨17, true, (19659/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, false, (24337/40000)⟩, ⟨568, true, (42159/250000)⟩, ⟨468, true, (65097/500000)⟩, ⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (164861/1000000)⟩, ⟨456, false, (428699/1000000)⟩, ⟨17, true, (19659/200000)⟩, ⟨26, true, (120201/1000000)⟩, ⟨269, true, (34043/250000)⟩, ⟨16, true, (123/1250)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (569/1600)⟩, ⟨467, true, (131923/1000000)⟩, ⟨456, true, (158039/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (9331/31250)⟩, ⟨138, true, (143033/500000)⟩, ⟨379, true, (1511/12500)⟩, ⟨689, true, (72529/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (58943/500000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨248, true, (55797/500000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 27, 28, 29, 39, 42, 46, 50, 52, 53, 57, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 59, 62, 65, 28, 85, 10], ⟨67, true, (130729/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 5, 56, 58, 65, 3, 23], ⟨478, true, (64351/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [34, 56, 57, 58, 71, 26, 25], ⟨137, true, (171257/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [35, 57, 58, 59, 63, 30, 16], ⟨167, true, (5277/40000)⟩⟩, ⟨.polynomial 49, [81, 57], ⟨49, true, (322933/1000000)⟩⟩, ⟨.polynomial 50, [13, 33, 83], ⟨24, true, (331087/1000000)⟩⟩, ⟨.polynomial 51, [11, 90, 81], ⟨25, true, (350861/1000000)⟩⟩, ⟨.polynomial 52, [93, 89, 25], ⟨38, true, (304069/1000000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨25, true, (350861/1000000)⟩, ⟨24, true, (331087/1000000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨167, true, (5277/40000)⟩, ⟨137, true, (171257/500000)⟩, ⟨478, true, (64351/500000)⟩, ⟨67, true, (130729/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [92, 7, 65], ⟨56, true, (316729/1000000)⟩⟩, ⟨.polynomial 54, [90, 85, 12], ⟨235, true, (163021/500000)⟩⟩, ⟨.polynomial 55, [91, 19, 77], ⟨239, true, (80543/250000)⟩⟩, ⟨.polynomial 56, [89, 87, 27], ⟨245, true, (344039/1000000)⟩⟩, ⟨.polynomial 57, [90, 86, 27], ⟨247, true, (317923/1000000)⟩⟩, ⟨.polynomial 58, [89, 86, 14], ⟨258, true, (88659/250000)⟩⟩, ⟨.polynomial 59, [88, 87, 25], ⟨278, true, (31069/100000)⟩⟩, ⟨.polynomial 60, [88, 24, 41], ⟨289, true, (37423/100000)⟩⟩]
def state10 : List Endpoint := [⟨289, true, (37423/100000)⟩, ⟨278, true, (31069/100000)⟩, ⟨258, true, (88659/250000)⟩, ⟨247, true, (317923/1000000)⟩, ⟨245, true, (344039/1000000)⟩, ⟨239, true, (80543/250000)⟩, ⟨235, true, (163021/500000)⟩, ⟨56, true, (316729/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [33, 41, 71], ⟨359, true, (87541/250000)⟩⟩, ⟨.polynomial 62, [85, 35, 44], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 63, [86, 85, 31], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 64, [81, 80, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 65, [18, 81, 74], ⟨489, true, (157351/500000)⟩⟩, ⟨.polynomial 66, [80, 78, 17], ⟨156, true, (12717/40000)⟩⟩, ⟨.polynomial 67, [79, 77, 26], ⟨569, true, (71833/250000)⟩⟩, ⟨.polynomial 0, [112, 53, 111, 110, 75], ⟨13, true, (108073/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (108073/1000000)⟩, ⟨569, true, (71833/250000)⟩, ⟨156, true, (12717/40000)⟩, ⟨489, true, (157351/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [18, 53, 112, 101, 68], ⟨29, true, (57823/500000)⟩⟩, ⟨.polynomial 4, [105, 102, 14, 56, 66], ⟨234, true, (22931/200000)⟩⟩, ⟨.polynomial 68, [98, 8, 96, 95, 47], ⟨358, true, (71407/500000)⟩⟩, ⟨.polynomial 8, [96, 94, 10, 95, 64], ⟨356, true, (28147/200000)⟩⟩, ⟨.polynomial 69, [2, 92, 16, 98, 48], ⟨248, true, (139407/1000000)⟩⟩, ⟨.polynomial 70, [16, 8, 0, 90, 72], ⟨478, true, (6447/50000)⟩⟩, ⟨.polynomial 71, [101, 94, 100, 96, 50], ⟨148, true, (213783/1000000)⟩⟩, ⟨.polynomial 11, [118, 106, 115, 21, 83], ⟨357, true, (137483/1000000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨478, true, (6447/50000)⟩, ⟨248, true, (139407/1000000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨234, true, (22931/200000)⟩, ⟨29, true, (57823/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [101, 96, 5, 98, 65], ⟨345, true, (124369/1000000)⟩⟩, ⟨.polynomial 13, [121, 13, 116, 112, 75], ⟨14, true, (7653/62500)⟩⟩, ⟨.polynomial 14, [10, 92, 117, 103, 71], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 73, [113, 12, 111, 49, 41], ⟨269, true, (3487/25000)⟩⟩, ⟨.polynomial 16, [11, 16, 119, 113, 83], ⟨129, true, (14849/125000)⟩⟩, ⟨.polynomial 17, [114, 91, 21, 98, 71], ⟨279, true, (28163/200000)⟩⟩, ⟨.polynomial 19, [18, 46, 1, 66, 115, 48, 82], ⟨69, true, (33897/250000)⟩⟩, ⟨.polynomial 20, [10, 0, 18, 47, 116, 121, 80], ⟨46, true, (138359/1000000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (138359/1000000)⟩, ⟨69, true, (33897/250000)⟩, ⟨279, true, (28163/200000)⟩, ⟨129, true, (14849/125000)⟩, ⟨269, true, (3487/25000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (7653/62500)⟩, ⟨345, true, (124369/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨46, true, (138359/1000000)⟩, ⟨279, true, (28163/200000)⟩, ⟨269, true, (3487/25000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (7653/62500)⟩, ⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨478, true, (6447/50000)⟩, ⟨248, true, (139407/1000000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (12717/40000)⟩, ⟨489, true, (157351/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨278, true, (31069/100000)⟩, ⟨258, true, (88659/250000)⟩, ⟨247, true, (317923/1000000)⟩, ⟨245, true, (344039/1000000)⟩, ⟨56, true, (316729/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (350861/1000000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (171257/500000)⟩, ⟨67, true, (130729/1000000)⟩, ⟨569, false, (24337/40000)⟩, ⟨568, true, (42159/250000)⟩, ⟨27, true, (164861/1000000)⟩, ⟨17, true, (19659/200000)⟩, ⟨26, true, (120201/1000000)⟩, ⟨16, true, (123/1250)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (569/1600)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨379, true, (1511/12500)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 31, 32, 33, 35, 37, 39, 40, 41, 45, 47, 48, 50, 51, 52, 53, 54, 58, 59, 60, 61, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [67, 91, 16, 23, 18, 34, 51], ⟨69, true, (86823/500000)⟩⟩, ⟨.polynomial 75, [73, 88, 12, 85, 79, 83, 42], ⟨268, true, (99933/1000000)⟩⟩, ⟨.polynomial 23, [6, 8, 72, 94, 34, 7, 53], ⟨47, true, (10679/100000)⟩⟩, ⟨.polynomial 25, [12, 78, 17, 90, 86, 42, 56], ⟨346, true, (35417/250000)⟩⟩, ⟨.polynomial 76, [85, 18, 23, 75, 24, 73, 59], ⟨578, true, (20797/200000)⟩⟩, ⟨.polynomial 77, [77, 32, 16, 75, 83, 73, 46], ⟨178, true, (87883/500000)⟩⟩, ⟨.polynomial 78, [83, 94, 9, 45, 18, 36, 66], ⟨168, true, (1703/15625)⟩⟩, ⟨.polynomial 79, [14, 82, 24, 45, 85, 44, 49], ⟨689, true, (50369/250000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (50369/250000)⟩, ⟨168, true, (1703/15625)⟩, ⟨178, true, (87883/500000)⟩, ⟨578, true, (20797/200000)⟩, ⟨346, true, (35417/250000)⟩, ⟨47, true, (10679/100000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (86823/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [100, 44, 11, 51, 20, 73, 59], ⟨79, true, (59931/500000)⟩⟩, ⟨.polynomial 32, [86, 73, 26, 74, 20, 45, 54], ⟨379, true, (131461/1000000)⟩⟩, ⟨.polynomial 33, [43, 10, 94], ⟨24, true, (8789/25000)⟩⟩, ⟨.polynomial 35, [102, 11, 7], ⟨34, true, (373027/1000000)⟩⟩, ⟨.polynomial 80, [103, 11, 87], ⟨39, true, (179823/500000)⟩⟩, ⟨.polynomial 36, [10, 103, 86], ⟨45, true, (29279/100000)⟩⟩, ⟨.polynomial 38, [101, 96, 24], ⟨235, true, (65347/200000)⟩⟩, ⟨.polynomial 81, [102, 17, 90], ⟨239, true, (8137/25000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (8137/25000)⟩, ⟨235, true, (65347/200000)⟩, ⟨45, true, (29279/100000)⟩, ⟨39, true, (179823/500000)⟩, ⟨34, true, (373027/1000000)⟩, ⟨24, true, (8789/25000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨79, true, (59931/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 82, [96, 14, 51], ⟨278, true, (317623/1000000)⟩⟩, ⟨.polynomial 83, [15, 19, 9], ⟨289, true, (440889/1000000)⟩⟩, ⟨.polynomial 41, [24, 8, 83], ⟨359, true, (45243/125000)⟩⟩, ⟨.polynomial 42, [95, 58, 12], ⟨138, true, (320061/1000000)⟩⟩, ⟨.polynomial 44, [28, 89, 84], ⟨489, true, (15747/50000)⟩⟩, ⟨.polynomial 45, [89, 16, 15], ⟨158, true, (372751/1000000)⟩⟩, ⟨.polynomial 84, [17, 87, 86], ⟨589, true, (57997/200000)⟩⟩, ⟨.polynomial 46, [26], ⟨13, true, (21621/200000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (21621/200000)⟩, ⟨589, true, (57997/200000)⟩, ⟨158, true, (372751/1000000)⟩, ⟨489, true, (15747/50000)⟩, ⟨138, true, (320061/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨289, true, (440889/1000000)⟩, ⟨278, true, (317623/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [29], ⟨135, false, (875631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 109, 25, 58, 49, 111, 103], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 107, 116, 57, 118, 11], ⟨357, true, (137577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 25, 115, 60, 13, 49, 99], ⟨456, true, (168249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 26, 116, 61, 32, 113, 35], ⟨146, true, (23789/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 27, 117, 62, 26, 50, 37], ⟨467, true, (145529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 28, 118, 63, 56, 113, 9], ⟨469, true, (188787/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [92, 29, 119, 64, 22, 32, 95], ⟨679, true, (105389/1000000)⟩⟩]
def state17 : List Endpoint := [⟨679, true, (105389/1000000)⟩, ⟨469, true, (188787/500000)⟩, ⟨467, true, (145529/1000000)⟩, ⟨146, true, (23789/125000)⟩, ⟨456, true, (168249/1000000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 42, 55, 123, 121, 48, 99], ⟨169, true, (9193/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [92, 7, 121, 124, 65, 60, 27], ⟨167, true, (2348/15625)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [92, 107, 124, 31, 123, 49, 101], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [75, 101, 63, 125, 23, 40, 31], ⟨347, true, (165799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [76, 102, 64, 126, 60, 47, 10], ⟨378, true, (6183/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [94, 112, 39, 124, 20, 0, 101], ⟨678, true, (33037/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [94, 10, 120, 122, 131, 42, 41], ⟨16, true, (24751/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [81, 10, 115, 35, 133, 28, 132], ⟨26, true, (126351/1000000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (126351/1000000)⟩, ⟨16, true, (24751/250000)⟩, ⟨678, true, (33037/250000)⟩, ⟨378, true, (6183/40000)⟩, ⟨347, true, (165799/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (2348/15625)⟩, ⟨169, true, (9193/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨26, true, (126351/1000000)⟩, ⟨16, true, (24751/250000)⟩, ⟨678, true, (33037/250000)⟩, ⟨347, true, (165799/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (2348/15625)⟩, ⟨169, true, (9193/50000)⟩, ⟨679, true, (105389/1000000)⟩, ⟨469, true, (188787/500000)⟩, ⟨467, true, (145529/1000000)⟩, ⟨146, true, (23789/125000)⟩, ⟨456, true, (168249/1000000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (57997/200000)⟩, ⟨158, true, (372751/1000000)⟩, ⟨489, true, (15747/50000)⟩, ⟨138, true, (320061/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨289, true, (440889/1000000)⟩, ⟨239, true, (8137/25000)⟩, ⟨39, true, (179823/500000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨168, true, (1703/15625)⟩, ⟨178, true, (87883/500000)⟩, ⟨578, true, (20797/200000)⟩, ⟨346, true, (35417/250000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (86823/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (7653/62500)⟩, ⟨345, true, (124369/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (139407/1000000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨156, true, (12717/40000)⟩, ⟨139, true, (172221/500000)⟩, ⟨56, true, (316729/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (350861/1000000)⟩, ⟨137, true, (171257/500000)⟩, ⟨569, false, (24337/40000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 30, 33, 34, 35, 36, 38, 39, 43, 44, 45, 47, 49, 50, 51, 53, 56, 63, 64, 65, 67, 69, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [54, 69, 24, 3, 15, 32, 89], ⟨17, true, (99307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 39, 77, 37, 46, 52], ⟨456, false, (41657/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 70, 45, 14, 96, 44, 95], ⟨27, true, (38773/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [56, 68, 27, 15, 81, 75, 21], ⟨478, true, (2671/20000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 10, 79, 80, 81, 24], ⟨356, true, (71161/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 11, 80, 81, 83, 39, 23], ⟨468, true, (139193/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 12, 81, 82, 20, 73], ⟨156, false, (627057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [59, 13, 82, 83, 44, 24, 23], ⟨568, true, (193641/1000000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (193641/1000000)⟩, ⟨156, false, (627057/1000000)⟩, ⟨468, true, (139193/1000000)⟩, ⟨356, true, (71161/500000)⟩, ⟨478, true, (2671/20000)⟩, ⟨27, true, (38773/200000)⟩, ⟨456, false, (41657/100000)⟩, ⟨17, true, (99307/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [57, 72, 77, 4, 91, 29], ⟨279, true, (74801/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 14, 75, 77, 42, 88, 37], ⟨347, true, (34287/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 36, 37, 78, 50, 11, 98], ⟨67, true, (28119/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [55, 18, 76, 77, 83, 5, 29], ⟨478, true, (26797/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [59, 76, 77, 39, 104, 53, 35], ⟨37, true, (364761/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [60, 77, 78, 40, 90, 32, 52], ⟨137, true, (373923/1000000)⟩⟩, ⟨.polynomial 52, [105, 102, 27], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 53, [105, 4, 81], ⟨56, true, (65319/200000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (65319/200000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (373923/1000000)⟩, ⟨37, true, (364761/1000000)⟩, ⟨478, true, (26797/200000)⟩, ⟨67, true, (28119/200000)⟩, ⟨347, true, (34287/200000)⟩, ⟨279, true, (74801/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 54, [103, 98, 11], ⟨235, true, (164161/500000)⟩⟩, ⟨.polynomial 56, [101, 99, 28], ⟨245, true, (354249/1000000)⟩⟩, ⟨.polynomial 57, [102, 98, 27], ⟨247, true, (331529/1000000)⟩⟩, ⟨.polynomial 58, [101, 48, 11], ⟨258, true, (193287/500000)⟩⟩, ⟨.polynomial 59, [100, 49, 22], ⟨278, true, (325081/1000000)⟩⟩, ⟨.polynomial 85, [49, 97, 31], ⟨134, true, (21249/50000)⟩⟩, ⟨.polynomial 61, [34, 46, 87], ⟨359, true, (181019/500000)⟩⟩, ⟨.polynomial 62, [99, 36, 48], ⟨138, true, (4043/12500)⟩⟩]
def state21 : List Endpoint := [⟨138, true, (4043/12500)⟩, ⟨359, true, (181019/500000)⟩, ⟨134, true, (21249/50000)⟩, ⟨278, true, (325081/1000000)⟩, ⟨258, true, (193287/500000)⟩, ⟨247, true, (331529/1000000)⟩, ⟨245, true, (354249/1000000)⟩, ⟨235, true, (164161/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨138, true, (4043/12500)⟩, ⟨359, true, (181019/500000)⟩, ⟨134, true, (21249/50000)⟩, ⟨278, true, (325081/1000000)⟩, ⟨258, true, (193287/500000)⟩, ⟨247, true, (331529/1000000)⟩, ⟨245, true, (354249/1000000)⟩, ⟨235, true, (164161/500000)⟩, ⟨56, true, (65319/200000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (373923/1000000)⟩, ⟨37, true, (364761/1000000)⟩, ⟨478, true, (26797/200000)⟩, ⟨347, true, (34287/200000)⟩, ⟨279, true, (74801/500000)⟩, ⟨568, true, (193641/1000000)⟩, ⟨468, true, (139193/1000000)⟩, ⟨27, true, (38773/200000)⟩, ⟨456, false, (41657/100000)⟩, ⟨17, true, (99307/1000000)⟩, ⟨26, true, (126351/1000000)⟩, ⟨16, true, (24751/250000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (2348/15625)⟩, ⟨169, true, (9193/50000)⟩, ⟨679, true, (105389/1000000)⟩, ⟨469, true, (188787/500000)⟩, ⟨146, true, (23789/125000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨239, true, (8137/25000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨69, true, (86823/500000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨248, true, (139407/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 37, 38, 46, 48, 54, 55, 57, 59, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [65, 64, 24], ⟨139, true, (18493/50000)⟩⟩, ⟨.polynomial 64, [60, 59, 23], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 65, [14, 60, 55], ⟨489, true, (63997/200000)⟩⟩, ⟨.polynomial 66, [60, 58, 26], ⟨156, true, (21017/62500)⟩⟩, ⟨.polynomial 67, [59, 58, 29], ⟨569, true, (291389/1000000)⟩⟩, ⟨.polynomial 0, [87, 38, 86, 85, 56], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 4, [80, 77, 36, 41, 50], ⟨234, true, (31351/250000)⟩⟩, ⟨.polynomial 68, [41, 7, 74, 73, 44], ⟨358, true, (145309/1000000)⟩⟩]
def state22 : List Endpoint := [⟨358, true, (145309/1000000)⟩, ⟨234, true, (31351/250000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (291389/1000000)⟩, ⟨156, true, (21017/62500)⟩, ⟨489, true, (63997/200000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (18493/50000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 8, [74, 72, 9, 73, 50], ⟨356, true, (28467/200000)⟩⟩, ⟨.polynomial 69, [2, 70, 15, 76, 45], ⟨248, true, (9111/62500)⟩⟩, ⟨.polynomial 70, [15, 7, 0, 68, 56], ⟨478, true, (273/2000)⟩⟩, ⟨.polynomial 71, [13, 72, 78, 74, 47], ⟨148, true, (106977/500000)⟩⟩, ⟨.polynomial 11, [92, 81, 90, 19, 63], ⟨357, true, (137791/1000000)⟩⟩, ⟨.polynomial 72, [79, 74, 5, 76, 52], ⟨345, true, (62599/500000)⟩⟩, ⟨.polynomial 13, [95, 12, 91, 87, 59], ⟨14, true, (15377/125000)⟩⟩, ⟨.polynomial 14, [9, 71, 92, 81, 57], ⟨15, true, (10811/100000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (10811/100000)⟩, ⟨14, true, (15377/125000)⟩, ⟨345, true, (62599/500000)⟩, ⟨357, true, (137791/1000000)⟩, ⟨148, true, (106977/500000)⟩, ⟨478, true, (273/2000)⟩, ⟨248, true, (9111/62500)⟩, ⟨356, true, (28467/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [88, 11, 86, 42, 34], ⟨269, true, (149347/1000000)⟩⟩, ⟨.polynomial 20, [7, 49, 14, 37, 88, 93, 61], ⟨46, true, (37161/250000)⟩⟩, ⟨.polynomial 74, [74, 97, 17, 26, 19, 39, 47], ⟨69, true, (94381/500000)⟩⟩, ⟨.polynomial 75, [80, 94, 11, 91, 86, 89, 55], ⟨268, true, (100691/1000000)⟩⟩, ⟨.polynomial 23, [5, 7, 79, 100, 39, 6, 49], ⟨47, true, (53633/500000)⟩⟩, ⟨.polynomial 25, [11, 85, 18, 96, 92, 49, 65], ⟨346, true, (7279/50000)⟩⟩, ⟨.polynomial 76, [91, 19, 25, 82, 26, 80, 68], ⟨578, true, (109461/1000000)⟩⟩, ⟨.polynomial 77, [84, 33, 15, 82, 90, 80, 59], ⟨178, true, (18607/100000)⟩⟩]
def state24 : List Endpoint := [⟨178, true, (18607/100000)⟩, ⟨578, true, (109461/1000000)⟩, ⟨346, true, (7279/50000)⟩, ⟨47, true, (53633/500000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (94381/500000)⟩, ⟨46, true, (37161/250000)⟩, ⟨269, true, (149347/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [90, 100, 8, 52, 18, 39, 73], ⟨168, true, (9/80)⟩⟩, ⟨.polynomial 86, [11, 0, 88, 53, 91, 41, 62], ⟨568, true, (200511/1000000)⟩⟩, ⟨.polynomial 79, [14, 90, 26, 52, 93, 50, 63], ⟨689, true, (55173/250000)⟩⟩, ⟨.polynomial 31, [107, 49, 11, 58, 21, 81, 56], ⟨79, true, (123969/1000000)⟩⟩, ⟨.polynomial 32, [94, 81, 28, 82, 20, 50, 67], ⟨379, true, (418/3125)⟩⟩, ⟨.polynomial 33, [49, 11, 101], ⟨24, true, (73599/200000)⟩⟩, ⟨.polynomial 80, [109, 11, 94], ⟨39, true, (187381/500000)⟩⟩, ⟨.polynomial 36, [10, 109, 93], ⟨45, true, (146633/500000)⟩⟩]
def state25 : List Endpoint := [⟨45, true, (146633/500000)⟩, ⟨39, true, (187381/500000)⟩, ⟨24, true, (73599/200000)⟩, ⟨379, true, (418/3125)⟩, ⟨79, true, (123969/1000000)⟩, ⟨689, true, (55173/250000)⟩, ⟨568, true, (200511/1000000)⟩, ⟨168, true, (9/80)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 37, [11, 4, 90], ⟨49, true, (64847/200000)⟩⟩, ⟨.polynomial 38, [108, 103, 24], ⟨235, true, (65667/200000)⟩⟩, ⟨.polynomial 81, [109, 17, 98], ⟨239, true, (335347/1000000)⟩⟩, ⟨.polynomial 87, [105, 15, 9], ⟨258, true, (197101/500000)⟩⟩, ⟨.polynomial 88, [14, 101, 63], ⟨134, true, (107223/250000)⟩⟩, ⟨.polynomial 41, [24, 8, 91], ⟨359, true, (364551/1000000)⟩⟩, ⟨.polynomial 42, [103, 66, 13], ⟨138, true, (81737/250000)⟩⟩, ⟨.polynomial 44, [28, 97, 92], ⟨489, true, (129/400)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (129/400)⟩, ⟨138, true, (81737/250000)⟩, ⟨359, true, (364551/1000000)⟩, ⟨134, true, (107223/250000)⟩, ⟨258, true, (197101/500000)⟩, ⟨239, true, (335347/1000000)⟩, ⟨235, true, (65667/200000)⟩, ⟨49, true, (64847/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨489, true, (129/400)⟩, ⟨138, true, (81737/250000)⟩, ⟨359, true, (364551/1000000)⟩, ⟨134, true, (107223/250000)⟩, ⟨258, true, (197101/500000)⟩, ⟨239, true, (335347/1000000)⟩, ⟨235, true, (65667/200000)⟩, ⟨49, true, (64847/200000)⟩, ⟨45, true, (146633/500000)⟩, ⟨39, true, (187381/500000)⟩, ⟨24, true, (73599/200000)⟩, ⟨379, true, (418/3125)⟩, ⟨79, true, (123969/1000000)⟩, ⟨689, true, (55173/250000)⟩, ⟨568, true, (200511/1000000)⟩, ⟨168, true, (9/80)⟩, ⟨178, true, (18607/100000)⟩, ⟨578, true, (109461/1000000)⟩, ⟨346, true, (7279/50000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (94381/500000)⟩, ⟨46, true, (37161/250000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (15377/125000)⟩, ⟨345, true, (62599/500000)⟩, ⟨148, true, (106977/500000)⟩, ⟨478, true, (273/2000)⟩, ⟨248, true, (9111/62500)⟩, ⟨356, true, (28467/200000)⟩, ⟨156, true, (21017/62500)⟩, ⟨139, true, (18493/50000)⟩, ⟨247, true, (331529/1000000)⟩, ⟨245, true, (354249/1000000)⟩, ⟨56, true, (65319/200000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (373923/1000000)⟩, ⟨37, true, (364761/1000000)⟩, ⟨347, true, (34287/200000)⟩, ⟨279, true, (74801/500000)⟩, ⟨27, true, (38773/200000)⟩, ⟨17, true, (99307/1000000)⟩, ⟨26, true, (126351/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 31, 36, 39, 45, 46, 48, 49, 50, 51, 53, 54, 57, 59, 60, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 89, [31, 58], ⟨47, true, (107917/1000000)⟩⟩, ⟨.polynomial 46, [23], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 47, [5], ⟨145, false, (142777/250000)⟩⟩, ⟨.polynomial 48, [27], ⟨135, false, (437401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 82, 25, 45, 38, 84, 77], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 80, 89, 44, 91, 11], ⟨357, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 25, 88, 47, 14, 38, 73], ⟨456, true, (34049/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 26, 89, 48, 30, 86, 32], ⟨146, true, (191677/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (191677/1000000)⟩, ⟨456, true, (34049/200000)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨145, false, (142777/250000)⟩, ⟨13, true, (10811/100000)⟩, ⟨47, true, (107917/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 27, 90, 49, 7, 39, 34], ⟨467, true, (150321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [65, 28, 91, 50, 16, 86, 9], ⟨469, true, (95707/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [66, 29, 92, 51, 22, 48, 69], ⟨679, true, (107563/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 39, 44, 96, 94, 41, 73], ⟨169, true, (98081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 6, 96, 48, 95, 42, 74], ⟨179, true, (15297/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 8, 95, 98, 53, 48, 29], ⟨167, true, (157697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 7, 90, 92, 101, 37, 36], ⟨16, true, (49541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [67, 79, 53, 46, 42, 15], ⟨478, true, (137451/1000000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (137451/1000000)⟩, ⟨16, true, (49541/500000)⟩, ⟨167, true, (157697/1000000)⟩, ⟨179, true, (15297/125000)⟩, ⟨169, true, (98081/500000)⟩, ⟨679, true, (107563/1000000)⟩, ⟨469, true, (95707/250000)⟩, ⟨467, true, (150321/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [59, 8, 87, 34, 104, 26, 103], ⟨26, true, (12847/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 81, 28, 54, 15, 40, 100], ⟨17, true, (99479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 47, 89, 46, 60, 15], ⟨456, false, (408487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 82, 54, 13, 61, 62], ⟨347, false, (93393/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [68, 8, 90, 91, 92, 22], ⟨356, true, (71337/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [69, 9, 91, 92, 94, 46, 21], ⟨468, true, (28047/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [70, 10, 92, 93, 18, 84], ⟨156, false, (156613/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 10, 87, 88, 1, 38, 36], ⟨678, true, (67939/500000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (67939/500000)⟩, ⟨156, false, (156613/250000)⟩, ⟨468, true, (28047/200000)⟩, ⟨356, true, (71337/500000)⟩, ⟨347, false, (93393/200000)⟩, ⟨456, false, (408487/1000000)⟩, ⟨17, true, (99479/1000000)⟩, ⟨26, true, (12847/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [70, 83, 88, 8, 42, 19, 94], ⟨367, true, (103741/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 86, 88, 49, 28, 43], ⟨347, true, (43327/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 42, 43, 89, 59, 11, 108], ⟨67, true, (72789/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 86, 87, 44, 113, 61, 36], ⟨37, true, (18499/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 87, 88, 45, 100, 29, 58], ⟨137, true, (191503/500000)⟩⟩, ⟨.polynomial 52, [114, 111, 24], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 90, [29, 114, 98], ⟨45, true, (293917/1000000)⟩⟩, ⟨.polynomial 53, [115, 4, 92], ⟨56, true, (165789/500000)⟩⟩]
def state30 : List Endpoint := [⟨56, true, (165789/500000)⟩, ⟨45, true, (293917/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (191503/500000)⟩, ⟨37, true, (18499/50000)⟩, ⟨67, true, (72789/500000)⟩, ⟨347, true, (43327/250000)⟩, ⟨367, true, (103741/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨56, true, (165789/500000)⟩, ⟨45, true, (293917/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (191503/500000)⟩, ⟨37, true, (18499/50000)⟩, ⟨347, true, (43327/250000)⟩, ⟨367, true, (103741/1000000)⟩, ⟨678, true, (67939/500000)⟩, ⟨468, true, (28047/200000)⟩, ⟨356, true, (71337/500000)⟩, ⟨347, false, (93393/200000)⟩, ⟨456, false, (408487/1000000)⟩, ⟨17, true, (99479/1000000)⟩, ⟨26, true, (12847/100000)⟩, ⟨478, true, (137451/1000000)⟩, ⟨16, true, (49541/500000)⟩, ⟨167, true, (157697/1000000)⟩, ⟨179, true, (15297/125000)⟩, ⟨169, true, (98081/500000)⟩, ⟨679, true, (107563/1000000)⟩, ⟨469, true, (95707/250000)⟩, ⟨467, true, (150321/1000000)⟩, ⟨146, true, (191677/1000000)⟩, ⟨456, true, (34049/200000)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨47, true, (107917/1000000)⟩, ⟨258, true, (197101/500000)⟩, ⟨239, true, (335347/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨568, true, (200511/1000000)⟩, ⟨168, true, (9/80)⟩, ⟨346, true, (7279/50000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (94381/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (62599/500000)⟩, ⟨248, true, (9111/62500)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 36, 37, 43, 46, 47, 50, 51, 52, 54, 56, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [79, 74, 9], ⟨235, true, (164337/500000)⟩⟩, ⟨.polynomial 91, [80, 73, 7], ⟨237, true, (289741/1000000)⟩⟩, ⟨.polynomial 56, [78, 76, 25], ⟨245, true, (71249/200000)⟩⟩, ⟨.polynomial 57, [79, 75, 24], ⟨247, true, (336321/1000000)⟩⟩, ⟨.polynomial 59, [76, 39, 11], ⟨278, true, (329569/1000000)⟩⟩, ⟨.polynomial 85, [39, 74, 27], ⟨134, true, (430257/1000000)⟩⟩, ⟨.polynomial 61, [30, 37, 64], ⟨359, true, (45569/125000)⟩⟩, ⟨.polynomial 62, [76, 32, 40], ⟨138, true, (327403/1000000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (327403/1000000)⟩, ⟨359, true, (45569/125000)⟩, ⟨134, true, (430257/1000000)⟩, ⟨278, true, (329569/1000000)⟩, ⟨247, true, (336321/1000000)⟩, ⟨245, true, (71249/200000)⟩, ⟨237, true, (289741/1000000)⟩, ⟨235, true, (164337/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [77, 76, 26], ⟨139, true, (191081/500000)⟩⟩, ⟨.polynomial 64, [72, 71, 26], ⟨149, true, (38547/125000)⟩⟩, ⟨.polynomial 65, [24, 72, 67], ⟨489, true, (323451/1000000)⟩⟩, ⟨.polynomial 66, [72, 70, 27], ⟨156, true, (343697/1000000)⟩⟩, ⟨.polynomial 67, [71, 70, 31], ⟨569, true, (293563/1000000)⟩⟩, ⟨.polynomial 4, [91, 88, 43, 52, 61], ⟨234, true, (12941/100000)⟩⟩, ⟨.polynomial 68, [52, 6, 85, 84, 55], ⟨358, true, (146369/1000000)⟩⟩, ⟨.polynomial 69, [1, 80, 12, 86, 55], ⟨248, true, (147601/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (147601/1000000)⟩, ⟨358, true, (146369/1000000)⟩, ⟨234, true, (12941/100000)⟩, ⟨569, true, (293563/1000000)⟩, ⟨156, true, (343697/1000000)⟩, ⟨489, true, (323451/1000000)⟩, ⟨149, true, (38547/125000)⟩, ⟨139, true, (191081/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [12, 5, 0, 78, 66], ⟨478, true, (139773/1000000)⟩⟩, ⟨.polynomial 71, [11, 82, 88, 84, 57], ⟨148, true, (107779/500000)⟩⟩, ⟨.polynomial 11, [102, 91, 100, 17, 73], ⟨357, true, (68919/500000)⟩⟩, ⟨.polynomial 72, [89, 84, 4, 86, 62], ⟨345, true, (125551/1000000)⟩⟩, ⟨.polynomial 13, [105, 10, 101, 97, 69], ⟨14, true, (30793/250000)⟩⟩, ⟨.polynomial 73, [97, 8, 95, 41, 32], ⟨269, true, (153993/1000000)⟩⟩, ⟨.polynomial 92, [20, 84, 18, 53, 32], ⟨279, true, (154041/1000000)⟩⟩, ⟨.polynomial 20, [7, 59, 12, 36, 98, 103, 71], ⟨46, true, (2388/15625)⟩⟩]
def state33 : List Endpoint := [⟨46, true, (2388/15625)⟩, ⟨279, true, (154041/1000000)⟩, ⟨269, true, (153993/1000000)⟩, ⟨14, true, (30793/250000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨357, true, (68919/500000)⟩, ⟨148, true, (107779/500000)⟩, ⟨478, true, (139773/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [84, 107, 15, 24, 17, 39, 50], ⟨69, true, (49007/250000)⟩⟩, ⟨.polynomial 75, [90, 104, 10, 101, 96, 99, 65], ⟨268, true, (50507/500000)⟩⟩, ⟨.polynomial 25, [10, 94, 15, 105, 101, 51, 74], ⟨346, true, (73251/500000)⟩⟩, ⟨.polynomial 76, [100, 16, 22, 91, 56, 89, 77], ⟨578, true, (22223/200000)⟩⟩, ⟨.polynomial 77, [93, 31, 13, 91, 99, 89, 68], ⟨178, true, (189153/1000000)⟩⟩, ⟨.polynomial 78, [99, 109, 66, 54, 56, 61, 82], ⟨168, true, (28351/250000)⟩⟩, ⟨.polynomial 86, [10, 0, 97, 55, 100, 38, 71], ⟨568, true, (100951/500000)⟩⟩, ⟨.polynomial 79, [13, 99, 23, 51, 102, 49, 72], ⟨689, true, (226947/1000000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (226947/1000000)⟩, ⟨568, true, (100951/500000)⟩, ⟨168, true, (28351/250000)⟩, ⟨178, true, (189153/1000000)⟩, ⟨578, true, (22223/200000)⟩, ⟨346, true, (73251/500000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (49007/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨689, true, (226947/1000000)⟩, ⟨568, true, (100951/500000)⟩, ⟨168, true, (28351/250000)⟩, ⟨178, true, (189153/1000000)⟩, ⟨578, true, (22223/200000)⟩, ⟨346, true, (73251/500000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (49007/250000)⟩, ⟨46, true, (2388/15625)⟩, ⟨279, true, (154041/1000000)⟩, ⟨269, true, (153993/1000000)⟩, ⟨14, true, (30793/250000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨357, true, (68919/500000)⟩, ⟨148, true, (107779/500000)⟩, ⟨478, true, (139773/1000000)⟩, ⟨248, true, (147601/1000000)⟩, ⟨358, true, (146369/1000000)⟩, ⟨156, true, (343697/1000000)⟩, ⟨139, true, (191081/500000)⟩, ⟨138, true, (327403/1000000)⟩, ⟨247, true, (336321/1000000)⟩, ⟨245, true, (71249/200000)⟩, ⟨56, true, (165789/500000)⟩, ⟨45, true, (293917/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (191503/500000)⟩, ⟨37, true, (18499/50000)⟩, ⟨347, true, (43327/250000)⟩, ⟨356, true, (71337/500000)⟩, ⟨17, true, (99479/1000000)⟩, ⟨26, true, (12847/100000)⟩, ⟨179, true, (15297/125000)⟩, ⟨146, true, (191677/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨47, true, (107917/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 28, 29, 32, 33, 34, 35, 36, 37, 41, 44, 45, 49, 54, 57, 58, 59, 60, 63, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 31, [84, 32, 39, 38, 36, 58, 35], ⟨79, true, (125107/1000000)⟩⟩, ⟨.polynomial 32, [71, 58, 21, 59, 18, 33, 44], ⟨379, true, (26903/200000)⟩⟩, ⟨.polynomial 33, [33, 10, 78], ⟨24, true, (187151/500000)⟩⟩, ⟨.polynomial 80, [86, 10, 71], ⟨39, true, (95507/250000)⟩⟩, ⟨.polynomial 37, [41, 3, 66], ⟨49, true, (40753/125000)⟩⟩, ⟨.polynomial 81, [84, 15, 73], ⟨239, true, (339993/1000000)⟩⟩, ⟨.polynomial 87, [80, 12, 7], ⟨258, true, (98979/250000)⟩⟩, ⟨.polynomial 88, [12, 76, 40], ⟨134, true, (431179/1000000)⟩⟩]
def state35 : List Endpoint := [⟨134, true, (431179/1000000)⟩, ⟨258, true, (98979/250000)⟩, ⟨239, true, (339993/1000000)⟩, ⟨49, true, (40753/125000)⟩, ⟨39, true, (95507/250000)⟩, ⟨24, true, (187151/500000)⟩, ⟨379, true, (26903/200000)⟩, ⟨79, true, (125107/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [21, 6, 66], ⟨359, true, (365353/1000000)⟩⟩, ⟨.polynomial 42, [78, 43, 11], ⟨138, true, (328307/1000000)⟩⟩, ⟨.polynomial 44, [25, 72, 67], ⟨489, true, (325773/1000000)⟩⟩, ⟨.polynomial 89, [32, 67], ⟨47, true, (27369/250000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (568821/1000000)⟩⟩, ⟨.polynomial 48, [25], ⟨135, false, (874449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 90, 22, 45, 39, 92, 85], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 21, 95, 46, 39, 37, 80], ⟨456, true, (85397/500000)⟩⟩]
def state36 : List Endpoint := [⟨456, true, (85397/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (874449/1000000)⟩, ⟨145, false, (568821/1000000)⟩, ⟨47, true, (27369/250000)⟩, ⟨489, true, (325773/1000000)⟩, ⟨138, true, (328307/1000000)⟩, ⟨359, true, (365353/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 22, 96, 47, 27, 93, 30], ⟨146, true, (96233/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 23, 97, 48, 5, 38, 32], ⟨467, true, (15289/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 24, 98, 49, 13, 93, 7], ⟨469, true, (385313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [73, 25, 99, 50, 18, 28, 76], ⟨679, true, (108497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 49, 43, 103, 101, 39, 80], ⟨169, true, (20239/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 34, 103, 48, 102, 40, 81], ⟨179, true, (123681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 7, 102, 105, 52, 48, 25], ⟨167, true, (159779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 7, 97, 99, 108, 34, 62], ⟨16, true, (99103/1000000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (99103/1000000)⟩, ⟨167, true, (159779/1000000)⟩, ⟨179, true, (123681/1000000)⟩, ⟨169, true, (20239/100000)⟩, ⟨679, true, (108497/1000000)⟩, ⟨469, true, (385313/1000000)⟩, ⟨467, true, (15289/100000)⟩, ⟨146, true, (96233/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [74, 86, 33, 45, 40, 13], ⟨478, true, (17583/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 8, 94, 30, 111, 22, 110], ⟨26, true, (32321/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [73, 88, 24, 54, 62, 37, 107], ⟨17, true, (99531/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 45, 96, 56, 67, 14], ⟨456, false, (202513/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 89, 54, 41, 68, 69], ⟨347, false, (462551/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 8, 97, 98, 99, 20], ⟨356, true, (71391/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 9, 98, 99, 101, 44, 19], ⟨468, true, (35223/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [77, 10, 99, 100, 17, 91], ⟨156, false, (313097/500000)⟩⟩]
def state38 : List Endpoint := [⟨156, false, (313097/500000)⟩, ⟨468, true, (35223/250000)⟩, ⟨356, true, (71391/500000)⟩, ⟨347, false, (462551/1000000)⟩, ⟨456, false, (202513/500000)⟩, ⟨17, true, (99531/1000000)⟩, ⟨26, true, (32321/250000)⟩, ⟨478, true, (17583/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [77, 10, 94, 95, 1, 34, 32], ⟨678, true, (17207/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [77, 90, 95, 8, 38, 18, 101], ⟨367, true, (10387/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 93, 95, 46, 26, 39], ⟨347, true, (174053/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [78, 38, 39, 96, 58, 11, 115], ⟨67, true, (73787/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 93, 94, 40, 120, 61, 32], ⟨37, true, (371627/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 94, 95, 41, 107, 27, 56], ⟨137, true, (386041/1000000)⟩⟩, ⟨.polynomial 52, [121, 118, 23], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 90, [27, 121, 105], ⟨45, true, (73869/250000)⟩⟩]
def state39 : List Endpoint := [⟨45, true, (73869/250000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (386041/1000000)⟩, ⟨37, true, (371627/1000000)⟩, ⟨67, true, (73787/500000)⟩, ⟨347, true, (174053/1000000)⟩, ⟨367, true, (10387/100000)⟩, ⟨678, true, (17207/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨45, true, (73869/250000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (386041/1000000)⟩, ⟨37, true, (371627/1000000)⟩, ⟨67, true, (73787/500000)⟩, ⟨347, true, (174053/1000000)⟩, ⟨367, true, (10387/100000)⟩, ⟨678, true, (17207/125000)⟩, ⟨468, true, (35223/250000)⟩, ⟨356, true, (71391/500000)⟩, ⟨347, false, (462551/1000000)⟩, ⟨456, false, (202513/500000)⟩, ⟨17, true, (99531/1000000)⟩, ⟨26, true, (32321/250000)⟩, ⟨478, true, (17583/125000)⟩, ⟨16, true, (99103/1000000)⟩, ⟨167, true, (159779/1000000)⟩, ⟨179, true, (123681/1000000)⟩, ⟨169, true, (20239/100000)⟩, ⟨679, true, (108497/1000000)⟩, ⟨469, true, (385313/1000000)⟩, ⟨467, true, (15289/100000)⟩, ⟨146, true, (96233/500000)⟩, ⟨456, true, (85397/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (874449/1000000)⟩, ⟨47, true, (27369/250000)⟩, ⟨359, true, (365353/1000000)⟩, ⟨258, true, (98979/250000)⟩, ⟨239, true, (339993/1000000)⟩, ⟨379, true, (26903/200000)⟩, ⟨568, true, (100951/500000)⟩, ⟨168, true, (28351/250000)⟩, ⟨346, true, (73251/500000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (49007/250000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨248, true, (147601/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 33, 34, 38, 41, 42, 45, 46, 47, 52, 56, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [82, 4, 59], ⟨56, true, (166787/500000)⟩⟩, ⟨.polynomial 54, [80, 75, 10], ⟨235, true, (164391/500000)⟩⟩, ⟨.polynomial 91, [81, 74, 8], ⟨237, true, (28987/100000)⟩⟩, ⟨.polynomial 56, [79, 77, 26], ⟨245, true, (178397/500000)⟩⟩, ⟨.polynomial 57, [80, 76, 25], ⟨247, true, (33889/100000)⟩⟩, ⟨.polynomial 59, [77, 39, 12], ⟨278, true, (33167/100000)⟩⟩, ⟨.polynomial 85, [39, 75, 28], ⟨134, true, (13499/31250)⟩⟩, ⟨.polynomial 93, [12, 37, 69], ⟨349, true, (12549/31250)⟩⟩]
def state40 : List Endpoint := [⟨349, true, (12549/31250)⟩, ⟨134, true, (13499/31250)⟩, ⟨278, true, (33167/100000)⟩, ⟨247, true, (33889/100000)⟩, ⟨245, true, (178397/500000)⟩, ⟨237, true, (28987/100000)⟩, ⟨235, true, (164391/500000)⟩, ⟨56, true, (166787/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [77, 32, 40], ⟨138, true, (328369/1000000)⟩⟩, ⟨.polynomial 63, [78, 77, 27], ⟨139, true, (38839/100000)⟩⟩, ⟨.polynomial 64, [73, 72, 27], ⟨149, true, (309681/1000000)⟩⟩, ⟨.polynomial 65, [25, 73, 68], ⟨489, true, (40833/125000)⟩⟩, ⟨.polynomial 66, [73, 71, 28], ⟨156, true, (345779/1000000)⟩⟩, ⟨.polynomial 67, [72, 71, 32], ⟨569, true, (294497/1000000)⟩⟩, ⟨.polynomial 4, [92, 89, 43, 51, 62], ⟨234, true, (130891/1000000)⟩⟩, ⟨.polynomial 68, [51, 6, 86, 85, 56], ⟨358, true, (146697/1000000)⟩⟩]
def state41 : List Endpoint := [⟨358, true, (146697/1000000)⟩, ⟨234, true, (130891/1000000)⟩, ⟨569, true, (294497/1000000)⟩, ⟨156, true, (345779/1000000)⟩, ⟨489, true, (40833/125000)⟩, ⟨149, true, (309681/1000000)⟩, ⟨139, true, (38839/100000)⟩, ⟨138, true, (328369/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 94, [87, 6, 8, 7, 57], ⟨389, true, (46597/200000)⟩⟩, ⟨.polynomial 69, [2, 82, 13, 88, 57], ⟨248, true, (148217/1000000)⟩⟩, ⟨.polynomial 70, [13, 6, 0, 80, 68], ⟨478, true, (35507/250000)⟩⟩, ⟨.polynomial 71, [12, 84, 90, 86, 59], ⟨148, true, (108039/500000)⟩⟩, ⟨.polynomial 11, [104, 93, 102, 18, 75], ⟨357, true, (137853/1000000)⟩⟩, ⟨.polynomial 72, [91, 86, 5, 88, 64], ⟨345, true, (6283/50000)⟩⟩, ⟨.polynomial 13, [107, 11, 103, 99, 71], ⟨14, true, (123391/1000000)⟩⟩, ⟨.polynomial 73, [99, 9, 97, 43, 34], ⟨269, true, (78047/500000)⟩⟩]
def state42 : List Endpoint := [⟨269, true, (78047/500000)⟩, ⟨14, true, (123391/1000000)⟩, ⟨345, true, (6283/50000)⟩, ⟨357, true, (137853/1000000)⟩, ⟨148, true, (108039/500000)⟩, ⟨478, true, (35507/250000)⟩, ⟨248, true, (148217/1000000)⟩, ⟨389, true, (46597/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 92, [21, 86, 19, 54, 34], ⟨279, true, (156833/1000000)⟩⟩, ⟨.polynomial 20, [7, 60, 13, 38, 100, 105, 73], ⟨46, true, (19371/125000)⟩⟩, ⟨.polynomial 74, [86, 109, 16, 25, 53, 41, 51], ⟨69, true, (39891/200000)⟩⟩, ⟨.polynomial 75, [92, 106, 11, 103, 98, 101, 67], ⟨268, true, (101113/1000000)⟩⟩, ⟨.polynomial 25, [10, 96, 16, 107, 103, 52, 76], ⟨346, true, (146957/1000000)⟩⟩, ⟨.polynomial 76, [102, 17, 23, 93, 57, 91, 79], ⟨578, true, (5593/50000)⟩⟩, ⟨.polynomial 95, [101, 47, 18, 32, 13, 93, 77], ⟨178, true, (95207/500000)⟩⟩, ⟨.polynomial 78, [101, 111, 70, 55, 69, 62, 84], ⟨168, true, (113583/1000000)⟩⟩]
def state43 : List Endpoint := [⟨168, true, (113583/1000000)⟩, ⟨178, true, (95207/500000)⟩, ⟨578, true, (5593/50000)⟩, ⟨346, true, (146957/1000000)⟩, ⟨268, true, (101113/1000000)⟩, ⟨69, true, (39891/200000)⟩, ⟨46, true, (19371/125000)⟩, ⟨279, true, (156833/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 86, [10, 0, 99, 56, 102, 40, 73], ⟨568, true, (202607/1000000)⟩⟩, ⟨.polynomial 79, [13, 101, 24, 53, 104, 51, 74], ⟨689, true, (114731/500000)⟩⟩, ⟨.polynomial 31, [118, 51, 73, 64, 72, 92, 59], ⟨79, true, (63143/500000)⟩⟩, ⟨.polynomial 32, [105, 92, 26, 93, 19, 52, 78], ⟨379, true, (67449/500000)⟩⟩, ⟨.polynomial 33, [49, 10, 112], ⟨24, true, (94313/250000)⟩⟩, ⟨.polynomial 80, [120, 10, 105], ⟨39, true, (77091/200000)⟩⟩, ⟨.polynomial 37, [64, 3, 100], ⟨49, true, (164381/500000)⟩⟩, ⟨.polynomial 81, [118, 15, 107], ⟨239, true, (171047/500000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (171047/500000)⟩, ⟨49, true, (164381/500000)⟩, ⟨39, true, (77091/200000)⟩, ⟨24, true, (94313/250000)⟩, ⟨379, true, (67449/500000)⟩, ⟨79, true, (63143/500000)⟩, ⟨689, true, (114731/500000)⟩, ⟨568, true, (202607/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨239, true, (171047/500000)⟩, ⟨49, true, (164381/500000)⟩, ⟨39, true, (77091/200000)⟩, ⟨24, true, (94313/250000)⟩, ⟨379, true, (67449/500000)⟩, ⟨79, true, (63143/500000)⟩, ⟨689, true, (114731/500000)⟩, ⟨568, true, (202607/1000000)⟩, ⟨168, true, (113583/1000000)⟩, ⟨178, true, (95207/500000)⟩, ⟨578, true, (5593/50000)⟩, ⟨346, true, (146957/1000000)⟩, ⟨268, true, (101113/1000000)⟩, ⟨69, true, (39891/200000)⟩, ⟨46, true, (19371/125000)⟩, ⟨279, true, (156833/1000000)⟩, ⟨14, true, (123391/1000000)⟩, ⟨345, true, (6283/50000)⟩, ⟨357, true, (137853/1000000)⟩, ⟨148, true, (108039/500000)⟩, ⟨478, true, (35507/250000)⟩, ⟨248, true, (148217/1000000)⟩, ⟨156, true, (345779/1000000)⟩, ⟨139, true, (38839/100000)⟩, ⟨247, true, (33889/100000)⟩, ⟨245, true, (178397/500000)⟩, ⟨56, true, (166787/500000)⟩, ⟨45, true, (73869/250000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (386041/1000000)⟩, ⟨37, true, (371627/1000000)⟩, ⟨347, true, (174053/1000000)⟩, ⟨356, true, (71391/500000)⟩, ⟨17, true, (99531/1000000)⟩, ⟨26, true, (32321/250000)⟩, ⟨146, true, (96233/500000)⟩, ⟨368, true, (24393/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 27, 30, 35, 36, 39, 40, 41, 42, 43, 45, 49, 52, 53, 62, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 87, [73, 12, 7], ⟨258, true, (4959/12500)⟩⟩, ⟨.polynomial 88, [12, 69, 36], ⟨134, true, (432423/1000000)⟩⟩, ⟨.polynomial 41, [20, 6, 59], ⟨359, true, (365751/1000000)⟩⟩, ⟨.polynomial 42, [71, 39, 11], ⟨138, true, (82137/250000)⟩⟩, ⟨.polynomial 44, [24, 65, 60], ⟨489, true, (82007/250000)⟩⟩, ⟨.polynomial 89, [29, 60], ⟨47, true, (110313/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (567577/1000000)⟩⟩, ⟨.polynomial 48, [24], ⟨135, false, (43717/50000)⟩⟩]
def state45 : List Endpoint := [⟨135, false, (43717/50000)⟩, ⟨145, false, (567577/1000000)⟩, ⟨47, true, (110313/1000000)⟩, ⟨489, true, (82007/250000)⟩, ⟨138, true, (82137/250000)⟩, ⟨359, true, (365751/1000000)⟩, ⟨134, true, (432423/1000000)⟩, ⟨258, true, (4959/12500)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 83, 22, 42, 36, 85, 78], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 21, 88, 43, 36, 34, 73], ⟨456, true, (171191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 22, 89, 44, 26, 86, 29], ⟨146, true, (12053/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 23, 90, 45, 5, 35, 31], ⟨467, true, (154369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [65, 24, 91, 46, 13, 86, 7], ⟨469, true, (387289/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [66, 25, 92, 47, 18, 28, 69], ⟨679, true, (109161/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 46, 40, 96, 94, 37, 73], ⟨169, true, (102709/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 33, 96, 45, 95, 38, 74], ⟨179, true, (62171/500000)⟩⟩]
def state46 : List Endpoint := [⟨179, true, (62171/500000)⟩, ⟨169, true, (102709/500000)⟩, ⟨679, true, (109161/1000000)⟩, ⟨469, true, (387289/1000000)⟩, ⟨467, true, (154369/1000000)⟩, ⟨146, true, (12053/62500)⟩, ⟨456, true, (171191/1000000)⟩, ⟨368, true, (121973/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 7, 95, 98, 49, 45, 25], ⟨167, true, (40127/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 7, 90, 92, 101, 33, 55], ⟨16, true, (24783/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [67, 79, 33, 42, 39, 13], ⟨478, true, (35639/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [59, 8, 87, 30, 104, 22, 103], ⟨26, true, (2026/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [66, 81, 24, 51, 57, 36, 100], ⟨17, true, (99581/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 43, 89, 53, 60, 14], ⟨456, false, (5047/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 82, 51, 40, 61, 62], ⟨347, false, (461079/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [68, 8, 90, 91, 92, 20], ⟨356, true, (35709/250000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (35709/250000)⟩, ⟨347, false, (461079/1000000)⟩, ⟨456, false, (5047/12500)⟩, ⟨17, true, (99581/1000000)⟩, ⟨26, true, (2026/15625)⟩, ⟨478, true, (35639/250000)⟩, ⟨16, true, (24783/250000)⟩, ⟨167, true, (40127/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [69, 9, 91, 92, 94, 43, 19], ⟨468, true, (70633/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [70, 10, 92, 93, 17, 84], ⟨156, false, (313057/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [70, 10, 87, 88, 1, 34, 32], ⟨678, true, (69143/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [70, 83, 88, 8, 38, 18, 94], ⟨367, true, (103931/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 86, 88, 45, 26, 39], ⟨347, true, (43597/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 38, 39, 89, 55, 11, 108], ⟨67, true, (74197/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 86, 87, 40, 113, 58, 32], ⟨37, true, (23269/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [72, 87, 88, 41, 100, 27, 54], ⟨137, true, (193637/500000)⟩⟩]
def state48 : List Endpoint := [⟨137, true, (193637/500000)⟩, ⟨37, true, (23269/62500)⟩, ⟨67, true, (74197/500000)⟩, ⟨347, true, (43597/250000)⟩, ⟨367, true, (103931/1000000)⟩, ⟨678, true, (69143/500000)⟩, ⟨156, false, (313057/500000)⟩, ⟨468, true, (70633/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨137, true, (193637/500000)⟩, ⟨37, true, (23269/62500)⟩, ⟨67, true, (74197/500000)⟩, ⟨347, true, (43597/250000)⟩, ⟨367, true, (103931/1000000)⟩, ⟨678, true, (69143/500000)⟩, ⟨468, true, (70633/500000)⟩, ⟨356, true, (35709/250000)⟩, ⟨347, false, (461079/1000000)⟩, ⟨456, false, (5047/12500)⟩, ⟨17, true, (99581/1000000)⟩, ⟨26, true, (2026/15625)⟩, ⟨478, true, (35639/250000)⟩, ⟨16, true, (24783/250000)⟩, ⟨167, true, (40127/250000)⟩, ⟨179, true, (62171/500000)⟩, ⟨169, true, (102709/500000)⟩, ⟨679, true, (109161/1000000)⟩, ⟨469, true, (387289/1000000)⟩, ⟨467, true, (154369/1000000)⟩, ⟨146, true, (12053/62500)⟩, ⟨456, true, (171191/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (43717/50000)⟩, ⟨47, true, (110313/1000000)⟩, ⟨359, true, (365751/1000000)⟩, ⟨258, true, (4959/12500)⟩, ⟨239, true, (171047/500000)⟩, ⟨379, true, (67449/500000)⟩, ⟨568, true, (202607/1000000)⟩, ⟨168, true, (113583/1000000)⟩, ⟨346, true, (146957/1000000)⟩, ⟨268, true, (101113/1000000)⟩, ⟨69, true, (39891/200000)⟩, ⟨345, true, (6283/50000)⟩, ⟨248, true, (148217/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 31, 32, 36, 39, 40, 43, 44, 45, 49, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [81, 78, 22], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 90, [25, 81, 65], ⟨45, true, (296313/1000000)⟩⟩, ⟨.polynomial 53, [82, 4, 59], ⟨56, true, (167197/500000)⟩⟩, ⟨.polynomial 54, [80, 75, 10], ⟨235, true, (82209/250000)⟩⟩, ⟨.polynomial 91, [81, 74, 8], ⟨237, true, (289931/1000000)⟩⟩, ⟨.polynomial 56, [79, 77, 26], ⟨245, true, (357191/1000000)⟩⟩, ⟨.polynomial 57, [80, 76, 25], ⟨247, true, (340369/1000000)⟩⟩, ⟨.polynomial 59, [77, 39, 12], ⟨278, true, (332399/1000000)⟩⟩]
def state49 : List Endpoint := [⟨278, true, (332399/1000000)⟩, ⟨247, true, (340369/1000000)⟩, ⟨245, true, (357191/1000000)⟩, ⟨237, true, (289931/1000000)⟩, ⟨235, true, (82209/250000)⟩, ⟨56, true, (167197/500000)⟩, ⟨45, true, (296313/1000000)⟩, ⟨38, true, (307973/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [39, 75, 28], ⟨134, true, (86561/200000)⟩⟩, ⟨.polynomial 93, [12, 37, 69], ⟨349, true, (201143/500000)⟩⟩, ⟨.polynomial 62, [77, 32, 40], ⟨138, true, (82139/250000)⟩⟩, ⟨.polynomial 63, [78, 77, 27], ⟨139, true, (195709/500000)⟩⟩, ⟨.polynomial 64, [73, 72, 27], ⟨149, true, (155171/500000)⟩⟩, ⟨.polynomial 65, [25, 73, 68], ⟨489, true, (82139/250000)⟩⟩, ⟨.polynomial 66, [73, 71, 28], ⟨156, true, (86627/250000)⟩⟩, ⟨.polynomial 67, [72, 71, 32], ⟨569, true, (295161/1000000)⟩⟩]
def state50 : List Endpoint := [⟨569, true, (295161/1000000)⟩, ⟨156, true, (86627/250000)⟩, ⟨489, true, (82139/250000)⟩, ⟨149, true, (155171/500000)⟩, ⟨139, true, (195709/500000)⟩, ⟨138, true, (82139/250000)⟩, ⟨349, true, (201143/500000)⟩, ⟨134, true, (86561/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 4, [92, 89, 43, 51, 62], ⟨234, true, (26297/200000)⟩⟩, ⟨.polynomial 68, [51, 6, 86, 85, 56], ⟨358, true, (146779/1000000)⟩⟩, ⟨.polynomial 94, [87, 6, 8, 7, 57], ⟨389, true, (233807/1000000)⟩⟩, ⟨.polynomial 69, [2, 82, 13, 88, 57], ⟨248, true, (148519/1000000)⟩⟩, ⟨.polynomial 70, [13, 6, 0, 80, 68], ⟨478, true, (71673/500000)⟩⟩, ⟨.polynomial 71, [12, 84, 90, 86, 59], ⟨148, true, (54083/250000)⟩⟩, ⟨.polynomial 11, [104, 93, 102, 18, 75], ⟨357, true, (6893/50000)⟩⟩, ⟨.polynomial 72, [91, 86, 5, 88, 64], ⟨345, true, (125687/1000000)⟩⟩]
def state51 : List Endpoint := [⟨345, true, (125687/1000000)⟩, ⟨357, true, (6893/50000)⟩, ⟨148, true, (54083/250000)⟩, ⟨478, true, (71673/500000)⟩, ⟨248, true, (148519/1000000)⟩, ⟨389, true, (233807/1000000)⟩, ⟨358, true, (146779/1000000)⟩, ⟨234, true, (26297/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 13, [107, 11, 103, 99, 71], ⟨14, true, (61751/500000)⟩⟩, ⟨.polynomial 73, [99, 9, 97, 43, 34], ⟨269, true, (19649/125000)⟩⟩, ⟨.polynomial 92, [21, 86, 19, 54, 34], ⟨279, true, (158061/1000000)⟩⟩, ⟨.polynomial 20, [7, 60, 13, 38, 100, 105, 73], ⟨46, true, (78019/500000)⟩⟩, ⟨.polynomial 74, [86, 109, 16, 25, 53, 41, 51], ⟨69, true, (201059/1000000)⟩⟩, ⟨.polynomial 75, [92, 106, 11, 103, 98, 101, 67], ⟨268, true, (50569/500000)⟩⟩, ⟨.polynomial 25, [10, 96, 16, 107, 103, 52, 76], ⟨346, true, (36799/250000)⟩⟩, ⟨.polynomial 76, [102, 17, 23, 93, 57, 91, 79], ⟨578, true, (3507/31250)⟩⟩]
def state52 : List Endpoint := [⟨578, true, (3507/31250)⟩, ⟨346, true, (36799/250000)⟩, ⟨268, true, (50569/500000)⟩, ⟨69, true, (201059/1000000)⟩, ⟨46, true, (78019/500000)⟩, ⟨279, true, (158061/1000000)⟩, ⟨269, true, (19649/125000)⟩, ⟨14, true, (61751/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 95, [101, 47, 18, 32, 13, 93, 77], ⟨178, true, (2999/15625)⟩⟩, ⟨.polynomial 78, [101, 111, 70, 55, 69, 62, 84], ⟨168, true, (113671/1000000)⟩⟩, ⟨.polynomial 86, [10, 0, 99, 56, 102, 40, 73], ⟨568, true, (20299/100000)⟩⟩, ⟨.polynomial 79, [13, 101, 24, 53, 104, 51, 74], ⟨689, true, (115443/500000)⟩⟩, ⟨.polynomial 31, [118, 51, 73, 64, 72, 92, 59], ⟨79, true, (63437/500000)⟩⟩, ⟨.polynomial 32, [105, 92, 26, 93, 19, 52, 78], ⟨379, true, (67523/500000)⟩⟩, ⟨.polynomial 33, [49, 10, 112], ⟨24, true, (189351/500000)⟩⟩, ⟨.polynomial 80, [120, 10, 105], ⟨39, true, (387059/1000000)⟩⟩]
def state53 : List Endpoint := [⟨39, true, (387059/1000000)⟩, ⟨24, true, (189351/500000)⟩, ⟨379, true, (67523/500000)⟩, ⟨79, true, (63437/500000)⟩, ⟨689, true, (115443/500000)⟩, ⟨568, true, (20299/100000)⟩, ⟨168, true, (113671/1000000)⟩, ⟨178, true, (2999/15625)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨39, true, (387059/1000000)⟩, ⟨24, true, (189351/500000)⟩, ⟨379, true, (67523/500000)⟩, ⟨79, true, (63437/500000)⟩, ⟨689, true, (115443/500000)⟩, ⟨568, true, (20299/100000)⟩, ⟨168, true, (113671/1000000)⟩, ⟨178, true, (2999/15625)⟩, ⟨578, true, (3507/31250)⟩, ⟨346, true, (36799/250000)⟩, ⟨268, true, (50569/500000)⟩, ⟨69, true, (201059/1000000)⟩, ⟨46, true, (78019/500000)⟩, ⟨279, true, (158061/1000000)⟩, ⟨269, true, (19649/125000)⟩, ⟨14, true, (61751/500000)⟩, ⟨345, true, (125687/1000000)⟩, ⟨357, true, (6893/50000)⟩, ⟨148, true, (54083/250000)⟩, ⟨478, true, (71673/500000)⟩, ⟨248, true, (148519/1000000)⟩, ⟨156, true, (86627/250000)⟩, ⟨139, true, (195709/500000)⟩, ⟨247, true, (340369/1000000)⟩, ⟨245, true, (357191/1000000)⟩, ⟨56, true, (167197/500000)⟩, ⟨45, true, (296313/1000000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (193637/500000)⟩, ⟨37, true, (23269/62500)⟩, ⟨347, true, (43597/250000)⟩, ⟨356, true, (35709/250000)⟩, ⟨17, true, (99581/1000000)⟩, ⟨26, true, (2026/15625)⟩, ⟨146, true, (12053/62500)⟩, ⟨368, true, (121973/1000000)⟩, ⟨47, true, (110313/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 28, 33, 34, 37, 38, 39, 40, 41, 43, 47, 50, 51, 60, 62, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 37, [36, 3, 61], ⟨49, true, (330187/1000000)⟩⟩, ⟨.polynomial 81, [79, 15, 68], ⟨239, true, (42899/125000)⟩⟩, ⟨.polynomial 87, [75, 12, 7], ⟨258, true, (49641/125000)⟩⟩, ⟨.polynomial 88, [12, 71, 37], ⟨134, true, (108261/250000)⟩⟩, ⟨.polynomial 41, [21, 6, 61], ⟨359, true, (182953/500000)⟩⟩, ⟨.polynomial 42, [73, 40, 11], ⟨138, true, (82161/250000)⟩⟩, ⟨.polynomial 44, [25, 67, 62], ⟨489, true, (164673/500000)⟩⟩, ⟨.polynomial 89, [30, 62], ⟨47, true, (55397/500000)⟩⟩]
def state54 : List Endpoint := [⟨47, true, (55397/500000)⟩, ⟨489, true, (164673/500000)⟩, ⟨138, true, (82161/250000)⟩, ⟨359, true, (182953/500000)⟩, ⟨134, true, (108261/250000)⟩, ⟨258, true, (49641/125000)⟩, ⟨239, true, (42899/125000)⟩, ⟨49, true, (330187/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 47, [4], ⟨145, false, (141739/250000)⟩⟩, ⟨.polynomial 48, [25], ⟨135, false, (874313/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 85, 22, 43, 37, 87, 80], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 21, 90, 44, 37, 35, 75], ⟨456, true, (171411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 22, 91, 45, 27, 88, 30], ⟨146, true, (96517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 23, 92, 46, 5, 36, 32], ⟨467, true, (7761/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 24, 93, 47, 13, 88, 7], ⟨469, true, (97103/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [68, 25, 94, 48, 18, 28, 71], ⟨679, true, (13683/125000)⟩⟩]
def state55 : List Endpoint := [⟨679, true, (13683/125000)⟩, ⟨469, true, (97103/250000)⟩, ⟨467, true, (7761/50000)⟩, ⟨146, true, (96517/500000)⟩, ⟨456, true, (171411/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (874313/1000000)⟩, ⟨145, false, (141739/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 47, 41, 98, 96, 38, 75], ⟨169, true, (4137/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 34, 98, 46, 97, 39, 76], ⟨179, true, (124663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 7, 97, 100, 50, 46, 25], ⟨167, true, (160987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 7, 92, 94, 103, 34, 57], ⟨16, true, (99147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [69, 81, 33, 43, 40, 13], ⟨478, true, (143653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 8, 89, 30, 106, 22, 105], ⟨26, true, (129851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 83, 24, 52, 59, 37, 102], ⟨17, true, (24901/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 44, 91, 54, 62, 14], ⟨456, false, (100807/250000)⟩⟩]
def state56 : List Endpoint := [⟨456, false, (100807/250000)⟩, ⟨17, true, (24901/250000)⟩, ⟨26, true, (129851/1000000)⟩, ⟨478, true, (143653/1000000)⟩, ⟨16, true, (99147/1000000)⟩, ⟨167, true, (160987/1000000)⟩, ⟨179, true, (124663/1000000)⟩, ⟨169, true, (4137/20000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 84, 52, 41, 63, 64], ⟨347, false, (92097/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 8, 92, 93, 94, 20], ⟨356, true, (17857/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 9, 93, 94, 96, 44, 19], ⟨468, true, (70739/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 10, 94, 95, 17, 86], ⟨156, false, (313047/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 10, 89, 90, 1, 34, 32], ⟨678, true, (17329/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [72, 85, 90, 8, 38, 18, 96], ⟨367, true, (103963/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 88, 90, 46, 26, 39], ⟨347, true, (21817/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 38, 39, 91, 56, 11, 110], ⟨67, true, (149023/1000000)⟩⟩]
def state57 : List Endpoint := [⟨67, true, (149023/1000000)⟩, ⟨347, true, (21817/125000)⟩, ⟨367, true, (103963/1000000)⟩, ⟨678, true, (17329/125000)⟩, ⟨156, false, (313047/500000)⟩, ⟨468, true, (70739/500000)⟩, ⟨356, true, (17857/125000)⟩, ⟨347, false, (92097/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [73, 88, 89, 40, 115, 59, 32], ⟨37, true, (37261/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 89, 90, 41, 102, 27, 55], ⟨137, true, (387863/1000000)⟩⟩, ⟨.polynomial 52, [116, 113, 23], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 90, [27, 116, 100], ⟨45, true, (148397/500000)⟩⟩, ⟨.polynomial 53, [117, 4, 94], ⟨56, true, (335023/1000000)⟩⟩, ⟨.polynomial 54, [115, 110, 11], ⟨235, true, (41107/125000)⟩⟩, ⟨.polynomial 91, [116, 109, 8], ⟨237, true, (289963/1000000)⟩⟩, ⟨.polynomial 56, [114, 112, 27], ⟨245, true, (357411/1000000)⟩⟩]
def state58 : List Endpoint := [⟨245, true, (357411/1000000)⟩, ⟨237, true, (289963/1000000)⟩, ⟨235, true, (41107/125000)⟩, ⟨56, true, (335023/1000000)⟩, ⟨45, true, (148397/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (387863/1000000)⟩, ⟨37, true, (37261/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨245, true, (357411/1000000)⟩, ⟨237, true, (289963/1000000)⟩, ⟨235, true, (41107/125000)⟩, ⟨56, true, (335023/1000000)⟩, ⟨45, true, (148397/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (387863/1000000)⟩, ⟨37, true, (37261/100000)⟩, ⟨347, true, (21817/125000)⟩, ⟨678, true, (17329/125000)⟩, ⟨468, true, (70739/500000)⟩, ⟨356, true, (17857/125000)⟩, ⟨347, false, (92097/200000)⟩, ⟨456, false, (100807/250000)⟩, ⟨17, true, (24901/250000)⟩, ⟨26, true, (129851/1000000)⟩, ⟨478, true, (143653/1000000)⟩, ⟨16, true, (99147/1000000)⟩, ⟨167, true, (160987/1000000)⟩, ⟨179, true, (124663/1000000)⟩, ⟨169, true, (4137/20000)⟩, ⟨679, true, (13683/125000)⟩, ⟨469, true, (97103/250000)⟩, ⟨467, true, (7761/50000)⟩, ⟨146, true, (96517/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (874313/1000000)⟩, ⟨47, true, (55397/500000)⟩, ⟨359, true, (182953/500000)⟩, ⟨258, true, (49641/125000)⟩, ⟨239, true, (42899/125000)⟩, ⟨379, true, (67523/500000)⟩, ⟨568, true, (20299/100000)⟩, ⟨168, true, (113671/1000000)⟩, ⟨346, true, (36799/250000)⟩, ⟨268, true, (50569/500000)⟩, ⟨69, true, (201059/1000000)⟩, ⟨345, true, (125687/1000000)⟩, ⟨248, true, (148519/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 35, 37, 38, 42, 45, 46, 49, 50, 51, 56, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [77, 73, 23], ⟨247, true, (17061/50000)⟩⟩, ⟨.polynomial 59, [74, 36, 10], ⟨278, true, (33277/100000)⟩⟩, ⟨.polynomial 85, [36, 72, 26], ⟨134, true, (43323/100000)⟩⟩, ⟨.polynomial 93, [11, 34, 66], ⟨349, true, (201291/500000)⟩⟩, ⟨.polynomial 62, [74, 29, 37], ⟨138, true, (65729/200000)⟩⟩, ⟨.polynomial 63, [75, 74, 25], ⟨139, true, (7857/20000)⟩⟩, ⟨.polynomial 64, [70, 69, 25], ⟨149, true, (310663/1000000)⟩⟩, ⟨.polynomial 65, [23, 70, 65], ⟨489, true, (329653/1000000)⟩⟩]
def state59 : List Endpoint := [⟨489, true, (329653/1000000)⟩, ⟨149, true, (310663/1000000)⟩, ⟨139, true, (7857/20000)⟩, ⟨138, true, (65729/200000)⟩, ⟨349, true, (201291/500000)⟩, ⟨134, true, (43323/100000)⟩, ⟨278, true, (33277/100000)⟩, ⟨247, true, (17061/50000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [70, 68, 26], ⟨156, true, (346987/1000000)⟩⟩, ⟨.polynomial 67, [69, 68, 30], ⟨569, true, (36933/125000)⟩⟩, ⟨.polynomial 4, [89, 86, 40, 48, 59], ⟨234, true, (131789/1000000)⟩⟩, ⟨.polynomial 68, [48, 6, 83, 82, 53], ⟨358, true, (146807/1000000)⟩⟩, ⟨.polynomial 94, [84, 6, 8, 7, 54], ⟨389, true, (3659/15625)⟩⟩, ⟨.polynomial 69, [2, 79, 13, 85, 54], ⟨248, true, (74339/500000)⟩⟩, ⟨.polynomial 70, [13, 6, 0, 77, 65], ⟨478, true, (144109/1000000)⟩⟩, ⟨.polynomial 71, [12, 81, 87, 83, 56], ⟨148, true, (108231/500000)⟩⟩]
def state60 : List Endpoint := [⟨148, true, (108231/500000)⟩, ⟨478, true, (144109/1000000)⟩, ⟨248, true, (74339/500000)⟩, ⟨389, true, (3659/15625)⟩, ⟨358, true, (146807/1000000)⟩, ⟨234, true, (131789/1000000)⟩, ⟨569, true, (36933/125000)⟩, ⟨156, true, (346987/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 11, [101, 90, 99, 18, 72], ⟨357, true, (137863/1000000)⟩⟩, ⟨.polynomial 72, [88, 83, 5, 85, 61], ⟨345, true, (1964/15625)⟩⟩, ⟨.polynomial 13, [104, 11, 100, 96, 68], ⟨14, true, (30889/250000)⟩⟩, ⟨.polynomial 73, [96, 9, 94, 41, 32], ⟨269, true, (4929/31250)⟩⟩, ⟨.polynomial 92, [21, 83, 19, 51, 32], ⟨279, true, (15863/100000)⟩⟩, ⟨.polynomial 20, [7, 57, 13, 36, 97, 102, 70], ⟨46, true, (156579/1000000)⟩⟩, ⟨.polynomial 74, [83, 106, 16, 25, 50, 39, 48], ⟨69, true, (201919/1000000)⟩⟩, ⟨.polynomial 75, [89, 103, 11, 100, 95, 98, 64], ⟨268, true, (101147/1000000)⟩⟩]
def state61 : List Endpoint := [⟨268, true, (101147/1000000)⟩, ⟨69, true, (201919/1000000)⟩, ⟨46, true, (156579/1000000)⟩, ⟨279, true, (15863/100000)⟩, ⟨269, true, (4929/31250)⟩, ⟨14, true, (30889/250000)⟩, ⟨345, true, (1964/15625)⟩, ⟨357, true, (137863/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 25, [10, 93, 16, 104, 100, 49, 73], ⟨346, true, (14733/100000)⟩⟩, ⟨.polynomial 76, [99, 17, 23, 90, 54, 88, 76], ⟨578, true, (112423/1000000)⟩⟩, ⟨.polynomial 95, [98, 45, 18, 32, 13, 90, 74], ⟨178, true, (192753/1000000)⟩⟩, ⟨.polynomial 78, [98, 108, 67, 52, 66, 59, 81], ⟨168, true, (56859/500000)⟩⟩, ⟨.polynomial 86, [10, 0, 96, 53, 99, 38, 70], ⟨568, true, (50801/250000)⟩⟩, ⟨.polynomial 79, [13, 98, 24, 51, 101, 49, 71], ⟨689, true, (231647/1000000)⟩⟩, ⟨.polynomial 31, [115, 49, 70, 61, 69, 89, 56], ⟨79, true, (127151/1000000)⟩⟩, ⟨.polynomial 32, [102, 89, 26, 90, 19, 50, 75], ⟨379, true, (33779/250000)⟩⟩]
def state62 : List Endpoint := [⟨379, true, (33779/250000)⟩, ⟨79, true, (127151/1000000)⟩, ⟨689, true, (231647/1000000)⟩, ⟨568, true, (50801/250000)⟩, ⟨168, true, (56859/500000)⟩, ⟨178, true, (192753/1000000)⟩, ⟨578, true, (112423/1000000)⟩, ⟨346, true, (14733/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨379, true, (33779/250000)⟩, ⟨79, true, (127151/1000000)⟩, ⟨689, true, (231647/1000000)⟩, ⟨568, true, (50801/250000)⟩, ⟨168, true, (56859/500000)⟩, ⟨178, true, (192753/1000000)⟩, ⟨578, true, (112423/1000000)⟩, ⟨346, true, (14733/100000)⟩, ⟨268, true, (101147/1000000)⟩, ⟨69, true, (201919/1000000)⟩, ⟨46, true, (156579/1000000)⟩, ⟨279, true, (15863/100000)⟩, ⟨269, true, (4929/31250)⟩, ⟨14, true, (30889/250000)⟩, ⟨345, true, (1964/15625)⟩, ⟨357, true, (137863/1000000)⟩, ⟨148, true, (108231/500000)⟩, ⟨478, true, (144109/1000000)⟩, ⟨248, true, (74339/500000)⟩, ⟨156, true, (346987/1000000)⟩, ⟨139, true, (7857/20000)⟩, ⟨247, true, (17061/50000)⟩, ⟨245, true, (357411/1000000)⟩, ⟨56, true, (335023/1000000)⟩, ⟨45, true, (148397/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (387863/1000000)⟩, ⟨37, true, (37261/100000)⟩, ⟨347, true, (21817/125000)⟩, ⟨356, true, (17857/125000)⟩, ⟨17, true, (24901/250000)⟩, ⟨26, true, (129851/1000000)⟩, ⟨146, true, (96517/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨47, true, (55397/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 31, 32, 35, 36, 37, 38, 39, 40, 43, 46, 47, 56, 57, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 33, [31, 10, 73], ⟨24, true, (37943/100000)⟩⟩, ⟨.polynomial 80, [81, 10, 66], ⟨39, true, (387919/1000000)⟩⟩, ⟨.polynomial 37, [36, 3, 61], ⟨49, true, (66189/200000)⟩⟩, ⟨.polynomial 81, [79, 15, 68], ⟨239, true, (21483/62500)⟩⟩, ⟨.polynomial 87, [75, 12, 7], ⟨258, true, (397351/1000000)⟩⟩, ⟨.polynomial 88, [12, 71, 37], ⟨134, true, (108341/250000)⟩⟩, ⟨.polynomial 41, [21, 6, 61], ⟨359, true, (365979/1000000)⟩⟩, ⟨.polynomial 42, [73, 40, 11], ⟨138, true, (82173/250000)⟩⟩]
def state63 : List Endpoint := [⟨138, true, (82173/250000)⟩, ⟨359, true, (365979/1000000)⟩, ⟨134, true, (108341/250000)⟩, ⟨258, true, (397351/1000000)⟩, ⟨239, true, (21483/62500)⟩, ⟨49, true, (66189/200000)⟩, ⟨39, true, (387919/1000000)⟩, ⟨24, true, (37943/100000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 44, [25, 67, 62], ⟨489, true, (330109/1000000)⟩⟩, ⟨.polynomial 89, [30, 62], ⟨47, true, (111071/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (141659/250000)⟩⟩, ⟨.polynomial 48, [25], ⟨135, false, (13661/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 20, 89, 43, 36, 34, 74], ⟨456, true, (34307/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [64, 21, 90, 44, 26, 87, 29], ⟨146, true, (193127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 22, 91, 45, 4, 35, 31], ⟨467, true, (15571/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [66, 23, 92, 46, 12, 87, 6], ⟨469, true, (389051/1000000)⟩⟩]
def state64 : List Endpoint := [⟨469, true, (389051/1000000)⟩, ⟨467, true, (15571/100000)⟩, ⟨146, true, (193127/1000000)⟩, ⟨456, true, (34307/200000)⟩, ⟨135, false, (13661/15625)⟩, ⟨145, false, (141659/250000)⟩, ⟨47, true, (111071/1000000)⟩, ⟨489, true, (330109/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [67, 24, 93, 47, 17, 27, 70], ⟨679, true, (21921/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 46, 40, 97, 95, 37, 74], ⟨169, true, (207611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 33, 97, 45, 96, 38, 75], ⟨179, true, (24963/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 52, 96, 99, 49, 45, 24], ⟨167, true, (16123/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 7, 91, 93, 102, 33, 56], ⟨16, true, (49577/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [68, 80, 32, 42, 39, 12], ⟨478, true, (144287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [60, 8, 88, 29, 105, 21, 104], ⟨26, true, (25989/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [67, 82, 23, 51, 58, 36, 101], ⟨17, true, (19923/200000)⟩⟩]
def state65 : List Endpoint := [⟨17, true, (19923/200000)⟩, ⟨26, true, (25989/200000)⟩, ⟨478, true, (144287/1000000)⟩, ⟨16, true, (49577/500000)⟩, ⟨167, true, (16123/100000)⟩, ⟨179, true, (24963/200000)⟩, ⟨169, true, (207611/1000000)⟩, ⟨679, true, (21921/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 43, 90, 53, 61, 13], ⟨456, false, (100731/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 83, 51, 40, 62, 63], ⟨347, false, (460203/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [69, 8, 91, 92, 93, 19], ⟨356, true, (71433/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [70, 9, 92, 93, 95, 43, 18], ⟨468, true, (70799/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [71, 10, 93, 94, 16, 85], ⟨156, false, (78261/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 10, 88, 89, 1, 33, 31], ⟨678, true, (69409/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [71, 84, 89, 8, 37, 63, 95], ⟨367, true, (103981/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 87, 89, 45, 25, 38], ⟨347, true, (17461/100000)⟩⟩]
def state66 : List Endpoint := [⟨347, true, (17461/100000)⟩, ⟨367, true, (103981/1000000)⟩, ⟨678, true, (69409/500000)⟩, ⟨156, false, (78261/125000)⟩, ⟨468, true, (70799/500000)⟩, ⟨356, true, (71433/500000)⟩, ⟨347, false, (460203/1000000)⟩, ⟨456, false, (100731/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [72, 37, 38, 90, 55, 11, 109], ⟨67, true, (29881/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [72, 87, 88, 39, 114, 58, 31], ⟨37, true, (372773/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [73, 88, 89, 40, 101, 26, 54], ⟨137, true, (97037/250000)⟩⟩, ⟨.polynomial 90, [25, 114, 98], ⟨45, true, (297071/1000000)⟩⟩, ⟨.polynomial 53, [115, 3, 92], ⟨56, true, (67081/200000)⟩⟩, ⟨.polynomial 54, [113, 108, 10], ⟨235, true, (164433/500000)⟩⟩, ⟨.polynomial 91, [114, 107, 7], ⟨237, true, (289981/1000000)⟩⟩, ⟨.polynomial 56, [112, 110, 26], ⟨245, true, (71507/200000)⟩⟩]
def state67 : List Endpoint := [⟨245, true, (71507/200000)⟩, ⟨237, true, (289981/1000000)⟩, ⟨235, true, (164433/500000)⟩, ⟨56, true, (67081/200000)⟩, ⟨45, true, (297071/1000000)⟩, ⟨137, true, (97037/250000)⟩, ⟨37, true, (372773/1000000)⟩, ⟨67, true, (29881/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨245, true, (71507/200000)⟩, ⟨237, true, (289981/1000000)⟩, ⟨235, true, (164433/500000)⟩, ⟨56, true, (67081/200000)⟩, ⟨45, true, (297071/1000000)⟩, ⟨137, true, (97037/250000)⟩, ⟨37, true, (372773/1000000)⟩, ⟨347, true, (17461/100000)⟩, ⟨678, true, (69409/500000)⟩, ⟨468, true, (70799/500000)⟩, ⟨356, true, (71433/500000)⟩, ⟨347, false, (460203/1000000)⟩, ⟨456, false, (100731/250000)⟩, ⟨17, true, (19923/200000)⟩, ⟨26, true, (25989/200000)⟩, ⟨478, true, (144287/1000000)⟩, ⟨16, true, (49577/500000)⟩, ⟨167, true, (16123/100000)⟩, ⟨179, true, (24963/200000)⟩, ⟨169, true, (207611/1000000)⟩, ⟨679, true, (21921/200000)⟩, ⟨469, true, (389051/1000000)⟩, ⟨467, true, (15571/100000)⟩, ⟨146, true, (193127/1000000)⟩, ⟨135, false, (13661/15625)⟩, ⟨47, true, (111071/1000000)⟩, ⟨138, true, (82173/250000)⟩, ⟨359, true, (365979/1000000)⟩, ⟨258, true, (397351/1000000)⟩, ⟨239, true, (21483/62500)⟩, ⟨379, true, (33779/250000)⟩, ⟨568, true, (50801/250000)⟩, ⟨346, true, (14733/100000)⟩, ⟨268, true, (101147/1000000)⟩, ⟨69, true, (201919/1000000)⟩, ⟨345, true, (1964/15625)⟩, ⟨248, true, (74339/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 35, 36, 40, 43, 47, 48, 49, 54, 58, 65, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 57, [77, 73, 22], ⟨247, true, (34171/100000)⟩⟩, ⟨.polynomial 59, [74, 34, 9], ⟨278, true, (66593/200000)⟩⟩, ⟨.polynomial 85, [34, 72, 25], ⟨134, true, (433457/1000000)⟩⟩, ⟨.polynomial 93, [10, 33, 66], ⟨349, true, (201363/500000)⟩⟩, ⟨.polynomial 63, [74, 73, 23], ⟨139, true, (393611/1000000)⟩⟩, ⟨.polynomial 64, [69, 68, 23], ⟨149, true, (62163/200000)⟩⟩, ⟨.polynomial 65, [21, 69, 64], ⟨489, true, (330287/1000000)⟩⟩, ⟨.polynomial 66, [69, 67, 24], ⟨156, true, (34723/100000)⟩⟩]
def state68 : List Endpoint := [⟨156, true, (34723/100000)⟩, ⟨489, true, (330287/1000000)⟩, ⟨149, true, (62163/200000)⟩, ⟨139, true, (393611/1000000)⟩, ⟨349, true, (201363/500000)⟩, ⟨134, true, (433457/1000000)⟩, ⟨278, true, (66593/200000)⟩, ⟨247, true, (34171/100000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [68, 67, 28], ⟨569, true, (59121/200000)⟩⟩, ⟨.polynomial 4, [88, 85, 38, 45, 58], ⟨234, true, (65971/500000)⟩⟩, ⟨.polynomial 68, [45, 36, 82, 81, 52], ⟨358, true, (7341/50000)⟩⟩, ⟨.polynomial 94, [83, 6, 7, 37, 53], ⟨389, true, (234367/1000000)⟩⟩, ⟨.polynomial 69, [2, 78, 12, 84, 53], ⟨248, true, (74381/500000)⟩⟩, ⟨.polynomial 70, [12, 6, 0, 76, 64], ⟨478, true, (2891/20000)⟩⟩, ⟨.polynomial 71, [11, 80, 86, 82, 55], ⟨148, true, (216531/1000000)⟩⟩, ⟨.polynomial 11, [100, 89, 98, 17, 71], ⟨357, true, (17233/125000)⟩⟩]
def state69 : List Endpoint := [⟨357, true, (17233/125000)⟩, ⟨148, true, (216531/1000000)⟩, ⟨478, true, (2891/20000)⟩, ⟨248, true, (74381/500000)⟩, ⟨389, true, (234367/1000000)⟩, ⟨358, true, (7341/50000)⟩, ⟨234, true, (65971/500000)⟩, ⟨569, true, (59121/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 72, [87, 82, 5, 84, 60], ⟨345, true, (125701/1000000)⟩⟩, ⟨.polynomial 13, [103, 11, 99, 95, 67], ⟨14, true, (61791/500000)⟩⟩, ⟨.polynomial 73, [95, 9, 93, 39, 30], ⟨269, true, (158027/1000000)⟩⟩, ⟨.polynomial 92, [20, 82, 18, 49, 30], ⟨279, true, (158927/1000000)⟩⟩, ⟨.polynomial 20, [7, 54, 13, 34, 96, 101, 69], ⟨46, true, (156873/1000000)⟩⟩, ⟨.polynomial 74, [82, 105, 16, 24, 48, 37, 45], ⟨69, true, (50599/250000)⟩⟩, ⟨.polynomial 75, [88, 102, 11, 99, 94, 97, 63], ⟨268, true, (101151/1000000)⟩⟩, ⟨.polynomial 25, [10, 92, 16, 103, 99, 61, 72], ⟨346, true, (147407/1000000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (147407/1000000)⟩, ⟨268, true, (101151/1000000)⟩, ⟨69, true, (50599/250000)⟩, ⟨46, true, (156873/1000000)⟩, ⟨279, true, (158927/1000000)⟩, ⟨269, true, (158027/1000000)⟩, ⟨14, true, (61791/500000)⟩, ⟨345, true, (125701/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 76, [98, 17, 22, 89, 52, 87, 75], ⟨578, true, (56267/500000)⟩⟩, ⟨.polynomial 95, [97, 43, 18, 30, 13, 89, 73], ⟨178, true, (193197/1000000)⟩⟩, ⟨.polynomial 78, [97, 107, 66, 64, 65, 57, 80], ⟨168, true, (22749/200000)⟩⟩, ⟨.polynomial 86, [10, 0, 95, 65, 98, 36, 69], ⟨568, true, (8133/40000)⟩⟩, ⟨.polynomial 79, [13, 97, 54, 49, 100, 47, 70], ⟨689, true, (23207/100000)⟩⟩, ⟨.polynomial 31, [114, 47, 69, 59, 68, 88, 53], ⟨79, true, (63641/500000)⟩⟩, ⟨.polynomial 32, [101, 88, 56, 89, 19, 48, 74], ⟨379, true, (2703/20000)⟩⟩, ⟨.polynomial 33, [45, 10, 108], ⟨24, true, (189909/500000)⟩⟩]
def state71 : List Endpoint := [⟨24, true, (189909/500000)⟩, ⟨379, true, (2703/20000)⟩, ⟨79, true, (63641/500000)⟩, ⟨689, true, (23207/100000)⟩, ⟨568, true, (8133/40000)⟩, ⟨168, true, (22749/200000)⟩, ⟨178, true, (193197/1000000)⟩, ⟨578, true, (56267/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨24, true, (189909/500000)⟩, ⟨379, true, (2703/20000)⟩, ⟨79, true, (63641/500000)⟩, ⟨689, true, (23207/100000)⟩, ⟨568, true, (8133/40000)⟩, ⟨168, true, (22749/200000)⟩, ⟨178, true, (193197/1000000)⟩, ⟨578, true, (56267/500000)⟩, ⟨346, true, (147407/1000000)⟩, ⟨268, true, (101151/1000000)⟩, ⟨69, true, (50599/250000)⟩, ⟨279, true, (158927/1000000)⟩, ⟨269, true, (158027/1000000)⟩, ⟨14, true, (61791/500000)⟩, ⟨345, true, (125701/1000000)⟩, ⟨357, true, (17233/125000)⟩, ⟨148, true, (216531/1000000)⟩, ⟨478, true, (2891/20000)⟩, ⟨248, true, (74381/500000)⟩, ⟨156, true, (34723/100000)⟩, ⟨139, true, (393611/1000000)⟩, ⟨247, true, (34171/100000)⟩, ⟨245, true, (71507/200000)⟩, ⟨56, true, (67081/200000)⟩, ⟨45, true, (297071/1000000)⟩, ⟨137, true, (97037/250000)⟩, ⟨37, true, (372773/1000000)⟩, ⟨356, true, (71433/500000)⟩, ⟨17, true, (19923/200000)⟩, ⟨26, true, (25989/200000)⟩, ⟨146, true, (193127/1000000)⟩, ⟨47, true, (111071/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 31, 32, 35, 36, 37, 38, 42, 45, 46, 55, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 80, [79, 10, 64], ⟨39, true, (97099/250000)⟩⟩, ⟨.polynomial 37, [32, 3, 59], ⟨49, true, (331353/1000000)⟩⟩, ⟨.polynomial 81, [77, 14, 66], ⟨239, true, (344027/1000000)⟩⟩, ⟨.polynomial 87, [73, 12, 7], ⟨258, true, (99369/250000)⟩⟩, ⟨.polynomial 88, [12, 69, 34], ⟨134, true, (216767/500000)⟩⟩, ⟨.polynomial 41, [20, 6, 59], ⟨359, true, (183007/500000)⟩⟩, ⟨.polynomial 42, [71, 39, 11], ⟨138, true, (328719/1000000)⟩⟩, ⟨.polynomial 44, [24, 65, 60], ⟨489, true, (6611/20000)⟩⟩]
def state72 : List Endpoint := [⟨489, true, (6611/20000)⟩, ⟨138, true, (328719/1000000)⟩, ⟨359, true, (183007/500000)⟩, ⟨134, true, (216767/500000)⟩, ⟨258, true, (99369/250000)⟩, ⟨239, true, (344027/1000000)⟩, ⟨49, true, (331353/1000000)⟩, ⟨39, true, (97099/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 89, [29, 60], ⟨47, true, (111231/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (283233/500000)⟩⟩, ⟨.polynomial 48, [24], ⟨135, false, (874299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [61, 20, 87, 40, 35, 33, 72], ⟨456, true, (34321/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [62, 21, 88, 41, 25, 85, 28], ⟨146, true, (96587/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 22, 89, 42, 4, 34, 30], ⟨467, true, (19499/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [64, 23, 90, 43, 12, 85, 6], ⟨469, true, (77883/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [65, 24, 91, 44, 17, 26, 68], ⟨679, true, (27419/250000)⟩⟩]
def state73 : List Endpoint := [⟨679, true, (27419/250000)⟩, ⟨469, true, (77883/200000)⟩, ⟨467, true, (19499/125000)⟩, ⟨146, true, (96587/500000)⟩, ⟨456, true, (34321/200000)⟩, ⟨135, false, (874299/1000000)⟩, ⟨145, false, (283233/500000)⟩, ⟨47, true, (111231/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 43, 39, 95, 93, 36, 72], ⟨169, true, (208033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 32, 95, 43, 94, 37, 73], ⟨179, true, (3903/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [66, 51, 94, 97, 46, 43, 24], ⟨167, true, (32271/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 7, 89, 91, 100, 32, 54], ⟨16, true, (49579/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [66, 78, 31, 41, 38, 12], ⟨478, true, (36163/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 8, 86, 29, 103, 21, 102], ⟨26, true, (25999/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 41, 87, 49, 58, 12], ⟨456, false, (201383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [12, 80, 48, 38, 59, 60], ⟨347, false, (230033/500000)⟩⟩]
def state74 : List Endpoint := [⟨347, false, (230033/500000)⟩, ⟨456, false, (201383/500000)⟩, ⟨26, true, (25999/200000)⟩, ⟨478, true, (36163/250000)⟩, ⟨16, true, (49579/500000)⟩, ⟨167, true, (32271/200000)⟩, ⟨179, true, (3903/31250)⟩, ⟨169, true, (208033/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [66, 7, 88, 89, 90, 18], ⟨356, true, (142871/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [67, 8, 89, 90, 92, 41, 17], ⟨468, true, (141667/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [68, 9, 90, 91, 15, 82], ⟨156, false, (156521/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 9, 85, 86, 1, 32, 30], ⟨678, true, (69461/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [68, 81, 86, 7, 36, 61, 92], ⟨367, true, (103991/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 10, 84, 86, 43, 24, 37], ⟨347, true, (174651/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 36, 37, 87, 53, 10, 106], ⟨67, true, (74811/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [69, 84, 85, 38, 111, 63, 30], ⟨37, true, (5826/15625)⟩⟩]
def state75 : List Endpoint := [⟨37, true, (5826/15625)⟩, ⟨67, true, (74811/500000)⟩, ⟨347, true, (174651/1000000)⟩, ⟨367, true, (103991/1000000)⟩, ⟨678, true, (69461/500000)⟩, ⟨156, false, (156521/250000)⟩, ⟨468, true, (141667/1000000)⟩, ⟨356, true, (142871/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨37, true, (5826/15625)⟩, ⟨67, true, (74811/500000)⟩, ⟨347, true, (174651/1000000)⟩, ⟨367, true, (103991/1000000)⟩, ⟨678, true, (69461/500000)⟩, ⟨356, true, (142871/1000000)⟩, ⟨347, false, (230033/500000)⟩, ⟨456, false, (201383/500000)⟩, ⟨26, true, (25999/200000)⟩, ⟨478, true, (36163/250000)⟩, ⟨167, true, (32271/200000)⟩, ⟨179, true, (3903/31250)⟩, ⟨169, true, (208033/1000000)⟩, ⟨679, true, (27419/250000)⟩, ⟨469, true, (77883/200000)⟩, ⟨467, true, (19499/125000)⟩, ⟨146, true, (96587/500000)⟩, ⟨456, true, (34321/200000)⟩, ⟨135, false, (874299/1000000)⟩, ⟨47, true, (111231/1000000)⟩, ⟨138, true, (328719/1000000)⟩, ⟨258, true, (99369/250000)⟩, ⟨239, true, (344027/1000000)⟩, ⟨379, true, (2703/20000)⟩, ⟨568, true, (8133/40000)⟩, ⟨578, true, (56267/500000)⟩, ⟨268, true, (101151/1000000)⟩, ⟨345, true, (125701/1000000)⟩, ⟨248, true, (74381/500000)⟩, ⟨139, true, (393611/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21821036967/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52698450049/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 28, 29, 33, 36, 39, 41, 46, 50, 52, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 48, 49, 25, 61, 20, 29], ⟨137, true, (388301/1000000)⟩⟩, ⟨.polynomial 90, [20, 74, 58], ⟨45, true, (297231/1000000)⟩⟩, ⟨.polynomial 53, [75, 3, 52], ⟨56, true, (167811/500000)⟩⟩, ⟨.polynomial 54, [73, 68, 8], ⟨235, true, (328871/1000000)⟩⟩, ⟨.polynomial 91, [74, 67, 7], ⟨237, true, (289991/1000000)⟩⟩, ⟨.polynomial 56, [72, 70, 22], ⟨245, true, (71521/200000)⟩⟩, ⟨.polynomial 57, [73, 69, 21], ⟨247, true, (42749/125000)⟩⟩, ⟨.polynomial 59, [70, 33, 11], ⟨278, true, (333073/1000000)⟩⟩]
def state76 : List Endpoint := [⟨278, true, (333073/1000000)⟩, ⟨247, true, (42749/125000)⟩, ⟨245, true, (71521/200000)⟩, ⟨237, true, (289991/1000000)⟩, ⟨235, true, (328871/1000000)⟩, ⟨56, true, (167811/500000)⟩, ⟨45, true, (297231/1000000)⟩, ⟨137, true, (388301/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 93, [10, 31, 61], ⟨349, true, (402801/1000000)⟩⟩, ⟨.polynomial 63, [69, 68, 21], ⟨139, true, (394033/1000000)⟩⟩, ⟨.polynomial 64, [64, 63, 21], ⟨149, true, (19431/62500)⟩⟩, ⟨.polynomial 65, [20, 64, 59], ⟨489, true, (82663/250000)⟩⟩, ⟨.polynomial 66, [64, 62, 22], ⟨156, true, (69471/200000)⟩⟩, ⟨.polynomial 67, [63, 62, 26], ⟨569, true, (73919/250000)⟩⟩, ⟨.polynomial 4, [83, 80, 36, 42, 54], ⟨234, true, (66013/500000)⟩⟩, ⟨.polynomial 68, [42, 35, 77, 76, 49], ⟨358, true, (146827/1000000)⟩⟩]
def state77 : List Endpoint := [⟨358, true, (146827/1000000)⟩, ⟨234, true, (66013/500000)⟩, ⟨569, true, (73919/250000)⟩, ⟨156, true, (69471/200000)⟩, ⟨489, true, (82663/250000)⟩, ⟨149, true, (19431/62500)⟩, ⟨139, true, (394033/1000000)⟩, ⟨349, true, (402801/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 94, [78, 6, 7, 36, 50], ⟨389, true, (23447/100000)⟩⟩, ⟨.polynomial 69, [2, 73, 11, 79, 50], ⟨248, true, (148809/1000000)⟩⟩, ⟨.polynomial 70, [11, 6, 0, 71, 60], ⟨478, true, (144803/1000000)⟩⟩, ⟨.polynomial 11, [94, 83, 92, 15, 65], ⟨357, true, (27573/200000)⟩⟩, ⟨.polynomial 72, [81, 76, 4, 78, 56], ⟨345, true, (125703/1000000)⟩⟩, ⟨.polynomial 13, [97, 10, 93, 89, 62], ⟨14, true, (24719/200000)⟩⟩, ⟨.polynomial 73, [89, 8, 87, 36, 29], ⟨269, true, (158189/1000000)⟩⟩, ⟨.polynomial 92, [18, 76, 16, 46, 29], ⟨279, true, (39771/250000)⟩⟩]
def state78 : List Endpoint := [⟨279, true, (39771/250000)⟩, ⟨269, true, (158189/1000000)⟩, ⟨14, true, (24719/200000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (27573/200000)⟩, ⟨478, true, (144803/1000000)⟩, ⟨248, true, (148809/1000000)⟩, ⟨389, true, (23447/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 75, [80, 94, 8, 91, 86, 89, 57], ⟨268, true, (101153/1000000)⟩⟩, ⟨.polynomial 25, [7, 84, 13, 95, 91, 55, 65], ⟨346, true, (2949/20000)⟩⟩, ⟨.polynomial 76, [90, 14, 18, 81, 47, 79, 68], ⟨578, true, (56299/500000)⟩⟩, ⟨.polynomial 95, [89, 38, 15, 26, 10, 81, 66], ⟨178, true, (24181/125000)⟩⟩, ⟨.polynomial 78, [89, 99, 60, 58, 59, 52, 72], ⟨168, true, (711/6250)⟩⟩, ⟨.polynomial 31, [104, 40, 61, 52, 60, 78, 47], ⟨79, true, (127351/1000000)⟩⟩, ⟨.polynomial 32, [91, 78, 50, 79, 14, 41, 66], ⟨379, true, (2112/15625)⟩⟩, ⟨.polynomial 37, [50, 1, 84], ⟨49, true, (165791/500000)⟩⟩]
def state79 : List Endpoint := [⟨49, true, (165791/500000)⟩, ⟨379, true, (2112/15625)⟩, ⟨79, true, (127351/1000000)⟩, ⟨168, true, (711/6250)⟩, ⟨178, true, (24181/125000)⟩, ⟨578, true, (56299/500000)⟩, ⟨346, true, (2949/20000)⟩, ⟨268, true, (101153/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨49, true, (165791/500000)⟩, ⟨379, true, (2112/15625)⟩, ⟨79, true, (127351/1000000)⟩, ⟨168, true, (711/6250)⟩, ⟨178, true, (24181/125000)⟩, ⟨578, true, (56299/500000)⟩, ⟨346, true, (2949/20000)⟩, ⟨268, true, (101153/1000000)⟩, ⟨279, true, (39771/250000)⟩, ⟨269, true, (158189/1000000)⟩, ⟨14, true, (24719/200000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (27573/200000)⟩, ⟨478, true, (144803/1000000)⟩, ⟨248, true, (148809/1000000)⟩, ⟨156, true, (69471/200000)⟩, ⟨139, true, (394033/1000000)⟩, ⟨247, true, (42749/125000)⟩, ⟨245, true, (71521/200000)⟩, ⟨56, true, (167811/500000)⟩, ⟨45, true, (297231/1000000)⟩, ⟨137, true, (388301/1000000)⟩, ⟨37, true, (5826/15625)⟩, ⟨356, true, (142871/1000000)⟩, ⟨26, true, (25999/200000)⟩, ⟨146, true, (96587/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 22, 25, 26, 29, 30, 31, 32, 37, 40, 48, 62, 64, 65, 66, 68, 69, 70, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 81, [57, 9, 47], ⟨239, true, (344189/1000000)⟩⟩, ⟨.polynomial 88, [7, 49, 26], ⟨134, true, (54203/125000)⟩⟩, ⟨.polynomial 41, [14, 3, 42], ⟨359, true, (366033/1000000)⟩⟩, ⟨.polynomial 42, [51, 29, 6], ⟨138, true, (164367/500000)⟩⟩, ⟨.polynomial 44, [17, 48, 43], ⟨489, true, (330803/1000000)⟩⟩, ⟨.polynomial 89, [22, 43], ⟨47, true, (55661/500000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (70797/125000)⟩⟩, ⟨.polynomial 48, [18], ⟨135, false, (874297/1000000)⟩⟩]
def state80 : List Endpoint := [⟨135, false, (874297/1000000)⟩, ⟨145, false, (70797/125000)⟩, ⟨47, true, (55661/500000)⟩, ⟨489, true, (330803/1000000)⟩, ⟨138, true, (164367/500000)⟩, ⟨359, true, (366033/1000000)⟩, ⟨134, true, (54203/125000)⟩, ⟨239, true, (344189/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [45, 15, 66, 32, 28, 26, 54], ⟨456, true, (34329/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 16, 67, 33, 3, 26, 22], ⟨467, true, (78077/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [47, 17, 68, 34, 10, 64, 5], ⟨469, true, (389623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [48, 18, 69, 35, 13, 19, 50], ⟨679, true, (54857/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 35, 31, 73, 71, 28, 54], ⟨169, true, (208269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 25, 73, 35, 72, 29, 55], ⟨179, true, (6247/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [49, 5, 67, 69, 76, 24, 41], ⟨16, true, (2479/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [49, 59, 23, 32, 29, 10], ⟨478, true, (72431/500000)⟩⟩]
def state81 : List Endpoint := [⟨478, true, (72431/500000)⟩, ⟨16, true, (2479/25000)⟩, ⟨179, true, (6247/50000)⟩, ⟨169, true, (208269/1000000)⟩, ⟨679, true, (54857/500000)⟩, ⟨469, true, (389623/1000000)⟩, ⟨467, true, (78077/500000)⟩, ⟨456, true, (34329/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [8, 31, 64, 39, 44, 9], ⟨456, false, (100671/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [9, 60, 38, 29, 45, 46], ⟨347, false, (459993/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 5, 65, 66, 67, 15], ⟨356, true, (71437/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [50, 58, 63, 3, 25, 45, 66], ⟨367, true, (103997/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [50, 24, 25, 63, 39, 5, 78], ⟨67, true, (29949/200000)⟩⟩, ⟨.polynomial 53, [81, 0, 62], ⟨56, true, (67149/200000)⟩⟩, ⟨.polynomial 54, [79, 75, 3], ⟨235, true, (164437/500000)⟩⟩, ⟨.polynomial 91, [80, 74, 3], ⟨237, true, (289997/1000000)⟩⟩]
def state82 : List Endpoint := [⟨237, true, (289997/1000000)⟩, ⟨235, true, (164437/500000)⟩, ⟨56, true, (67149/200000)⟩, ⟨67, true, (29949/200000)⟩, ⟨367, true, (103997/1000000)⟩, ⟨356, true, (71437/500000)⟩, ⟨347, false, (459993/1000000)⟩, ⟨456, false, (100671/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨237, true, (289997/1000000)⟩, ⟨235, true, (164437/500000)⟩, ⟨56, true, (67149/200000)⟩, ⟨356, true, (71437/500000)⟩, ⟨347, false, (459993/1000000)⟩, ⟨456, false, (100671/250000)⟩, ⟨478, true, (72431/500000)⟩, ⟨179, true, (6247/50000)⟩, ⟨169, true, (208269/1000000)⟩, ⟨679, true, (54857/500000)⟩, ⟨469, true, (389623/1000000)⟩, ⟨467, true, (78077/500000)⟩, ⟨456, true, (34329/200000)⟩, ⟨138, true, (164367/500000)⟩, ⟨239, true, (344189/1000000)⟩, ⟨379, true, (2112/15625)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (27573/200000)⟩, ⟨248, true, (148809/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 20, 23, 25, 35, 36, 38, 50, 52, 53, 54, 55, 56, 57, 58, 60, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 56, [43, 41, 12], ⟨245, true, (71529/200000)⟩⟩, ⟨.polynomial 57, [44, 40, 12], ⟨247, true, (171077/500000)⟩⟩, ⟨.polynomial 63, [38, 37, 10], ⟨139, true, (394269/1000000)⟩⟩, ⟨.polynomial 64, [36, 35, 10], ⟨149, true, (15547/50000)⟩⟩, ⟨.polynomial 65, [10, 36, 32], ⟨489, true, (165431/500000)⟩⟩, ⟨.polynomial 67, [35, 34, 14], ⟨569, true, (147857/500000)⟩⟩, ⟨.polynomial 4, [50, 48, 20, 24, 31], ⟨234, true, (16509/125000)⟩⟩, ⟨.polynomial 68, [23, 20, 45, 44, 28], ⟨358, true, (14683/100000)⟩⟩]
def state83 : List Endpoint := [⟨358, true, (14683/100000)⟩, ⟨234, true, (16509/125000)⟩, ⟨569, true, (147857/500000)⟩, ⟨489, true, (165431/500000)⟩, ⟨149, true, (15547/50000)⟩, ⟨139, true, (394269/1000000)⟩, ⟨247, true, (171077/500000)⟩, ⟨245, true, (71529/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 69, [1, 42, 7, 46, 28], ⟨248, true, (29767/200000)⟩⟩, ⟨.polynomial 70, [7, 4, 0, 41, 35], ⟨478, true, (144949/1000000)⟩⟩, ⟨.polynomial 73, [53, 4, 51, 20, 15], ⟨269, true, (79139/500000)⟩⟩, ⟨.polynomial 92, [11, 43, 9, 26, 15], ⟨279, true, (159171/1000000)⟩⟩, ⟨.polynomial 25, [3, 47, 7, 57, 54, 31, 37], ⟨346, true, (5899/40000)⟩⟩, ⟨.polynomial 32, [50, 41, 26, 42, 5, 20, 35], ⟨379, true, (67589/500000)⟩⟩, ⟨.polynomial 81, [59, 3, 49], ⟨239, true, (172139/500000)⟩⟩, ⟨.polynomial 40, [55, 3, 44], ⟨259, true, (345171/1000000)⟩⟩]
def state84 : List Endpoint := [⟨259, true, (345171/1000000)⟩, ⟨239, true, (172139/500000)⟩, ⟨379, true, (67589/500000)⟩, ⟨346, true, (5899/40000)⟩, ⟨279, true, (159171/1000000)⟩, ⟨269, true, (79139/500000)⟩, ⟨478, true, (144949/1000000)⟩, ⟨248, true, (29767/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨259, true, (345171/1000000)⟩, ⟨239, true, (172139/500000)⟩, ⟨379, true, (67589/500000)⟩, ⟨346, true, (5899/40000)⟩, ⟨279, true, (159171/1000000)⟩, ⟨269, true, (79139/500000)⟩, ⟨478, true, (144949/1000000)⟩, ⟨248, true, (29767/200000)⟩, ⟨149, true, (15547/50000)⟩, ⟨139, true, (394269/1000000)⟩, ⟨247, true, (171077/500000)⟩, ⟨235, true, (164437/500000)⟩, ⟨56, true, (67149/200000)⟩, ⟨356, true, (71437/500000)⟩, ⟨357, true, (27573/200000)⟩, ⟨368, true, (60987/500000)⟩, ⟨489, false, (44447166223/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 17, 18, 19, 33, 35, 39, 40, 42, 43, 44, 45, 47, 48, 51, 52, 53, 54, 62, 63, 64] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 41, [14, 2, 21], ⟨359, true, (366043/1000000)⟩⟩, ⟨.polynomial 44, [7, 24, 21], ⟨489, true, (330949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [21, 15, 14, 32, 31, 11, 24], ⟨169, true, (104201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [21, 26, 7, 13, 10, 1], ⟨478, true, (144983/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [21, 1, 28, 29, 30, 3], ⟨356, true, (1143/8000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [21, 25, 28, 1, 8, 20, 29], ⟨367, true, (13/125)⟩⟩]
def state85 : List Endpoint := [⟨367, true, (13/125)⟩, ⟨356, true, (1143/8000)⟩, ⟨478, true, (144983/1000000)⟩, ⟨169, true, (104201/500000)⟩, ⟨489, true, (330949/1000000)⟩, ⟨359, true, (366043/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[1]), ((-164437/500000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-172139/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-345171/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-366043/1000000),[])]
def factor5 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-330949/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-15547/50000),[])]
def factor7 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-13/125),[])]
def factor8 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-1143/8000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-27573/200000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-79139/500000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-159171/1000000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨235, true, (164437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((164437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (172139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((172139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (345171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((345171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨359, true, (366043/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((366043/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (330949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((330949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (15547/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((15547/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (13/125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((13/125):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (1143/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((1143/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (27573/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((27573/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (79139/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((79139/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (159171/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((159171/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(532217/1000000)), ((467783/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((281783/1000000),(36681/50000)), ((31/251),(11873/25000)), ((65379/250000),(73863/100000)), ((258709/500000),(220/251)), ((648881/1000000),1), ((31/251),(137097/250000)), ((31/251),(127613/250000)), ((367679/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(532217/1000000)), ((467783/1000000),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((261571/1000000),(73941/100000)), ((31/251),(252777/500000)), ((208657/1000000),(73941/100000)), ((258709/500000),(220/251)), ((648881/1000000),1), ((31/251),(137097/250000)), ((31/251),(127613/250000)), ((367493/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(547621/1000000)⟩, ⟨0,2,true,(452379/1000000)⟩, ⟨1,1,false,(532217/1000000)⟩, ⟨1,2,true,(467783/1000000)⟩, ⟨2,12,false,(132831/250000)⟩, ⟨3,10,true,(648881/1000000)⟩, ⟨4,12,false,(127613/250000)⟩, ⟨5,11,false,(137097/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmppmmm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨6,13,true,(367679/500000)⟩, ⟨7,6,false,(184631/250000)⟩, ⟨8,6,false,(36681/50000)⟩, ⟨9,8,false,(73863/100000)⟩, ⟨10,6,true,(281783/1000000)⟩, ⟨11,8,true,(65379/250000)⟩, ⟨12,7,false,(11873/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmppmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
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
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact coordinate_bounds p hbox hs hstate85


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-343549903753/3451250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((874796806013/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((7307686957341/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((67441583/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4782911291103/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((8218761457341/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2661852968661/69025000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (3,7,9) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (21819589701/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (21819589701/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21819589701/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (44312056939/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((44312056939/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52541180477/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52541180477/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (5752774921/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((5752774921/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (1547867783911/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1547867783911/2750000000000))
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (35907007/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((35907007/62750000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 4 8 9
def clause : Clause := [[(-1,[348, 59]), (-1,[489, 35]), (-1,[389, 45]), (1,[349, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := earSupportTerms (4,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 4 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [98, 83, 95, 91, 25], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [94, 85, 93, 86, 27], ⟨89, true, (125347/1000000)⟩⟩, ⟨.polynomial 2, [99, 62, 97, 67, 18], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [96, 68, 0, 69, 29], ⟨289, true, (73633/250000)⟩⟩, ⟨.polynomial 4, [76, 69, 75, 70, 16], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [73, 66, 70, 69, 22], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 6, [97, 60, 95, 62, 29], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 7, [96, 59, 95, 0, 29], ⟨389, true, (63177/500000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (63177/500000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨289, true, (73633/250000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨89, true, (125347/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 54, 60, 59, 15], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [4, 45, 74, 63, 20], ⟨248, true, (13991/125000)⟩⟩, ⟨.polynomial 10, [65, 46, 64, 49, 21], ⟨148, true, (86549/500000)⟩⟩, ⟨.polynomial 11, [102, 74, 92, 85, 36], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [103, 45, 95, 64, 22], ⟨59, true, (103239/1000000)⟩⟩, ⟨.polynomial 13, [108, 52, 90, 82, 26], ⟨14, true, (62543/500000)⟩⟩, ⟨.polynomial 14, [13, 47, 91, 67, 21], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 15, [104, 51, 13, 69, 21], ⟨48, true, (129707/1000000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (129707/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (62543/500000)⟩, ⟨59, true, (103239/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (86549/500000)⟩, ⟨248, true, (13991/125000)⟩, ⟨356, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [13, 55, 93, 81, 35], ⟨129, true, (55607/500000)⟩⟩, ⟨.polynomial 17, [82, 44, 13, 54, 20], ⟨279, true, (130707/1000000)⟩⟩, ⟨.polynomial 18, [72, 5, 54, 109, 10, 105, 29], ⟨58, true, (71489/250000)⟩⟩, ⟨.polynomial 19, [58, 113, 2, 105, 84, 99, 35], ⟨69, true, (719/6250)⟩⟩, ⟨.polynomial 20, [10, 0, 56, 114, 85, 95, 32], ⟨46, true, (11793/100000)⟩⟩, ⟨.polynomial 21, [91, 96, 85, 5, 89, 2, 45], ⟨456, true, (112899/1000000)⟩⟩, ⟨.polynomial 22, [49, 92, 58, 85, 59, 84, 36], ⟨478, true, (6461/62500)⟩⟩, ⟨.polynomial 23, [9, 11, 63, 114, 102, 79, 33], ⟨47, true, (6591/62500)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (6591/62500)⟩, ⟨478, true, (6461/62500)⟩, ⟨456, true, (112899/1000000)⟩, ⟨46, true, (11793/100000)⟩, ⟨69, true, (719/6250)⟩, ⟨58, true, (71489/250000)⟩, ⟨279, true, (130707/1000000)⟩, ⟨129, true, (55607/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [104, 17, 99, 77, 102, 15, 46], ⟨168, true, (50033/500000)⟩⟩, ⟨.polynomial 25, [15, 71, 61, 98, 90, 72, 37], ⟨346, true, (23023/200000)⟩⟩, ⟨.polynomial 26, [122, 66, 89, 12, 107, 95, 31], ⟨27, true, (66933/500000)⟩⟩, ⟨.polynomial 27, [72, 60, 54, 80, 19, 61, 29], ⟨379, true, (50601/500000)⟩⟩, ⟨.polynomial 28, [19, 105, 110, 76, 118, 61, 50], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 29, [94, 104, 113, 87, 26, 67, 55], ⟨689, true, (72529/500000)⟩⟩, ⟨.polynomial 30, [99, 57, 69, 87, 13, 7, 45], ⟨178, true, (146959/1000000)⟩⟩, ⟨.polynomial 31, [122, 59, 16, 3, 30, 61, 41], ⟨79, true, (48671/500000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (48671/500000)⟩, ⟨178, true, (146959/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨169, true, (7037/62500)⟩, ⟨379, true, (50601/500000)⟩, ⟨27, true, (66933/500000)⟩, ⟨346, true, (23023/200000)⟩, ⟨168, true, (50033/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨79, true, (48671/500000)⟩, ⟨178, true, (146959/1000000)⟩, ⟨689, true, (72529/500000)⟩, ⟨169, true, (7037/62500)⟩, ⟨27, true, (66933/500000)⟩, ⟨346, true, (23023/200000)⟩, ⟨168, true, (50033/500000)⟩, ⟨47, true, (6591/62500)⟩, ⟨478, true, (6461/62500)⟩, ⟨456, true, (112899/1000000)⟩, ⟨46, true, (11793/100000)⟩, ⟨279, true, (130707/1000000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (62543/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (86549/500000)⟩, ⟨248, true, (13991/125000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 104, 105, 107, 108, 109, 111, 113, 114, 121, 122, 123, 126, 127, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 45, 63, 48, 19, 46, 23], ⟨379, true, (1511/12500)⟩⟩, ⟨.polynomial 33, [91, 11, 78], ⟨24, true, (30393/100000)⟩⟩, ⟨.polynomial 34, [6, 87, 75], ⟨25, true, (159933/500000)⟩⟩, ⟨.polynomial 35, [91, 13, 8], ⟨34, true, (65209/200000)⟩⟩, ⟨.polynomial 36, [11, 89, 63], ⟨45, true, (4554/15625)⟩⟩, ⟨.polynomial 37, [12, 5, 59], ⟨49, true, (147899/500000)⟩⟩, ⟨.polynomial 38, [86, 80, 24], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 39, [84, 81, 16], ⟨245, true, (298899/1000000)⟩⟩]
def state4 : List Endpoint := [⟨245, true, (298899/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨49, true, (147899/500000)⟩, ⟨45, true, (4554/15625)⟩, ⟨34, true, (65209/200000)⟩, ⟨25, true, (159933/500000)⟩, ⟨24, true, (30393/100000)⟩, ⟨379, true, (1511/12500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 19, 56], ⟨259, true, (316707/1000000)⟩⟩, ⟨.polynomial 41, [24, 8, 57], ⟨359, true, (345023/1000000)⟩⟩, ⟨.polynomial 42, [75, 72, 16], ⟨138, true, (143033/500000)⟩⟩, ⟨.polynomial 43, [76, 72, 14], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 44, [20, 66, 57], ⟨489, true, (9043/31250)⟩⟩, ⟨.polynomial 45, [65, 62, 14], ⟨158, true, (332959/1000000)⟩⟩, ⟨.polynomial 46, [27], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 47, [75], ⟨134, false, (721/1000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨158, true, (332959/1000000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (9331/31250)⟩, ⟨138, true, (143033/500000)⟩, ⟨359, true, (345023/1000000)⟩, ⟨259, true, (316707/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [82], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [61, 94, 27, 107, 60, 56], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [62, 95, 28, 108, 105, 97, 85], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 92, 104, 23, 108, 12], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [62, 91, 101, 110, 15, 12, 78], ⟨456, true, (158717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 92, 102, 111, 28, 97, 29], ⟨467, true, (132257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [64, 93, 103, 112, 16, 97, 9], ⟨469, true, (17809/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 41, 109, 111, 106, 11, 74], ⟨169, true, (79221/500000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (79221/500000)⟩, ⟨469, true, (17809/50000)⟩, ⟨467, true, (132257/1000000)⟩, ⟨456, true, (158717/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [64, 5, 105, 112, 38, 92, 40], ⟨146, true, (45619/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 6, 106, 113, 109, 89, 26], ⟨167, true, (132647/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [65, 85, 111, 33, 109, 81, 77], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [9, 77, 109, 112, 23, 96, 32], ⟨347, true, (933/6250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [10, 78, 110, 113, 115, 47, 9], ⟨378, true, (143057/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [66, 90, 49, 109, 99, 0, 74], ⟨678, true, (12469/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [66, 9, 104, 107, 121, 44, 43], ⟨16, true, (24831/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [67, 10, 105, 108, 106, 22], ⟨269, true, (5449/40000)⟩⟩]
def state7 : List Endpoint := [⟨269, true, (5449/40000)⟩, ⟨16, true, (24831/250000)⟩, ⟨678, true, (12469/100000)⟩, ⟨378, true, (143057/1000000)⟩, ⟨347, true, (933/6250)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (132647/1000000)⟩, ⟨146, true, (45619/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [16, 7, 97, 37, 124, 30, 123], ⟨26, true, (120207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 87, 32, 5, 18, 47, 116], ⟨17, true, (19861/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [64, 87, 99, 52, 17, 60], ⟨456, false, (428699/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 87, 99, 15, 127, 32, 126], ⟨27, true, (82607/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 7,9, false⟩, [64, 42, 17, 101, 35, 9, 81], ⟨679, true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 13, 98, 102, 103, 27], ⟨356, true, (70021/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 14, 99, 103, 105, 54, 25], ⟨468, true, (130263/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [66, 15, 100, 104, 58, 25, 86], ⟨568, true, (42159/250000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (42159/250000)⟩, ⟨468, true, (130263/1000000)⟩, ⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (82607/500000)⟩, ⟨456, false, (428699/1000000)⟩, ⟨17, true, (19861/200000)⟩, ⟨26, true, (120207/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨568, true, (42159/250000)⟩, ⟨468, true, (130263/1000000)⟩, ⟨356, true, (70021/500000)⟩, ⟨679, true, (25333/250000)⟩, ⟨27, true, (82607/500000)⟩, ⟨456, false, (428699/1000000)⟩, ⟨17, true, (19861/200000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨269, true, (5449/40000)⟩, ⟨16, true, (24831/250000)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (132647/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (17809/50000)⟩, ⟨467, true, (132257/1000000)⟩, ⟨456, true, (158717/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨489, true, (9043/31250)⟩, ⟨139, true, (9331/31250)⟩, ⟨138, true, (143033/500000)⟩, ⟨379, true, (1511/12500)⟩, ⟨689, true, (72529/500000)⟩, ⟨168, true, (50033/500000)⟩, ⟨46, true, (11793/100000)⟩, ⟨129, true, (55607/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨248, true, (13991/125000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨159, false, (5983173/13805000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 39, 42, 46, 50, 52, 53, 57, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 125, 126, 128, 129, 131, 132] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [38, 13, 67, 68, 39, 33], ⟨569, false, (24337/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 61, 63, 66, 29, 86, 10], ⟨67, true, (131361/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 5, 58, 60, 66, 3, 24], ⟨478, true, (16089/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [35, 58, 59, 60, 72, 27, 26], ⟨137, true, (342517/1000000)⟩⟩, ⟨.polynomial 49, [81, 58], ⟨49, true, (322933/1000000)⟩⟩, ⟨.polynomial 50, [92, 55], ⟨58, true, (78261/200000)⟩⟩, ⟨.polynomial 51, [13, 34, 84], ⟨24, true, (331137/1000000)⟩⟩, ⟨.polynomial 52, [11, 91, 82], ⟨25, true, (175607/500000)⟩⟩]
def state9 : List Endpoint := [⟨25, true, (175607/500000)⟩, ⟨24, true, (331137/1000000)⟩, ⟨58, true, (78261/200000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (342517/1000000)⟩, ⟨478, true, (16089/125000)⟩, ⟨67, true, (131361/1000000)⟩, ⟨569, false, (24337/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [94, 90, 26], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 54, [93, 7, 67], ⟨56, true, (317361/1000000)⟩⟩, ⟨.polynomial 55, [91, 86, 12], ⟨235, true, (163021/500000)⟩⟩, ⟨.polynomial 56, [92, 19, 78], ⟨239, true, (12889/40000)⟩⟩, ⟨.polynomial 57, [90, 88, 28], ⟨245, true, (344717/1000000)⟩⟩, ⟨.polynomial 58, [91, 87, 28], ⟨247, true, (318257/1000000)⟩⟩, ⟨.polynomial 59, [90, 87, 14], ⟨258, true, (88659/250000)⟩⟩, ⟨.polynomial 60, [89, 88, 25], ⟨278, true, (31069/100000)⟩⟩]
def state10 : List Endpoint := [⟨278, true, (31069/100000)⟩, ⟨258, true, (88659/250000)⟩, ⟨247, true, (318257/1000000)⟩, ⟨245, true, (344717/1000000)⟩, ⟨239, true, (12889/40000)⟩, ⟨235, true, (163021/500000)⟩, ⟨56, true, (317361/1000000)⟩, ⟨38, true, (304069/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [89, 24, 42], ⟨289, true, (374283/1000000)⟩⟩, ⟨.polynomial 62, [34, 42, 73], ⟨359, true, (87541/250000)⟩⟩, ⟨.polynomial 63, [86, 36, 45], ⟨138, true, (62227/200000)⟩⟩, ⟨.polynomial 64, [87, 86, 32], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 65, [82, 81, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 66, [18, 82, 76], ⟨489, true, (39339/125000)⟩⟩, ⟨.polynomial 67, [82, 80, 34], ⟨156, true, (318647/1000000)⟩⟩, ⟨.polynomial 68, [81, 79, 26], ⟨569, true, (71833/250000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (71833/250000)⟩, ⟨156, true, (318647/1000000)⟩, ⟨489, true, (39339/125000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨289, true, (374283/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 0, [113, 54, 112, 111, 77], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 2, [18, 54, 113, 102, 70], ⟨29, true, (28913/250000)⟩⟩, ⟨.polynomial 4, [106, 103, 14, 57, 68], ⟨234, true, (3587/31250)⟩⟩, ⟨.polynomial 69, [99, 8, 97, 96, 48], ⟨358, true, (71407/500000)⟩⟩, ⟨.polynomial 8, [97, 95, 10, 96, 66], ⟨356, true, (28147/200000)⟩⟩, ⟨.polynomial 70, [2, 93, 16, 99, 49], ⟨248, true, (34913/250000)⟩⟩, ⟨.polynomial 71, [16, 8, 0, 91, 74], ⟨478, true, (12909/100000)⟩⟩, ⟨.polynomial 72, [102, 95, 101, 97, 51], ⟨148, true, (213783/1000000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (213783/1000000)⟩, ⟨478, true, (12909/100000)⟩, ⟨248, true, (34913/250000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨234, true, (3587/31250)⟩, ⟨29, true, (28913/250000)⟩, ⟨13, true, (108073/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [119, 107, 116, 21, 85], ⟨357, true, (137483/1000000)⟩⟩, ⟨.polynomial 73, [102, 97, 5, 99, 67], ⟨345, true, (124369/1000000)⟩⟩, ⟨.polynomial 13, [122, 13, 117, 113, 77], ⟨14, true, (16193/125000)⟩⟩, ⟨.polynomial 14, [10, 94, 118, 104, 73], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 74, [114, 12, 112, 50, 41], ⟨269, true, (349/2500)⟩⟩, ⟨.polynomial 16, [11, 16, 120, 114, 85], ⟨129, true, (23759/200000)⟩⟩, ⟨.polynomial 17, [115, 93, 21, 99, 73], ⟨279, true, (35313/250000)⟩⟩, ⟨.polynomial 19, [18, 46, 1, 67, 116, 48, 84], ⟨69, true, (136329/1000000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (136329/1000000)⟩, ⟨279, true, (35313/250000)⟩, ⟨129, true, (23759/200000)⟩, ⟨269, true, (349/2500)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (16193/125000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨69, true, (136329/1000000)⟩, ⟨279, true, (35313/250000)⟩, ⟨269, true, (349/2500)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (16193/125000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨357, true, (137483/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨478, true, (12909/100000)⟩, ⟨248, true, (34913/250000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (318647/1000000)⟩, ⟨489, true, (39339/125000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨138, true, (62227/200000)⟩, ⟨359, true, (87541/250000)⟩, ⟨278, true, (31069/100000)⟩, ⟨258, true, (88659/250000)⟩, ⟨247, true, (318257/1000000)⟩, ⟨245, true, (344717/1000000)⟩, ⟨56, true, (317361/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (175607/500000)⟩, ⟨58, true, (78261/200000)⟩, ⟨49, true, (322933/1000000)⟩, ⟨137, true, (342517/1000000)⟩, ⟨67, true, (131361/1000000)⟩, ⟨569, false, (24337/40000)⟩, ⟨568, true, (42159/250000)⟩, ⟨468, true, (130263/1000000)⟩, ⟨27, true, (82607/500000)⟩, ⟨17, true, (19861/200000)⟩, ⟨26, true, (120207/1000000)⟩, ⟨16, true, (24831/250000)⟩, ⟨678, true, (12469/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (79221/500000)⟩, ⟨469, true, (17809/50000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨379, true, (1511/12500)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 36, 38, 39, 40, 41, 44, 46, 47, 49, 50, 51, 53, 54, 58, 59, 60, 61, 65, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 20, [9, 0, 14, 35, 85, 90, 55], ⟨46, true, (138519/1000000)⟩⟩, ⟨.polynomial 75, [70, 94, 17, 24, 19, 37, 54], ⟨69, true, (174263/1000000)⟩⟩, ⟨.polynomial 76, [76, 91, 13, 88, 82, 86, 45], ⟨268, true, (99933/1000000)⟩⟩, ⟨.polynomial 23, [7, 9, 75, 97, 37, 8, 56], ⟨47, true, (108047/1000000)⟩⟩, ⟨.polynomial 25, [13, 81, 18, 93, 89, 45, 59], ⟨346, true, (2214/15625)⟩⟩, ⟨.polynomial 77, [88, 19, 24, 78, 25, 76, 62], ⟨578, true, (51993/500000)⟩⟩, ⟨.polynomial 78, [80, 34, 17, 78, 86, 76, 49], ⟨178, true, (175767/1000000)⟩⟩, ⟨.polynomial 79, [86, 97, 10, 48, 19, 38, 69], ⟨168, true, (1703/15625)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (1703/15625)⟩, ⟨178, true, (175767/1000000)⟩, ⟨578, true, (51993/500000)⟩, ⟨346, true, (2214/15625)⟩, ⟨47, true, (108047/1000000)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (174263/1000000)⟩, ⟨46, true, (138519/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [13, 0, 84, 49, 87, 40, 52], ⟨568, true, (189873/1000000)⟩⟩, ⟨.polynomial 81, [16, 86, 26, 49, 89, 48, 53], ⟨689, true, (40343/200000)⟩⟩, ⟨.polynomial 31, [104, 48, 13, 55, 22, 77, 63], ⟨79, true, (59931/500000)⟩⟩, ⟨.polynomial 32, [90, 77, 28, 78, 22, 49, 58], ⟨379, true, (131461/1000000)⟩⟩, ⟨.polynomial 33, [47, 11, 98], ⟨24, true, (175863/500000)⟩⟩, ⟨.polynomial 35, [106, 12, 8], ⟨34, true, (74643/200000)⟩⟩, ⟨.polynomial 82, [107, 12, 91], ⟨39, true, (360263/1000000)⟩⟩, ⟨.polynomial 36, [11, 107, 90], ⟨45, true, (294047/1000000)⟩⟩]
def state15 : List Endpoint := [⟨45, true, (294047/1000000)⟩, ⟨39, true, (360263/1000000)⟩, ⟨34, true, (74643/200000)⟩, ⟨24, true, (175863/500000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨79, true, (59931/500000)⟩, ⟨689, true, (40343/200000)⟩, ⟨568, true, (189873/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [105, 100, 26], ⟨235, true, (65347/200000)⟩⟩, ⟨.polynomial 83, [106, 19, 94], ⟨239, true, (407/1250)⟩⟩, ⟨.polynomial 84, [102, 15, 9], ⟨258, true, (191403/500000)⟩⟩, ⟨.polynomial 85, [101, 16, 56], ⟨278, true, (317623/1000000)⟩⟩, ⟨.polynomial 86, [17, 22, 10], ⟨289, true, (13789/31250)⟩⟩, ⟨.polynomial 41, [27, 9, 88], ⟨359, true, (45243/125000)⟩⟩, ⟨.polynomial 42, [100, 63, 14], ⟨138, true, (320061/1000000)⟩⟩, ⟨.polynomial 44, [31, 94, 89], ⟨489, true, (31509/100000)⟩⟩]
def state16 : List Endpoint := [⟨489, true, (31509/100000)⟩, ⟨138, true, (320061/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨289, true, (13789/31250)⟩, ⟨278, true, (317623/1000000)⟩, ⟨258, true, (191403/500000)⟩, ⟨239, true, (407/1250)⟩, ⟨235, true, (65347/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [94, 18, 17], ⟨158, true, (372753/1000000)⟩⟩, ⟨.polynomial 87, [19, 92, 91], ⟨589, true, (144993/500000)⟩⟩, ⟨.polynomial 46, [29], ⟨13, true, (21621/200000)⟩⟩, ⟨.polynomial 48, [32], ⟨135, false, (875631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [93, 114, 27, 63, 52, 116, 108], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [93, 112, 121, 62, 123, 12], ⟨357, true, (137577/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [94, 113, 122, 63, 56, 11], ⟨578, true, (6521/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [94, 28, 121, 66, 15, 53, 105], ⟨456, true, (8451/50000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (8451/50000)⟩, ⟨578, true, (6521/62500)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (144993/500000)⟩, ⟨158, true, (372753/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [95, 29, 122, 67, 36, 119, 39], ⟨146, true, (48791/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 30, 123, 68, 29, 54, 41], ⟨467, true, (146631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [97, 31, 124, 69, 61, 119, 10], ⟨469, true, (378041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [98, 32, 125, 70, 24, 36, 101], ⟨679, true, (105533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [98, 46, 59, 129, 127, 52, 105], ⟨169, true, (92021/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [98, 8, 127, 130, 71, 65, 30], ⟨167, true, (152123/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [98, 113, 130, 34, 129, 53, 107], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [81, 107, 68, 131, 25, 44, 34], ⟨347, true, (165833/1000000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (165833/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (152123/1000000)⟩, ⟨169, true, (92021/500000)⟩, ⟨679, true, (105533/1000000)⟩, ⟨469, true, (378041/1000000)⟩, ⟨467, true, (146631/1000000)⟩, ⟨146, true, (48791/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, true, (165833/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (152123/1000000)⟩, ⟨169, true, (92021/500000)⟩, ⟨679, true, (105533/1000000)⟩, ⟨469, true, (378041/1000000)⟩, ⟨467, true, (146631/1000000)⟩, ⟨146, true, (48791/250000)⟩, ⟨456, true, (8451/50000)⟩, ⟨578, true, (6521/62500)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨13, true, (21621/200000)⟩, ⟨589, true, (144993/500000)⟩, ⟨158, true, (372753/1000000)⟩, ⟨489, true, (31509/100000)⟩, ⟨138, true, (320061/1000000)⟩, ⟨359, true, (45243/125000)⟩, ⟨289, true, (13789/31250)⟩, ⟨278, true, (317623/1000000)⟩, ⟨239, true, (407/1250)⟩, ⟨39, true, (360263/1000000)⟩, ⟨24, true, (175863/500000)⟩, ⟨379, true, (131461/1000000)⟩, ⟨168, true, (1703/15625)⟩, ⟨346, true, (2214/15625)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (174263/1000000)⟩, ⟨46, true, (138519/1000000)⟩, ⟨269, true, (349/2500)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (16193/125000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨148, true, (213783/1000000)⟩, ⟨248, true, (34913/250000)⟩, ⟨356, true, (28147/200000)⟩, ⟨358, true, (71407/500000)⟩, ⟨156, true, (318647/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨56, true, (317361/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (175607/500000)⟩, ⟨137, true, (342517/1000000)⟩, ⟨67, true, (131361/1000000)⟩, ⟨569, false, (24337/40000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 27, 28, 32, 35, 37, 38, 39, 42, 43, 44, 45, 47, 49, 50, 51, 53, 56, 63, 64, 65, 68, 69, 70, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [46, 69, 44, 93, 41, 37, 11], ⟨378, true, (154597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [62, 79, 31, 91, 21, 0, 68], ⟨678, true, (66081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [62, 10, 87, 89, 98, 34, 33], ⟨16, true, (99961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [51, 10, 82, 29, 100, 26, 99], ⟨26, true, (31593/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [60, 76, 28, 4, 17, 36, 96], ⟨17, true, (25111/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 43, 84, 41, 52, 58], ⟨456, false, (104087/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 77, 49, 16, 103, 48, 102], ⟨27, true, (48501/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [62, 75, 31, 17, 88, 82, 23], ⟨478, true, (133577/1000000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (133577/1000000)⟩, ⟨27, true, (48501/250000)⟩, ⟨456, false, (104087/250000)⟩, ⟨17, true, (25111/250000)⟩, ⟨26, true, (31593/250000)⟩, ⟨16, true, (99961/1000000)⟩, ⟨678, true, (66081/500000)⟩, ⟨378, true, (154597/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 11, 86, 87, 88, 26], ⟨356, true, (71161/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [63, 12, 87, 88, 90, 43, 25], ⟨468, true, (139213/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [64, 13, 88, 89, 22, 80], ⟨156, false, (627057/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [65, 14, 89, 90, 48, 26, 25], ⟨568, true, (96821/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 83, 85, 88, 41, 52, 9], ⟨67, true, (141317/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [64, 80, 85, 5, 99, 32], ⟨279, true, (75053/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [3, 16, 83, 85, 47, 96, 40], ⟨347, true, (171439/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [60, 19, 83, 84, 90, 5, 31], ⟨478, true, (134011/1000000)⟩⟩]
def state20 : List Endpoint := [⟨478, true, (134011/1000000)⟩, ⟨347, true, (171439/1000000)⟩, ⟨279, true, (75053/500000)⟩, ⟨67, true, (141317/1000000)⟩, ⟨568, true, (96821/500000)⟩, ⟨156, false, (627057/1000000)⟩, ⟨468, true, (139213/1000000)⟩, ⟨356, true, (71161/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 83, 84, 25, 111, 57, 38], ⟨37, true, (182443/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [66, 84, 85, 26, 97, 34, 56], ⟨137, true, (373939/1000000)⟩⟩, ⟨.polynomial 53, [112, 109, 29], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 54, [112, 6, 88], ⟨56, true, (327317/1000000)⟩⟩, ⟨.polynomial 55, [110, 105, 11], ⟨235, true, (164161/500000)⟩⟩, ⟨.polynomial 57, [108, 106, 29], ⟨245, true, (17751/50000)⟩⟩, ⟨.polynomial 58, [109, 105, 28], ⟨247, true, (332631/1000000)⟩⟩, ⟨.polynomial 59, [108, 50, 11], ⟨258, true, (15463/40000)⟩⟩]
def state21 : List Endpoint := [⟨258, true, (15463/40000)⟩, ⟨247, true, (332631/1000000)⟩, ⟨245, true, (17751/50000)⟩, ⟨235, true, (164161/500000)⟩, ⟨56, true, (327317/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (373939/1000000)⟩, ⟨37, true, (182443/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨258, true, (15463/40000)⟩, ⟨247, true, (332631/1000000)⟩, ⟨245, true, (17751/50000)⟩, ⟨235, true, (164161/500000)⟩, ⟨56, true, (327317/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (373939/1000000)⟩, ⟨37, true, (182443/500000)⟩, ⟨478, true, (134011/1000000)⟩, ⟨347, true, (171439/1000000)⟩, ⟨279, true, (75053/500000)⟩, ⟨568, true, (96821/500000)⟩, ⟨468, true, (139213/1000000)⟩, ⟨27, true, (48501/250000)⟩, ⟨456, false, (104087/250000)⟩, ⟨17, true, (25111/250000)⟩, ⟨26, true, (31593/250000)⟩, ⟨16, true, (99961/1000000)⟩, ⟨678, true, (66081/500000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (152123/1000000)⟩, ⟨169, true, (92021/500000)⟩, ⟨679, true, (105533/1000000)⟩, ⟨469, true, (378041/1000000)⟩, ⟨146, true, (48791/250000)⟩, ⟨357, true, (137577/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (875631/1000000)⟩, ⟨239, true, (407/1250)⟩, ⟨379, true, (131461/1000000)⟩, ⟨168, true, (1703/15625)⟩, ⟨346, true, (2214/15625)⟩, ⟨268, true, (99933/1000000)⟩, ⟨69, true, (174263/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (124369/1000000)⟩, ⟨248, true, (34913/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 34, 35, 36, 45, 48, 49, 50, 51, 52, 55, 57, 59, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [69, 32, 18], ⟨278, true, (65019/200000)⟩⟩, ⟨.polynomial 88, [32, 67, 25], ⟨134, true, (21493/50000)⟩⟩, ⟨.polynomial 62, [27, 31, 57], ⟨359, true, (181019/500000)⟩⟩, ⟨.polynomial 63, [69, 29, 33], ⟨138, true, (4043/12500)⟩⟩, ⟨.polynomial 64, [70, 69, 25], ⟨139, true, (185021/500000)⟩⟩, ⟨.polynomial 65, [65, 64, 24], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 66, [14, 65, 60], ⟨489, true, (320011/1000000)⟩⟩, ⟨.polynomial 67, [65, 63, 27], ⟨156, true, (338123/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (338123/1000000)⟩, ⟨489, true, (320011/1000000)⟩, ⟨149, true, (38431/125000)⟩, ⟨139, true, (185021/500000)⟩, ⟨138, true, (4043/12500)⟩, ⟨359, true, (181019/500000)⟩, ⟨134, true, (21493/50000)⟩, ⟨278, true, (65019/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 68, [64, 63, 30], ⟨569, true, (291533/1000000)⟩⟩, ⟨.polynomial 0, [92, 43, 91, 90, 61], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 4, [85, 82, 38, 46, 55], ⟨234, true, (62757/500000)⟩⟩, ⟨.polynomial 69, [46, 7, 79, 78, 49], ⟨358, true, (145309/1000000)⟩⟩, ⟨.polynomial 8, [79, 77, 9, 78, 55], ⟨356, true, (28467/200000)⟩⟩, ⟨.polynomial 70, [2, 75, 15, 81, 50], ⟨248, true, (36511/250000)⟩⟩, ⟨.polynomial 71, [15, 7, 0, 73, 61], ⟨478, true, (6847/50000)⟩⟩, ⟨.polynomial 72, [13, 77, 83, 79, 52], ⟨148, true, (215437/1000000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (215437/1000000)⟩, ⟨478, true, (6847/50000)⟩, ⟨248, true, (36511/250000)⟩, ⟨356, true, (28467/200000)⟩, ⟨358, true, (145309/1000000)⟩, ⟨234, true, (62757/500000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨569, true, (291533/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [97, 86, 95, 19, 68], ⟨357, true, (137791/1000000)⟩⟩, ⟨.polynomial 73, [84, 79, 5, 81, 57], ⟨345, true, (62599/500000)⟩⟩, ⟨.polynomial 13, [100, 12, 96, 92, 64], ⟨14, true, (26029/200000)⟩⟩, ⟨.polynomial 14, [9, 76, 97, 86, 62], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 74, [93, 11, 91, 43, 34], ⟨269, true, (149563/1000000)⟩⟩, ⟨.polynomial 20, [7, 54, 14, 37, 93, 98, 66], ⟨46, true, (148811/1000000)⟩⟩, ⟨.polynomial 75, [79, 102, 17, 26, 19, 39, 49], ⟨69, true, (189531/1000000)⟩⟩, ⟨.polynomial 76, [85, 99, 11, 96, 91, 94, 60], ⟨268, true, (100691/1000000)⟩⟩]
def state24 : List Endpoint := [⟨268, true, (100691/1000000)⟩, ⟨69, true, (189531/1000000)⟩, ⟨46, true, (148811/1000000)⟩, ⟨269, true, (149563/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (26029/200000)⟩, ⟨345, true, (62599/500000)⟩, ⟨357, true, (137791/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 23, [5, 7, 84, 105, 39, 6, 51], ⟨47, true, (2171/20000)⟩⟩, ⟨.polynomial 25, [11, 90, 18, 101, 97, 51, 70], ⟨346, true, (145611/1000000)⟩⟩, ⟨.polynomial 77, [96, 19, 25, 87, 26, 85, 73], ⟨578, true, (54733/500000)⟩⟩, ⟨.polynomial 78, [89, 33, 15, 87, 95, 85, 64], ⟨178, true, (7443/40000)⟩⟩, ⟨.polynomial 79, [95, 105, 8, 54, 18, 39, 78], ⟨168, true, (9/80)⟩⟩, ⟨.polynomial 80, [11, 0, 93, 55, 96, 41, 67], ⟨568, true, (20053/100000)⟩⟩, ⟨.polynomial 81, [14, 95, 26, 53, 98, 51, 68], ⟨689, true, (55279/250000)⟩⟩, ⟨.polynomial 31, [112, 50, 11, 60, 21, 86, 58], ⟨79, true, (123969/1000000)⟩⟩]
def state25 : List Endpoint := [⟨79, true, (123969/1000000)⟩, ⟨689, true, (55279/250000)⟩, ⟨568, true, (20053/100000)⟩, ⟨168, true, (9/80)⟩, ⟨178, true, (7443/40000)⟩, ⟨578, true, (54733/500000)⟩, ⟨346, true, (145611/1000000)⟩, ⟨47, true, (2171/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 32, [99, 86, 28, 87, 20, 51, 72], ⟨379, true, (418/3125)⟩⟩, ⟨.polynomial 33, [49, 11, 106], ⟨24, true, (368183/1000000)⟩⟩, ⟨.polynomial 82, [114, 11, 99], ⟨39, true, (375531/1000000)⟩⟩, ⟨.polynomial 36, [10, 114, 98], ⟨45, true, (5891/20000)⟩⟩, ⟨.polynomial 37, [11, 4, 95], ⟨49, true, (325519/1000000)⟩⟩, ⟨.polynomial 38, [113, 108, 24], ⟨235, true, (65667/200000)⟩⟩, ⟨.polynomial 83, [114, 17, 103], ⟨239, true, (335563/1000000)⟩⟩, ⟨.polynomial 84, [110, 15, 9], ⟨258, true, (394221/1000000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (394221/1000000)⟩, ⟨239, true, (335563/1000000)⟩, ⟨235, true, (65667/200000)⟩, ⟨49, true, (325519/1000000)⟩, ⟨45, true, (5891/20000)⟩, ⟨39, true, (375531/1000000)⟩, ⟨24, true, (368183/1000000)⟩, ⟨379, true, (418/3125)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨258, true, (394221/1000000)⟩, ⟨239, true, (335563/1000000)⟩, ⟨235, true, (65667/200000)⟩, ⟨49, true, (325519/1000000)⟩, ⟨45, true, (5891/20000)⟩, ⟨39, true, (375531/1000000)⟩, ⟨24, true, (368183/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨79, true, (123969/1000000)⟩, ⟨689, true, (55279/250000)⟩, ⟨568, true, (20053/100000)⟩, ⟨168, true, (9/80)⟩, ⟨178, true, (7443/40000)⟩, ⟨578, true, (54733/500000)⟩, ⟨346, true, (145611/1000000)⟩, ⟨47, true, (2171/20000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (189531/1000000)⟩, ⟨46, true, (148811/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨14, true, (26029/200000)⟩, ⟨345, true, (62599/500000)⟩, ⟨357, true, (137791/1000000)⟩, ⟨148, true, (215437/1000000)⟩, ⟨478, true, (6847/50000)⟩, ⟨248, true, (36511/250000)⟩, ⟨356, true, (28467/200000)⟩, ⟨156, true, (338123/1000000)⟩, ⟨139, true, (185021/500000)⟩, ⟨247, true, (332631/1000000)⟩, ⟨245, true, (17751/50000)⟩, ⟨56, true, (327317/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨137, true, (373939/1000000)⟩, ⟨37, true, (182443/500000)⟩, ⟨347, true, (171439/1000000)⟩, ⟨279, true, (75053/500000)⟩, ⟨27, true, (48501/250000)⟩, ⟨17, true, (25111/250000)⟩, ⟨26, true, (31593/250000)⟩, ⟨146, true, (48791/250000)⟩, ⟨368, true, (15181/125000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 32, 35, 41, 42, 44, 45, 46, 47, 49, 50, 53, 55, 56, 64, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 89, [14, 71, 40], ⟨134, true, (17351/40000)⟩⟩, ⟨.polynomial 41, [23, 8, 61], ⟨359, true, (364551/1000000)⟩⟩, ⟨.polynomial 42, [73, 43, 13], ⟨138, true, (81737/250000)⟩⟩, ⟨.polynomial 44, [27, 67, 62], ⟨489, true, (16147/50000)⟩⟩, ⟨.polynomial 46, [23], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (22649/40000)⟩⟩, ⟨.polynomial 48, [27], ⟨135, false, (437401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 85, 25, 46, 39, 87, 80], ⟨368, true, (121903/1000000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨145, false, (22649/40000)⟩, ⟨13, true, (10811/100000)⟩, ⟨489, true, (16147/50000)⟩, ⟨138, true, (81737/250000)⟩, ⟨359, true, (364551/1000000)⟩, ⟨134, true, (17351/40000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 83, 92, 45, 94, 10], ⟨357, true, (2153/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 25, 91, 48, 13, 39, 76], ⟨456, true, (3421/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [66, 26, 92, 49, 30, 89, 33], ⟨146, true, (196807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 27, 93, 50, 26, 40, 35], ⟨467, true, (75619/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [68, 28, 94, 51, 15, 89, 8], ⟨469, true, (383699/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [69, 29, 95, 52, 21, 49, 72], ⟨679, true, (10773/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 40, 45, 99, 97, 42, 76], ⟨169, true, (98229/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 6, 99, 49, 98, 43, 77], ⟨179, true, (24479/200000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (24479/200000)⟩, ⟨169, true, (98229/500000)⟩, ⟨679, true, (10773/100000)⟩, ⟨469, true, (383699/1000000)⟩, ⟨467, true, (75619/500000)⟩, ⟨146, true, (196807/1000000)⟩, ⟨456, true, (3421/20000)⟩, ⟨357, true, (2153/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 8, 98, 101, 54, 49, 28], ⟨167, true, (159781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 7, 93, 95, 104, 37, 36], ⟨16, true, (100043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [70, 82, 54, 47, 43, 14], ⟨478, true, (34513/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [62, 8, 90, 33, 107, 25, 106], ⟨26, true, (25699/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [69, 84, 27, 55, 15, 40, 103], ⟨17, true, (50321/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 48, 92, 47, 63, 15], ⟨456, false, (8109/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [15, 85, 55, 13, 64, 65], ⟨347, false, (466957/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [71, 8, 93, 94, 95, 21], ⟨356, true, (71337/500000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (71337/500000)⟩, ⟨347, false, (466957/1000000)⟩, ⟨456, false, (8109/20000)⟩, ⟨17, true, (50321/500000)⟩, ⟨26, true, (25699/200000)⟩, ⟨478, true, (34513/250000)⟩, ⟨16, true, (100043/1000000)⟩, ⟨167, true, (159781/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [72, 9, 94, 95, 97, 47, 20], ⟨468, true, (70247/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [73, 10, 95, 96, 18, 87], ⟨156, false, (156613/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [73, 10, 90, 91, 1, 37, 35], ⟨678, true, (68001/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 86, 91, 8, 41, 19, 97], ⟨367, true, (51889/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 89, 91, 49, 27, 42], ⟨347, true, (87019/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 41, 42, 92, 60, 11, 111], ⟨67, true, (29173/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [74, 89, 90, 43, 116, 62, 35], ⟨37, true, (185053/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [75, 90, 91, 44, 103, 28, 59], ⟨137, true, (383039/1000000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (383039/1000000)⟩, ⟨37, true, (185053/500000)⟩, ⟨67, true, (29173/200000)⟩, ⟨347, true, (87019/500000)⟩, ⟨367, true, (51889/500000)⟩, ⟨678, true, (68001/500000)⟩, ⟨156, false, (156613/250000)⟩, ⟨468, true, (70247/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨137, true, (383039/1000000)⟩, ⟨37, true, (185053/500000)⟩, ⟨67, true, (29173/200000)⟩, ⟨347, true, (87019/500000)⟩, ⟨367, true, (51889/500000)⟩, ⟨678, true, (68001/500000)⟩, ⟨468, true, (70247/500000)⟩, ⟨356, true, (71337/500000)⟩, ⟨347, false, (466957/1000000)⟩, ⟨456, false, (8109/20000)⟩, ⟨17, true, (50321/500000)⟩, ⟨26, true, (25699/200000)⟩, ⟨478, true, (34513/250000)⟩, ⟨16, true, (100043/1000000)⟩, ⟨167, true, (159781/1000000)⟩, ⟨179, true, (24479/200000)⟩, ⟨169, true, (98229/500000)⟩, ⟨679, true, (10773/100000)⟩, ⟨469, true, (383699/1000000)⟩, ⟨467, true, (75619/500000)⟩, ⟨146, true, (196807/1000000)⟩, ⟨456, true, (3421/20000)⟩, ⟨357, true, (2153/15625)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (437401/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨258, true, (394221/1000000)⟩, ⟨239, true, (335563/1000000)⟩, ⟨379, true, (418/3125)⟩, ⟨568, true, (20053/100000)⟩, ⟨168, true, (9/80)⟩, ⟨346, true, (145611/1000000)⟩, ⟨268, true, (100691/1000000)⟩, ⟨69, true, (189531/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (62599/500000)⟩, ⟨248, true, (36511/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 32, 33, 39, 42, 43, 46, 48, 49, 51, 53, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [80, 77, 23], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 54, [80, 3, 57], ⟨56, true, (66373/200000)⟩⟩, ⟨.polynomial 55, [78, 73, 9], ⟨235, true, (164337/500000)⟩⟩, ⟨.polynomial 90, [79, 72, 7], ⟨237, true, (144889/500000)⟩⟩, ⟨.polynomial 57, [77, 75, 25], ⟨245, true, (7141/20000)⟩⟩, ⟨.polynomial 58, [78, 74, 24], ⟨247, true, (168619/500000)⟩⟩, ⟨.polynomial 60, [75, 38, 11], ⟨278, true, (329693/1000000)⟩⟩, ⟨.polynomial 88, [38, 73, 27], ⟨134, true, (217709/500000)⟩⟩]
def state31 : List Endpoint := [⟨134, true, (217709/500000)⟩, ⟨278, true, (329693/1000000)⟩, ⟨247, true, (168619/500000)⟩, ⟨245, true, (7141/20000)⟩, ⟨237, true, (144889/500000)⟩, ⟨235, true, (164337/500000)⟩, ⟨56, true, (66373/200000)⟩, ⟨38, true, (307903/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [30, 36, 63], ⟨359, true, (45569/125000)⟩⟩, ⟨.polynomial 63, [75, 32, 39], ⟨138, true, (327403/1000000)⟩⟩, ⟨.polynomial 64, [76, 75, 26], ⟨139, true, (191229/500000)⟩⟩, ⟨.polynomial 65, [71, 70, 26], ⟨149, true, (61679/200000)⟩⟩, ⟨.polynomial 66, [24, 71, 66], ⟨489, true, (81013/250000)⟩⟩, ⟨.polynomial 67, [71, 69, 27], ⟨156, true, (345781/1000000)⟩⟩, ⟨.polynomial 68, [70, 69, 31], ⟨569, true, (29373/100000)⟩⟩, ⟨.polynomial 4, [90, 87, 42, 51, 60], ⟨234, true, (129549/1000000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (129549/1000000)⟩, ⟨569, true, (29373/100000)⟩, ⟨156, true, (345781/1000000)⟩, ⟨489, true, (81013/250000)⟩, ⟨149, true, (61679/200000)⟩, ⟨139, true, (191229/500000)⟩, ⟨138, true, (327403/1000000)⟩, ⟨359, true, (45569/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [51, 6, 84, 83, 54], ⟨358, true, (146369/1000000)⟩⟩, ⟨.polynomial 70, [1, 79, 12, 85, 54], ⟨248, true, (147887/1000000)⟩⟩, ⟨.polynomial 71, [12, 5, 0, 77, 65], ⟨478, true, (140373/1000000)⟩⟩, ⟨.polynomial 72, [11, 81, 87, 83, 56], ⟨148, true, (217127/1000000)⟩⟩, ⟨.polynomial 11, [101, 90, 99, 17, 72], ⟨357, true, (68919/500000)⟩⟩, ⟨.polynomial 73, [88, 83, 4, 85, 61], ⟨345, true, (125551/1000000)⟩⟩, ⟨.polynomial 13, [104, 10, 100, 96, 68], ⟨14, true, (65157/500000)⟩⟩, ⟨.polynomial 74, [96, 8, 94, 41, 32], ⟨269, true, (31077/200000)⟩⟩]
def state33 : List Endpoint := [⟨269, true, (31077/200000)⟩, ⟨14, true, (65157/500000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨357, true, (68919/500000)⟩, ⟨148, true, (217127/1000000)⟩, ⟨478, true, (140373/1000000)⟩, ⟨248, true, (147887/1000000)⟩, ⟨358, true, (146369/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 91, [20, 83, 18, 52, 32], ⟨279, true, (77157/500000)⟩⟩, ⟨.polynomial 20, [7, 58, 12, 36, 97, 102, 70], ⟨46, true, (153121/1000000)⟩⟩, ⟨.polynomial 75, [83, 106, 15, 24, 17, 39, 50], ⟨69, true, (98333/500000)⟩⟩, ⟨.polynomial 76, [89, 103, 10, 100, 95, 98, 64], ⟨268, true, (50507/500000)⟩⟩, ⟨.polynomial 23, [5, 7, 88, 109, 38, 6, 52], ⟨47, true, (21751/200000)⟩⟩, ⟨.polynomial 25, [11, 94, 16, 105, 101, 52, 74], ⟨346, true, (36649/250000)⟩⟩, ⟨.polynomial 77, [100, 17, 23, 91, 56, 89, 77], ⟨578, true, (111193/1000000)⟩⟩, ⟨.polynomial 78, [93, 31, 14, 91, 99, 89, 68], ⟨178, true, (189163/1000000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (189163/1000000)⟩, ⟨578, true, (111193/1000000)⟩, ⟨346, true, (36649/250000)⟩, ⟨47, true, (21751/200000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (98333/500000)⟩, ⟨46, true, (153121/1000000)⟩, ⟨279, true, (77157/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 79, [99, 109, 66, 55, 57, 61, 82], ⟨168, true, (56703/500000)⟩⟩, ⟨.polynomial 80, [11, 0, 97, 56, 100, 39, 71], ⟨568, true, (25269/125000)⟩⟩, ⟨.polynomial 81, [14, 99, 24, 52, 102, 50, 72], ⟨689, true, (227583/1000000)⟩⟩, ⟨.polynomial 31, [116, 50, 69, 63, 60, 90, 59], ⟨79, true, (62561/500000)⟩⟩, ⟨.polynomial 32, [103, 90, 26, 91, 19, 51, 76], ⟨379, true, (67259/500000)⟩⟩, ⟨.polynomial 33, [48, 11, 110], ⟨24, true, (46827/125000)⟩⟩, ⟨.polynomial 82, [118, 11, 103], ⟨39, true, (191333/500000)⟩⟩, ⟨.polynomial 36, [10, 118, 102], ⟨45, true, (58951/200000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (58951/200000)⟩, ⟨39, true, (191333/500000)⟩, ⟨24, true, (46827/125000)⟩, ⟨379, true, (67259/500000)⟩, ⟨79, true, (62561/500000)⟩, ⟨689, true, (227583/1000000)⟩, ⟨568, true, (25269/125000)⟩, ⟨168, true, (56703/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨45, true, (58951/200000)⟩, ⟨39, true, (191333/500000)⟩, ⟨24, true, (46827/125000)⟩, ⟨379, true, (67259/500000)⟩, ⟨79, true, (62561/500000)⟩, ⟨689, true, (227583/1000000)⟩, ⟨568, true, (25269/125000)⟩, ⟨168, true, (56703/500000)⟩, ⟨178, true, (189163/1000000)⟩, ⟨578, true, (111193/1000000)⟩, ⟨346, true, (36649/250000)⟩, ⟨47, true, (21751/200000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (98333/500000)⟩, ⟨46, true, (153121/1000000)⟩, ⟨279, true, (77157/500000)⟩, ⟨269, true, (31077/200000)⟩, ⟨14, true, (65157/500000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨357, true, (68919/500000)⟩, ⟨148, true, (217127/1000000)⟩, ⟨478, true, (140373/1000000)⟩, ⟨248, true, (147887/1000000)⟩, ⟨156, true, (345781/1000000)⟩, ⟨139, true, (191229/500000)⟩, ⟨247, true, (168619/500000)⟩, ⟨245, true, (7141/20000)⟩, ⟨56, true, (66373/200000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨137, true, (383039/1000000)⟩, ⟨37, true, (185053/500000)⟩, ⟨347, true, (87019/500000)⟩, ⟨356, true, (71337/500000)⟩, ⟨17, true, (50321/500000)⟩, ⟨26, true, (25699/200000)⟩, ⟨146, true, (196807/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 29, 34, 35, 38, 39, 40, 41, 43, 47, 50, 51, 60, 63, 65, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [11, 4, 61], ⟨49, true, (326877/1000000)⟩⟩, ⟨.polynomial 83, [79, 17, 68], ⟨239, true, (68277/200000)⟩⟩, ⟨.polynomial 84, [75, 14, 8], ⟨258, true, (198083/500000)⟩⟩, ⟨.polynomial 89, [13, 71, 38], ⟨134, true, (436403/1000000)⟩⟩, ⟨.polynomial 41, [23, 7, 61], ⟨359, true, (91339/250000)⟩⟩, ⟨.polynomial 42, [73, 41, 12], ⟨138, true, (328309/1000000)⟩⟩, ⟨.polynomial 44, [27, 67, 62], ⟨489, true, (326373/1000000)⟩⟩, ⟨.polynomial 92, [32, 62], ⟨47, true, (4391/40000)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (4391/40000)⟩, ⟨489, true, (326373/1000000)⟩, ⟨138, true, (328309/1000000)⟩, ⟨359, true, (91339/250000)⟩, ⟨134, true, (436403/1000000)⟩, ⟨258, true, (198083/500000)⟩, ⟨239, true, (68277/200000)⟩, ⟨49, true, (326877/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [4], ⟨145, false, (563597/1000000)⟩⟩, ⟨.polynomial 48, [27], ⟨135, false, (874449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 85, 24, 44, 38, 87, 80], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 23, 90, 45, 11, 37, 75], ⟨456, true, (17153/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 24, 91, 46, 29, 88, 32], ⟨146, true, (197607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 25, 92, 47, 5, 38, 34], ⟨467, true, (76807/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 26, 93, 48, 13, 88, 7], ⟨469, true, (38621/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [68, 27, 94, 49, 19, 30, 71], ⟨679, true, (21727/200000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (21727/200000)⟩, ⟨469, true, (38621/100000)⟩, ⟨467, true, (76807/500000)⟩, ⟨146, true, (197607/1000000)⟩, ⟨456, true, (17153/100000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (874449/1000000)⟩, ⟨145, false, (563597/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 48, 43, 98, 96, 40, 75], ⟨169, true, (50649/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 36, 98, 47, 97, 41, 76], ⟨179, true, (1933/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 7, 97, 100, 51, 47, 26], ⟨167, true, (161927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 7, 92, 94, 103, 36, 57], ⟨16, true, (20013/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [69, 81, 35, 45, 42, 13], ⟨478, true, (70633/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 8, 89, 31, 106, 23, 105], ⟨26, true, (32331/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 83, 25, 53, 59, 39, 102], ⟨17, true, (100703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 46, 91, 55, 62, 14], ⟨456, false, (401797/1000000)⟩⟩]
def state38 : List Endpoint := [⟨456, false, (401797/1000000)⟩, ⟨17, true, (100703/1000000)⟩, ⟨26, true, (32331/250000)⟩, ⟨478, true, (70633/500000)⟩, ⟨16, true, (20013/200000)⟩, ⟨167, true, (161927/1000000)⟩, ⟨179, true, (1933/15625)⟩, ⟨169, true, (50649/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 84, 53, 43, 63, 64], ⟨347, false, (57817/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 8, 92, 93, 94, 20], ⟨356, true, (71391/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 9, 93, 94, 96, 46, 19], ⟨468, true, (2206/15625)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 10, 94, 95, 17, 86], ⟨156, false, (313097/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 10, 89, 90, 1, 35, 33], ⟨678, true, (4307/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [72, 85, 90, 8, 39, 18, 96], ⟨367, true, (25979/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 88, 90, 48, 26, 40], ⟨347, true, (174843/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 39, 40, 91, 58, 11, 110], ⟨67, true, (147769/1000000)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (147769/1000000)⟩, ⟨347, true, (174843/1000000)⟩, ⟨367, true, (25979/250000)⟩, ⟨678, true, (4307/31250)⟩, ⟨156, false, (313097/500000)⟩, ⟨468, true, (2206/15625)⟩, ⟨356, true, (71391/500000)⟩, ⟨347, false, (57817/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [73, 88, 89, 41, 115, 60, 33], ⟨37, true, (185871/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 89, 90, 42, 102, 27, 57], ⟨137, true, (386099/1000000)⟩⟩, ⟨.polynomial 53, [116, 113, 23], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 93, [27, 116, 100], ⟨45, true, (11831/40000)⟩⟩, ⟨.polynomial 54, [117, 4, 94], ⟨56, true, (333769/1000000)⟩⟩, ⟨.polynomial 55, [115, 110, 11], ⟨235, true, (164391/500000)⟩⟩, ⟨.polynomial 90, [116, 109, 8], ⟨237, true, (72479/250000)⟩⟩, ⟨.polynomial 57, [114, 112, 27], ⟨245, true, (35753/100000)⟩⟩]
def state40 : List Endpoint := [⟨245, true, (35753/100000)⟩, ⟨237, true, (72479/250000)⟩, ⟨235, true, (164391/500000)⟩, ⟨56, true, (333769/1000000)⟩, ⟨45, true, (11831/40000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (386099/1000000)⟩, ⟨37, true, (185871/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨245, true, (35753/100000)⟩, ⟨237, true, (72479/250000)⟩, ⟨235, true, (164391/500000)⟩, ⟨56, true, (333769/1000000)⟩, ⟨45, true, (11831/40000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (386099/1000000)⟩, ⟨37, true, (185871/500000)⟩, ⟨347, true, (174843/1000000)⟩, ⟨678, true, (4307/31250)⟩, ⟨468, true, (2206/15625)⟩, ⟨356, true, (71391/500000)⟩, ⟨347, false, (57817/125000)⟩, ⟨456, false, (401797/1000000)⟩, ⟨17, true, (100703/1000000)⟩, ⟨26, true, (32331/250000)⟩, ⟨478, true, (70633/500000)⟩, ⟨16, true, (20013/200000)⟩, ⟨167, true, (161927/1000000)⟩, ⟨179, true, (1933/15625)⟩, ⟨169, true, (50649/250000)⟩, ⟨679, true, (21727/200000)⟩, ⟨469, true, (38621/100000)⟩, ⟨467, true, (76807/500000)⟩, ⟨146, true, (197607/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (874449/1000000)⟩, ⟨47, true, (4391/40000)⟩, ⟨359, true, (91339/250000)⟩, ⟨258, true, (198083/500000)⟩, ⟨239, true, (68277/200000)⟩, ⟨379, true, (67259/500000)⟩, ⟨568, true, (25269/125000)⟩, ⟨168, true, (56703/500000)⟩, ⟨346, true, (36649/250000)⟩, ⟨268, true, (50507/500000)⟩, ⟨69, true, (98333/500000)⟩, ⟨345, true, (125551/1000000)⟩, ⟨248, true, (147887/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 35, 37, 38, 43, 46, 47, 50, 52, 53, 58, 62, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [77, 73, 23], ⟨247, true, (169807/500000)⟩⟩, ⟨.polynomial 60, [74, 36, 10], ⟨278, true, (165919/500000)⟩⟩, ⟨.polynomial 88, [36, 72, 26], ⟨134, true, (437203/1000000)⟩⟩, ⟨.polynomial 94, [11, 34, 66], ⟨349, true, (402361/1000000)⟩⟩, ⟨.polynomial 63, [74, 29, 37], ⟨138, true, (328371/1000000)⟩⟩, ⟨.polynomial 64, [75, 74, 25], ⟨139, true, (97149/250000)⟩⟩, ⟨.polynomial 65, [70, 69, 25], ⟨149, true, (19357/62500)⟩⟩, ⟨.polynomial 66, [23, 70, 65], ⟨489, true, (163633/500000)⟩⟩]
def state41 : List Endpoint := [⟨489, true, (163633/500000)⟩, ⟨149, true, (19357/62500)⟩, ⟨139, true, (97149/250000)⟩, ⟨138, true, (328371/1000000)⟩, ⟨349, true, (402361/1000000)⟩, ⟨134, true, (437203/1000000)⟩, ⟨278, true, (165919/500000)⟩, ⟨247, true, (169807/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 67, [70, 68, 26], ⟨156, true, (347927/1000000)⟩⟩, ⟨.polynomial 68, [69, 68, 30], ⟨569, true, (58927/200000)⟩⟩, ⟨.polynomial 4, [89, 86, 40, 48, 59], ⟨234, true, (32809/250000)⟩⟩, ⟨.polynomial 69, [48, 6, 83, 82, 53], ⟨358, true, (73349/500000)⟩⟩, ⟨.polynomial 95, [84, 6, 8, 7, 54], ⟨389, true, (116687/500000)⟩⟩, ⟨.polynomial 70, [2, 79, 13, 85, 54], ⟨248, true, (74273/500000)⟩⟩, ⟨.polynomial 71, [13, 6, 0, 77, 65], ⟨478, true, (71283/500000)⟩⟩, ⟨.polynomial 72, [12, 81, 87, 83, 56], ⟨148, true, (217669/1000000)⟩⟩]
def state42 : List Endpoint := [⟨148, true, (217669/1000000)⟩, ⟨478, true, (71283/500000)⟩, ⟨248, true, (74273/500000)⟩, ⟨389, true, (116687/500000)⟩, ⟨358, true, (73349/500000)⟩, ⟨234, true, (32809/250000)⟩, ⟨569, true, (58927/200000)⟩, ⟨156, true, (347927/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 11, [101, 90, 99, 18, 72], ⟨357, true, (137853/1000000)⟩⟩, ⟨.polynomial 73, [88, 83, 5, 85, 61], ⟨345, true, (6283/50000)⟩⟩, ⟨.polynomial 13, [104, 11, 100, 96, 68], ⟨14, true, (32637/250000)⟩⟩, ⟨.polynomial 74, [96, 9, 94, 41, 32], ⟨269, true, (39397/250000)⟩⟩, ⟨.polynomial 91, [21, 83, 19, 51, 32], ⟨279, true, (157061/1000000)⟩⟩, ⟨.polynomial 20, [7, 57, 13, 36, 97, 102, 70], ⟨46, true, (77627/500000)⟩⟩, ⟨.polynomial 75, [83, 106, 16, 25, 50, 39, 48], ⟨69, true, (100011/500000)⟩⟩, ⟨.polynomial 76, [89, 103, 11, 100, 95, 98, 64], ⟨268, true, (50557/500000)⟩⟩]
def state43 : List Endpoint := [⟨268, true, (50557/500000)⟩, ⟨69, true, (100011/500000)⟩, ⟨46, true, (77627/500000)⟩, ⟨279, true, (157061/1000000)⟩, ⟨269, true, (39397/250000)⟩, ⟨14, true, (32637/250000)⟩, ⟨345, true, (6283/50000)⟩, ⟨357, true, (137853/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 25, [10, 93, 16, 104, 100, 49, 73], ⟨346, true, (9191/62500)⟩⟩, ⟨.polynomial 77, [99, 17, 23, 90, 54, 88, 76], ⟨578, true, (3499/31250)⟩⟩, ⟨.polynomial 96, [98, 45, 18, 32, 13, 90, 74], ⟨178, true, (47833/250000)⟩⟩, ⟨.polynomial 79, [98, 108, 67, 52, 66, 59, 81], ⟨168, true, (56807/500000)⟩⟩, ⟨.polynomial 80, [10, 0, 96, 53, 99, 38, 70], ⟨568, true, (101447/500000)⟩⟩, ⟨.polynomial 81, [13, 98, 24, 51, 101, 49, 71], ⟨689, true, (230103/1000000)⟩⟩, ⟨.polynomial 31, [115, 49, 70, 61, 69, 89, 56], ⟨79, true, (126311/1000000)⟩⟩, ⟨.polynomial 32, [102, 89, 26, 90, 19, 50, 75], ⟨379, true, (134903/1000000)⟩⟩]
def state44 : List Endpoint := [⟨379, true, (134903/1000000)⟩, ⟨79, true, (126311/1000000)⟩, ⟨689, true, (230103/1000000)⟩, ⟨568, true, (101447/500000)⟩, ⟨168, true, (56807/500000)⟩, ⟨178, true, (47833/250000)⟩, ⟨578, true, (3499/31250)⟩, ⟨346, true, (9191/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨379, true, (134903/1000000)⟩, ⟨79, true, (126311/1000000)⟩, ⟨689, true, (230103/1000000)⟩, ⟨568, true, (101447/500000)⟩, ⟨168, true, (56807/500000)⟩, ⟨178, true, (47833/250000)⟩, ⟨578, true, (3499/31250)⟩, ⟨346, true, (9191/62500)⟩, ⟨268, true, (50557/500000)⟩, ⟨69, true, (100011/500000)⟩, ⟨46, true, (77627/500000)⟩, ⟨279, true, (157061/1000000)⟩, ⟨269, true, (39397/250000)⟩, ⟨14, true, (32637/250000)⟩, ⟨345, true, (6283/50000)⟩, ⟨357, true, (137853/1000000)⟩, ⟨148, true, (217669/1000000)⟩, ⟨478, true, (71283/500000)⟩, ⟨248, true, (74273/500000)⟩, ⟨156, true, (347927/1000000)⟩, ⟨139, true, (97149/250000)⟩, ⟨247, true, (169807/500000)⟩, ⟨245, true, (35753/100000)⟩, ⟨56, true, (333769/1000000)⟩, ⟨45, true, (11831/40000)⟩, ⟨38, true, (61593/200000)⟩, ⟨137, true, (386099/1000000)⟩, ⟨37, true, (185871/500000)⟩, ⟨347, true, (174843/1000000)⟩, ⟨356, true, (71391/500000)⟩, ⟨17, true, (100703/1000000)⟩, ⟨26, true, (32331/250000)⟩, ⟨146, true, (197607/1000000)⟩, ⟨368, true, (24393/200000)⟩, ⟨47, true, (4391/40000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 26, 31, 32, 35, 36, 37, 38, 39, 40, 43, 46, 47, 56, 57, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 33, [31, 10, 73], ⟨24, true, (188789/500000)⟩⟩, ⟨.polynomial 82, [81, 10, 66], ⟨39, true, (193011/500000)⟩⟩, ⟨.polynomial 37, [36, 3, 61], ⟨49, true, (164543/500000)⟩⟩, ⟨.polynomial 83, [79, 15, 68], ⟨239, true, (85897/250000)⟩⟩, ⟨.polynomial 84, [75, 12, 7], ⟨258, true, (24813/62500)⟩⟩, ⟨.polynomial 89, [12, 71, 37], ⟨134, true, (437663/1000000)⟩⟩, ⟨.polynomial 41, [21, 6, 61], ⟨359, true, (91439/250000)⟩⟩, ⟨.polynomial 42, [73, 40, 11], ⟨138, true, (328579/1000000)⟩⟩]
def state45 : List Endpoint := [⟨138, true, (328579/1000000)⟩, ⟨359, true, (91439/250000)⟩, ⟨134, true, (437663/1000000)⟩, ⟨258, true, (24813/62500)⟩, ⟨239, true, (85897/250000)⟩, ⟨49, true, (164543/500000)⟩, ⟨39, true, (193011/500000)⟩, ⟨24, true, (188789/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [25, 67, 62], ⟨489, true, (164283/500000)⟩⟩, ⟨.polynomial 92, [30, 62], ⟨47, true, (27637/250000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (562337/1000000)⟩⟩, ⟨.polynomial 48, [25], ⟨135, false, (43717/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 85, 22, 43, 37, 87, 80], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 21, 90, 44, 37, 35, 75], ⟨456, true, (171823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [65, 22, 91, 45, 27, 88, 30], ⟨146, true, (98999/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [66, 23, 92, 46, 5, 36, 32], ⟨467, true, (38753/250000)⟩⟩]
def state46 : List Endpoint := [⟨467, true, (38753/250000)⟩, ⟨146, true, (98999/500000)⟩, ⟨456, true, (171823/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (43717/50000)⟩, ⟨145, false, (562337/1000000)⟩, ⟨47, true, (27637/250000)⟩, ⟨489, true, (164283/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [67, 24, 93, 47, 13, 88, 7], ⟨469, true, (388049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [68, 25, 94, 48, 18, 28, 71], ⟨679, true, (109297/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 47, 41, 98, 96, 38, 75], ⟨169, true, (102781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 34, 98, 46, 97, 39, 76], ⟨179, true, (31091/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 7, 97, 100, 50, 46, 25], ⟨167, true, (10177/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 7, 92, 94, 103, 34, 57], ⟨16, true, (100097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [69, 81, 33, 43, 40, 13], ⟨478, true, (14307/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [61, 8, 89, 30, 106, 22, 105], ⟨26, true, (129707/1000000)⟩⟩]
def state47 : List Endpoint := [⟨26, true, (129707/1000000)⟩, ⟨478, true, (14307/100000)⟩, ⟨16, true, (100097/1000000)⟩, ⟨167, true, (10177/62500)⟩, ⟨179, true, (31091/250000)⟩, ⟨169, true, (102781/500000)⟩, ⟨679, true, (109297/1000000)⟩, ⟨469, true, (388049/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [68, 83, 24, 52, 59, 37, 102], ⟨17, true, (50379/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 44, 91, 54, 62, 14], ⟨456, false, (10013/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 84, 52, 41, 63, 64], ⟨347, false, (461051/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 8, 92, 93, 94, 20], ⟨356, true, (35709/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 9, 93, 94, 96, 44, 19], ⟨468, true, (141553/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 10, 94, 95, 17, 86], ⟨156, false, (313057/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 10, 89, 90, 1, 34, 32], ⟨678, true, (17309/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [72, 85, 90, 8, 38, 18, 96], ⟨367, true, (51989/500000)⟩⟩]
def state48 : List Endpoint := [⟨367, true, (51989/500000)⟩, ⟨678, true, (17309/125000)⟩, ⟨156, false, (313057/500000)⟩, ⟨468, true, (141553/1000000)⟩, ⟨356, true, (35709/250000)⟩, ⟨347, false, (461051/1000000)⟩, ⟨456, false, (10013/25000)⟩, ⟨17, true, (50379/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 88, 90, 46, 26, 39], ⟨347, true, (175181/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [73, 38, 39, 91, 56, 11, 110], ⟨67, true, (4651/31250)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [73, 88, 89, 40, 115, 59, 32], ⟨37, true, (93103/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [74, 89, 90, 41, 102, 27, 55], ⟨137, true, (193671/500000)⟩⟩, ⟨.polynomial 53, [116, 113, 23], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 93, [27, 116, 100], ⟨45, true, (74137/250000)⟩⟩, ⟨.polynomial 54, [117, 4, 94], ⟨56, true, (20927/62500)⟩⟩, ⟨.polynomial 55, [115, 110, 11], ⟨235, true, (82209/250000)⟩⟩]
def state49 : List Endpoint := [⟨235, true, (82209/250000)⟩, ⟨56, true, (20927/62500)⟩, ⟨45, true, (74137/250000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (193671/500000)⟩, ⟨37, true, (93103/250000)⟩, ⟨67, true, (4651/31250)⟩, ⟨347, true, (175181/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨235, true, (82209/250000)⟩, ⟨56, true, (20927/62500)⟩, ⟨45, true, (74137/250000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (193671/500000)⟩, ⟨37, true, (93103/250000)⟩, ⟨347, true, (175181/1000000)⟩, ⟨367, true, (51989/500000)⟩, ⟨678, true, (17309/125000)⟩, ⟨468, true, (141553/1000000)⟩, ⟨356, true, (35709/250000)⟩, ⟨347, false, (461051/1000000)⟩, ⟨456, false, (10013/25000)⟩, ⟨17, true, (50379/500000)⟩, ⟨26, true, (129707/1000000)⟩, ⟨478, true, (14307/100000)⟩, ⟨16, true, (100097/1000000)⟩, ⟨167, true, (10177/62500)⟩, ⟨179, true, (31091/250000)⟩, ⟨169, true, (102781/500000)⟩, ⟨679, true, (109297/1000000)⟩, ⟨469, true, (388049/1000000)⟩, ⟨467, true, (38753/250000)⟩, ⟨146, true, (98999/500000)⟩, ⟨456, true, (171823/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (43717/50000)⟩, ⟨47, true, (27637/250000)⟩, ⟨359, true, (91439/250000)⟩, ⟨258, true, (24813/62500)⟩, ⟨239, true, (85897/250000)⟩, ⟨379, true, (134903/1000000)⟩, ⟨568, true, (101447/500000)⟩, ⟨168, true, (56807/500000)⟩, ⟨346, true, (9191/62500)⟩, ⟨268, true, (50557/500000)⟩, ⟨69, true, (100011/500000)⟩, ⟨345, true, (6283/50000)⟩, ⟨248, true, (74273/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 33, 35, 36, 40, 43, 44, 47, 48, 49, 54, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 90, [80, 73, 7], ⟨237, true, (144989/500000)⟩⟩, ⟨.polynomial 57, [78, 76, 25], ⟨245, true, (357823/1000000)⟩⟩, ⟨.polynomial 58, [79, 75, 24], ⟨247, true, (85253/250000)⟩⟩, ⟨.polynomial 60, [76, 38, 11], ⟨278, true, (166293/500000)⟩⟩, ⟨.polynomial 88, [38, 74, 27], ⟨134, true, (219027/500000)⟩⟩, ⟨.polynomial 94, [11, 36, 68], ⟨349, true, (100771/250000)⟩⟩, ⟨.polynomial 63, [76, 31, 39], ⟨138, true, (328587/1000000)⟩⟩, ⟨.polynomial 64, [77, 76, 26], ⟨139, true, (195781/500000)⟩⟩]
def state50 : List Endpoint := [⟨139, true, (195781/500000)⟩, ⟨138, true, (328587/1000000)⟩, ⟨349, true, (100771/250000)⟩, ⟨134, true, (219027/500000)⟩, ⟨278, true, (166293/500000)⟩, ⟨247, true, (85253/250000)⟩, ⟨245, true, (357823/1000000)⟩, ⟨237, true, (144989/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 65, [72, 71, 26], ⟨149, true, (77591/250000)⟩⟩, ⟨.polynomial 66, [24, 72, 67], ⟨489, true, (32907/100000)⟩⟩, ⟨.polynomial 67, [72, 70, 27], ⟨156, true, (10901/31250)⟩⟩, ⟨.polynomial 68, [71, 70, 31], ⟨569, true, (295297/1000000)⟩⟩, ⟨.polynomial 4, [91, 88, 42, 50, 61], ⟨234, true, (65933/500000)⟩⟩, ⟨.polynomial 69, [50, 6, 85, 84, 55], ⟨358, true, (29357/200000)⟩⟩, ⟨.polynomial 95, [86, 6, 8, 7, 56], ⟨389, true, (234207/1000000)⟩⟩, ⟨.polynomial 70, [2, 81, 13, 87, 56], ⟨248, true, (148827/1000000)⟩⟩]
def state51 : List Endpoint := [⟨248, true, (148827/1000000)⟩, ⟨389, true, (234207/1000000)⟩, ⟨358, true, (29357/200000)⟩, ⟨234, true, (65933/500000)⟩, ⟨569, true, (295297/1000000)⟩, ⟨156, true, (10901/31250)⟩, ⟨489, true, (32907/100000)⟩, ⟨149, true, (77591/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 71, [13, 6, 0, 79, 67], ⟨478, true, (7191/50000)⟩⟩, ⟨.polynomial 72, [12, 83, 89, 85, 58], ⟨148, true, (27241/125000)⟩⟩, ⟨.polynomial 11, [103, 92, 101, 18, 74], ⟨357, true, (6893/50000)⟩⟩, ⟨.polynomial 73, [90, 85, 5, 87, 63], ⟨345, true, (125689/1000000)⟩⟩, ⟨.polynomial 13, [106, 11, 102, 98, 70], ⟨14, true, (16333/125000)⟩⟩, ⟨.polynomial 74, [98, 9, 96, 42, 33], ⟨269, true, (158671/1000000)⟩⟩, ⟨.polynomial 91, [21, 85, 19, 53, 33], ⟨279, true, (2473/15625)⟩⟩, ⟨.polynomial 20, [7, 59, 13, 37, 99, 104, 72], ⟨46, true, (19537/125000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (19537/125000)⟩, ⟨279, true, (2473/15625)⟩, ⟨269, true, (158671/1000000)⟩, ⟨14, true, (16333/125000)⟩, ⟨345, true, (125689/1000000)⟩, ⟨357, true, (6893/50000)⟩, ⟨148, true, (27241/125000)⟩, ⟨478, true, (7191/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 75, [85, 108, 16, 25, 52, 40, 50], ⟨69, true, (40343/200000)⟩⟩, ⟨.polynomial 76, [91, 105, 11, 102, 97, 100, 66], ⟨268, true, (5057/50000)⟩⟩, ⟨.polynomial 25, [10, 95, 16, 106, 102, 51, 75], ⟨346, true, (36821/250000)⟩⟩, ⟨.polynomial 77, [101, 17, 23, 92, 56, 90, 78], ⟨578, true, (112329/1000000)⟩⟩, ⟨.polynomial 96, [100, 46, 18, 32, 13, 92, 76], ⟨178, true, (192823/1000000)⟩⟩, ⟨.polynomial 79, [100, 110, 69, 54, 68, 61, 83], ⟨168, true, (56853/500000)⟩⟩, ⟨.polynomial 80, [10, 0, 98, 55, 101, 39, 72], ⟨568, true, (203273/1000000)⟩⟩, ⟨.polynomial 81, [13, 100, 24, 52, 103, 50, 73], ⟨689, true, (231473/1000000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (231473/1000000)⟩, ⟨568, true, (203273/1000000)⟩, ⟨168, true, (56853/500000)⟩, ⟨178, true, (192823/1000000)⟩, ⟨578, true, (112329/1000000)⟩, ⟨346, true, (36821/250000)⟩, ⟨268, true, (5057/50000)⟩, ⟨69, true, (40343/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨689, true, (231473/1000000)⟩, ⟨568, true, (203273/1000000)⟩, ⟨168, true, (56853/500000)⟩, ⟨178, true, (192823/1000000)⟩, ⟨578, true, (112329/1000000)⟩, ⟨346, true, (36821/250000)⟩, ⟨268, true, (5057/50000)⟩, ⟨69, true, (40343/200000)⟩, ⟨46, true, (19537/125000)⟩, ⟨279, true, (2473/15625)⟩, ⟨269, true, (158671/1000000)⟩, ⟨14, true, (16333/125000)⟩, ⟨345, true, (125689/1000000)⟩, ⟨357, true, (6893/50000)⟩, ⟨148, true, (27241/125000)⟩, ⟨478, true, (7191/50000)⟩, ⟨248, true, (148827/1000000)⟩, ⟨358, true, (29357/200000)⟩, ⟨156, true, (10901/31250)⟩, ⟨139, true, (195781/500000)⟩, ⟨138, true, (328587/1000000)⟩, ⟨247, true, (85253/250000)⟩, ⟨245, true, (357823/1000000)⟩, ⟨56, true, (20927/62500)⟩, ⟨45, true, (74137/250000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨137, true, (193671/500000)⟩, ⟨37, true, (93103/250000)⟩, ⟨347, true, (175181/1000000)⟩, ⟨356, true, (35709/250000)⟩, ⟨17, true, (50379/500000)⟩, ⟨26, true, (129707/1000000)⟩, ⟨179, true, (31091/250000)⟩, ⟨146, true, (98999/500000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (43717/50000)⟩, ⟨47, true, (27637/250000)⟩, ⟨379, true, (134903/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 24, 25, 29, 30, 33, 34, 35, 36, 37, 38, 42, 45, 46, 50, 55, 57, 58, 59, 63, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [84, 32, 39, 37, 38, 58, 35], ⟨79, true, (31723/250000)⟩⟩, ⟨.polynomial 32, [71, 58, 21, 59, 18, 33, 44], ⟨379, true, (67527/500000)⟩⟩, ⟨.polynomial 33, [33, 10, 78], ⟨24, true, (379003/1000000)⟩⟩, ⟨.polynomial 82, [86, 10, 71], ⟨39, true, (77543/200000)⟩⟩, ⟨.polynomial 37, [40, 3, 66], ⟨49, true, (8261/25000)⟩⟩, ⟨.polynomial 83, [84, 15, 73], ⟨239, true, (344671/1000000)⟩⟩, ⟨.polynomial 84, [80, 12, 7], ⟨258, true, (397413/1000000)⟩⟩, ⟨.polynomial 89, [12, 76, 40], ⟨134, true, (219141/500000)⟩⟩]
def state54 : List Endpoint := [⟨134, true, (219141/500000)⟩, ⟨258, true, (397413/1000000)⟩, ⟨239, true, (344671/1000000)⟩, ⟨49, true, (8261/25000)⟩, ⟨39, true, (77543/200000)⟩, ⟨24, true, (379003/1000000)⟩, ⟨379, true, (67527/500000)⟩, ⟨79, true, (31723/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 41, [21, 6, 66], ⟨359, true, (182957/500000)⟩⟩, ⟨.polynomial 42, [78, 43, 11], ⟨138, true, (328679/1000000)⟩⟩, ⟨.polynomial 44, [25, 72, 67], ⟨489, true, (16491/50000)⟩⟩, ⟨.polynomial 92, [32, 67], ⟨47, true, (111003/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (280859/500000)⟩⟩, ⟨.polynomial 48, [25], ⟨135, false, (874311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [70, 90, 22, 45, 39, 92, 85], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 21, 95, 46, 39, 37, 80], ⟨456, true, (172017/1000000)⟩⟩]
def state55 : List Endpoint := [⟨456, true, (172017/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (874311/1000000)⟩, ⟨145, false, (280859/500000)⟩, ⟨47, true, (111003/1000000)⟩, ⟨489, true, (16491/50000)⟩, ⟨138, true, (328679/1000000)⟩, ⟨359, true, (182957/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 22, 96, 47, 27, 93, 30], ⟨146, true, (99093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 23, 97, 48, 5, 38, 32], ⟨467, true, (155823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 24, 98, 49, 13, 93, 7], ⟨469, true, (389117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [73, 25, 99, 50, 18, 28, 76], ⟨679, true, (54799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 49, 43, 103, 101, 39, 80], ⟨169, true, (103527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 34, 103, 48, 102, 40, 81], ⟨179, true, (62339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 7, 102, 105, 52, 48, 25], ⟨167, true, (163321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 7, 97, 99, 108, 34, 62], ⟨16, true, (100113/1000000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (100113/1000000)⟩, ⟨167, true, (163321/1000000)⟩, ⟨179, true, (62339/500000)⟩, ⟨169, true, (103527/500000)⟩, ⟨679, true, (54799/500000)⟩, ⟨469, true, (389117/1000000)⟩, ⟨467, true, (155823/1000000)⟩, ⟨146, true, (99093/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [74, 86, 33, 45, 40, 13], ⟨478, true, (9007/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [66, 8, 94, 30, 111, 22, 110], ⟨26, true, (12989/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [73, 88, 24, 54, 64, 37, 107], ⟨17, true, (6299/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 45, 96, 56, 67, 14], ⟨456, false, (399943/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [14, 89, 54, 41, 68, 69], ⟨347, false, (460453/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 8, 97, 98, 99, 20], ⟨356, true, (142857/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 9, 98, 99, 101, 44, 19], ⟨468, true, (141757/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [77, 10, 99, 100, 17, 91], ⟨156, false, (626093/1000000)⟩⟩]
def state57 : List Endpoint := [⟨156, false, (626093/1000000)⟩, ⟨468, true, (141757/1000000)⟩, ⟨356, true, (142857/1000000)⟩, ⟨347, false, (460453/1000000)⟩, ⟨456, false, (399943/1000000)⟩, ⟨17, true, (6299/62500)⟩, ⟨26, true, (12989/100000)⟩, ⟨478, true, (9007/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [77, 10, 94, 95, 1, 34, 32], ⟨678, true, (13881/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [77, 90, 95, 8, 38, 18, 101], ⟨367, true, (13001/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 93, 95, 46, 26, 39], ⟨347, true, (175329/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [78, 38, 39, 96, 58, 11, 115], ⟨67, true, (149509/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [78, 93, 94, 40, 120, 61, 32], ⟨37, true, (372733/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [79, 94, 95, 41, 107, 27, 56], ⟨137, true, (15517/40000)⟩⟩, ⟨.polynomial 53, [121, 118, 23], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 93, [27, 121, 105], ⟨45, true, (297003/1000000)⟩⟩]
def state58 : List Endpoint := [⟨45, true, (297003/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (15517/40000)⟩, ⟨37, true, (372733/1000000)⟩, ⟨67, true, (149509/1000000)⟩, ⟨347, true, (175329/1000000)⟩, ⟨367, true, (13001/125000)⟩, ⟨678, true, (13881/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨45, true, (297003/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (15517/40000)⟩, ⟨37, true, (372733/1000000)⟩, ⟨67, true, (149509/1000000)⟩, ⟨347, true, (175329/1000000)⟩, ⟨367, true, (13001/125000)⟩, ⟨678, true, (13881/100000)⟩, ⟨468, true, (141757/1000000)⟩, ⟨356, true, (142857/1000000)⟩, ⟨347, false, (460453/1000000)⟩, ⟨456, false, (399943/1000000)⟩, ⟨17, true, (6299/62500)⟩, ⟨26, true, (12989/100000)⟩, ⟨478, true, (9007/62500)⟩, ⟨16, true, (100113/1000000)⟩, ⟨167, true, (163321/1000000)⟩, ⟨179, true, (62339/500000)⟩, ⟨169, true, (103527/500000)⟩, ⟨679, true, (54799/500000)⟩, ⟨469, true, (389117/1000000)⟩, ⟨467, true, (155823/1000000)⟩, ⟨146, true, (99093/500000)⟩, ⟨456, true, (172017/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (874311/1000000)⟩, ⟨47, true, (111003/1000000)⟩, ⟨359, true, (182957/500000)⟩, ⟨258, true, (397413/1000000)⟩, ⟨239, true, (344671/1000000)⟩, ⟨379, true, (67527/500000)⟩, ⟨568, true, (203273/1000000)⟩, ⟨168, true, (56853/500000)⟩, ⟨346, true, (36821/250000)⟩, ⟨268, true, (5057/50000)⟩, ⟨69, true, (40343/200000)⟩, ⟨345, true, (125689/1000000)⟩, ⟨248, true, (148827/1000000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 33, 34, 38, 41, 42, 45, 46, 47, 52, 56, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 54, [82, 4, 59], ⟨56, true, (335509/1000000)⟩⟩, ⟨.polynomial 55, [80, 75, 10], ⟨235, true, (328857/1000000)⟩⟩, ⟨.polynomial 90, [81, 74, 8], ⟨237, true, (36251/125000)⟩⟩, ⟨.polynomial 57, [79, 77, 26], ⟨245, true, (358017/1000000)⟩⟩, ⟨.polynomial 58, [80, 76, 25], ⟨247, true, (341823/1000000)⟩⟩, ⟨.polynomial 60, [77, 39, 12], ⟨278, true, (6659/20000)⟩⟩, ⟨.polynomial 88, [39, 75, 28], ⟨134, true, (43847/100000)⟩⟩, ⟨.polynomial 94, [12, 37, 69], ⟨349, true, (403383/1000000)⟩⟩]
def state59 : List Endpoint := [⟨349, true, (403383/1000000)⟩, ⟨134, true, (43847/100000)⟩, ⟨278, true, (6659/20000)⟩, ⟨247, true, (341823/1000000)⟩, ⟨245, true, (358017/1000000)⟩, ⟨237, true, (36251/125000)⟩, ⟨235, true, (328857/1000000)⟩, ⟨56, true, (335509/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 63, [77, 32, 40], ⟨138, true, (8217/25000)⟩⟩, ⟨.polynomial 64, [78, 77, 27], ⟨139, true, (196527/500000)⟩⟩, ⟨.polynomial 65, [73, 72, 27], ⟨149, true, (155339/500000)⟩⟩, ⟨.polynomial 66, [25, 73, 68], ⟨489, true, (5158/15625)⟩⟩, ⟨.polynomial 67, [73, 71, 28], ⟨156, true, (349321/1000000)⟩⟩, ⟨.polynomial 68, [72, 71, 32], ⟨569, true, (147799/500000)⟩⟩, ⟨.polynomial 4, [92, 89, 43, 51, 62], ⟨234, true, (132161/1000000)⟩⟩, ⟨.polynomial 69, [51, 6, 86, 85, 56], ⟨358, true, (73407/500000)⟩⟩]
def state60 : List Endpoint := [⟨358, true, (73407/500000)⟩, ⟨234, true, (132161/1000000)⟩, ⟨569, true, (147799/500000)⟩, ⟨156, true, (349321/1000000)⟩, ⟨489, true, (5158/15625)⟩, ⟨149, true, (155339/500000)⟩, ⟨139, true, (196527/500000)⟩, ⟨138, true, (8217/25000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [87, 6, 8, 7, 57], ⟨389, true, (234587/1000000)⟩⟩, ⟨.polynomial 70, [2, 82, 13, 88, 57], ⟨248, true, (5959/40000)⟩⟩, ⟨.polynomial 71, [13, 6, 0, 80, 68], ⟨478, true, (72273/500000)⟩⟩, ⟨.polynomial 72, [12, 84, 90, 86, 59], ⟨148, true, (109027/500000)⟩⟩, ⟨.polynomial 11, [104, 93, 102, 18, 75], ⟨357, true, (137863/1000000)⟩⟩, ⟨.polynomial 73, [91, 86, 5, 88, 64], ⟨345, true, (125699/1000000)⟩⟩, ⟨.polynomial 13, [107, 11, 103, 99, 71], ⟨14, true, (817/6250)⟩⟩, ⟨.polynomial 74, [99, 9, 97, 43, 34], ⟨269, true, (79609/500000)⟩⟩]
def state61 : List Endpoint := [⟨269, true, (79609/500000)⟩, ⟨14, true, (817/6250)⟩, ⟨345, true, (125699/1000000)⟩, ⟨357, true, (137863/1000000)⟩, ⟨148, true, (109027/500000)⟩, ⟨478, true, (72273/500000)⟩, ⟨248, true, (5959/40000)⟩, ⟨389, true, (234587/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 91, [21, 86, 19, 54, 34], ⟨279, true, (158833/1000000)⟩⟩, ⟨.polynomial 20, [7, 60, 13, 38, 100, 105, 73], ⟨46, true, (156841/1000000)⟩⟩, ⟨.polynomial 75, [86, 109, 16, 25, 53, 41, 51], ⟨69, true, (101311/500000)⟩⟩, ⟨.polynomial 76, [92, 106, 11, 103, 98, 101, 67], ⟨268, true, (101149/1000000)⟩⟩, ⟨.polynomial 25, [10, 96, 16, 107, 103, 52, 76], ⟨346, true, (147411/1000000)⟩⟩, ⟨.polynomial 77, [102, 17, 23, 93, 57, 91, 79], ⟨578, true, (112521/1000000)⟩⟩, ⟨.polynomial 96, [101, 47, 18, 32, 13, 93, 77], ⟨178, true, (38723/200000)⟩⟩, ⟨.polynomial 79, [101, 111, 70, 55, 69, 62, 84], ⟨168, true, (113753/1000000)⟩⟩]
def state62 : List Endpoint := [⟨168, true, (113753/1000000)⟩, ⟨178, true, (38723/200000)⟩, ⟨578, true, (112521/1000000)⟩, ⟨346, true, (147411/1000000)⟩, ⟨268, true, (101149/1000000)⟩, ⟨69, true, (101311/500000)⟩, ⟨46, true, (156841/1000000)⟩, ⟨279, true, (158833/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 80, [10, 0, 99, 56, 102, 40, 73], ⟨568, true, (203479/1000000)⟩⟩, ⟨.polynomial 81, [13, 101, 24, 53, 104, 51, 74], ⟨689, true, (232219/1000000)⟩⟩, ⟨.polynomial 31, [118, 51, 73, 64, 72, 92, 59], ⟨79, true, (31791/250000)⟩⟩, ⟨.polynomial 32, [105, 92, 26, 93, 19, 52, 78], ⟨379, true, (33781/250000)⟩⟩, ⟨.polynomial 33, [49, 10, 112], ⟨24, true, (379731/1000000)⟩⟩, ⟨.polynomial 82, [120, 10, 105], ⟨39, true, (194311/500000)⟩⟩, ⟨.polynomial 37, [64, 3, 100], ⟨49, true, (331167/1000000)⟩⟩, ⟨.polynomial 83, [118, 15, 107], ⟨239, true, (172609/500000)⟩⟩]
def state63 : List Endpoint := [⟨239, true, (172609/500000)⟩, ⟨49, true, (331167/1000000)⟩, ⟨39, true, (194311/500000)⟩, ⟨24, true, (379731/1000000)⟩, ⟨379, true, (33781/250000)⟩, ⟨79, true, (31791/250000)⟩, ⟨689, true, (232219/1000000)⟩, ⟨568, true, (203479/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨239, true, (172609/500000)⟩, ⟨49, true, (331167/1000000)⟩, ⟨39, true, (194311/500000)⟩, ⟨24, true, (379731/1000000)⟩, ⟨379, true, (33781/250000)⟩, ⟨79, true, (31791/250000)⟩, ⟨689, true, (232219/1000000)⟩, ⟨568, true, (203479/1000000)⟩, ⟨168, true, (113753/1000000)⟩, ⟨178, true, (38723/200000)⟩, ⟨578, true, (112521/1000000)⟩, ⟨346, true, (147411/1000000)⟩, ⟨268, true, (101149/1000000)⟩, ⟨69, true, (101311/500000)⟩, ⟨279, true, (158833/1000000)⟩, ⟨14, true, (817/6250)⟩, ⟨345, true, (125699/1000000)⟩, ⟨357, true, (137863/1000000)⟩, ⟨148, true, (109027/500000)⟩, ⟨478, true, (72273/500000)⟩, ⟨248, true, (5959/40000)⟩, ⟨156, true, (349321/1000000)⟩, ⟨139, true, (196527/500000)⟩, ⟨247, true, (341823/1000000)⟩, ⟨245, true, (358017/1000000)⟩, ⟨56, true, (335509/1000000)⟩, ⟨45, true, (297003/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨137, true, (15517/40000)⟩, ⟨37, true, (372733/1000000)⟩, ⟨347, true, (175329/1000000)⟩, ⟨356, true, (142857/1000000)⟩, ⟨17, true, (6299/62500)⟩, ⟨26, true, (12989/100000)⟩, ⟨146, true, (99093/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 27, 30, 35, 36, 39, 40, 41, 42, 43, 45, 49, 52, 53, 62, 64, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 84, [72, 12, 7], ⟨258, true, (99407/250000)⟩⟩, ⟨.polynomial 89, [12, 68, 35], ⟨134, true, (438597/1000000)⟩⟩, ⟨.polynomial 41, [19, 6, 58], ⟨359, true, (365987/1000000)⟩⟩, ⟨.polynomial 42, [70, 38, 11], ⟨138, true, (328727/1000000)⟩⟩, ⟨.polynomial 44, [23, 64, 59], ⟨489, true, (165273/500000)⟩⟩, ⟨.polynomial 92, [28, 59], ⟨47, true, (111267/1000000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (561403/1000000)⟩⟩, ⟨.polynomial 48, [23], ⟨135, false, (874301/1000000)⟩⟩]
def state64 : List Endpoint := [⟨135, false, (874301/1000000)⟩, ⟨145, false, (561403/1000000)⟩, ⟨47, true, (111267/1000000)⟩, ⟨489, true, (165273/500000)⟩, ⟨138, true, (328727/1000000)⟩, ⟨359, true, (365987/1000000)⟩, ⟨134, true, (438597/1000000)⟩, ⟨258, true, (99407/250000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [60, 20, 86, 41, 34, 32, 71], ⟨456, true, (43033/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [61, 21, 87, 42, 24, 84, 27], ⟨146, true, (198277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [62, 22, 88, 43, 4, 33, 29], ⟨467, true, (156291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [63, 23, 89, 44, 12, 84, 6], ⟨469, true, (15589/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [64, 24, 90, 45, 17, 26, 67], ⟨679, true, (54869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 44, 38, 94, 92, 35, 71], ⟨169, true, (12991/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 31, 94, 43, 93, 36, 72], ⟨179, true, (124837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 50, 93, 96, 47, 43, 24], ⟨167, true, (32713/200000)⟩⟩]
def state65 : List Endpoint := [⟨167, true, (32713/200000)⟩, ⟨179, true, (124837/1000000)⟩, ⟨169, true, (12991/62500)⟩, ⟨679, true, (54869/500000)⟩, ⟨469, true, (15589/40000)⟩, ⟨467, true, (156291/1000000)⟩, ⟨146, true, (198277/1000000)⟩, ⟨456, true, (43033/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 7, 88, 90, 99, 31, 53], ⟨16, true, (2503/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [65, 77, 31, 40, 37, 12], ⟨478, true, (36179/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [57, 8, 85, 29, 102, 21, 101], ⟨26, true, (2031/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [64, 79, 23, 49, 55, 34, 98], ⟨17, true, (25199/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 41, 87, 51, 58, 13], ⟨456, false, (199821/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [13, 80, 49, 38, 59, 60], ⟨347, false, (460173/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [66, 8, 88, 89, 90, 19], ⟨356, true, (142867/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [67, 9, 89, 90, 92, 41, 18], ⟨468, true, (8867/62500)⟩⟩]
def state66 : List Endpoint := [⟨468, true, (8867/62500)⟩, ⟨356, true, (142867/1000000)⟩, ⟨347, false, (460173/1000000)⟩, ⟨456, false, (199821/500000)⟩, ⟨17, true, (25199/250000)⟩, ⟨26, true, (2031/15625)⟩, ⟨478, true, (36179/250000)⟩, ⟨16, true, (2503/25000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [68, 10, 90, 91, 16, 82], ⟨156, false, (313043/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [68, 10, 85, 86, 1, 33, 31], ⟨678, true, (8687/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [68, 81, 86, 8, 37, 61, 92], ⟨367, true, (4161/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 11, 84, 86, 43, 25, 38], ⟨347, true, (87701/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 37, 38, 87, 53, 11, 106], ⟨67, true, (18737/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [69, 84, 85, 39, 111, 56, 31], ⟨37, true, (372903/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [70, 85, 86, 40, 98, 26, 52], ⟨137, true, (194109/500000)⟩⟩, ⟨.polynomial 93, [25, 111, 95], ⟨45, true, (297267/1000000)⟩⟩]
def state67 : List Endpoint := [⟨45, true, (297267/1000000)⟩, ⟨137, true, (194109/500000)⟩, ⟨37, true, (372903/1000000)⟩, ⟨67, true, (18737/125000)⟩, ⟨347, true, (87701/500000)⟩, ⟨367, true, (4161/40000)⟩, ⟨678, true, (8687/62500)⟩, ⟨156, false, (313043/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨45, true, (297267/1000000)⟩, ⟨137, true, (194109/500000)⟩, ⟨37, true, (372903/1000000)⟩, ⟨67, true, (18737/125000)⟩, ⟨347, true, (87701/500000)⟩, ⟨367, true, (4161/40000)⟩, ⟨678, true, (8687/62500)⟩, ⟨356, true, (142867/1000000)⟩, ⟨347, false, (460173/1000000)⟩, ⟨456, false, (199821/500000)⟩, ⟨17, true, (25199/250000)⟩, ⟨26, true, (2031/15625)⟩, ⟨478, true, (36179/250000)⟩, ⟨16, true, (2503/25000)⟩, ⟨167, true, (32713/200000)⟩, ⟨179, true, (124837/1000000)⟩, ⟨169, true, (12991/62500)⟩, ⟨679, true, (54869/500000)⟩, ⟨469, true, (15589/40000)⟩, ⟨467, true, (156291/1000000)⟩, ⟨146, true, (198277/1000000)⟩, ⟨456, true, (43033/250000)⟩, ⟨135, false, (874301/1000000)⟩, ⟨47, true, (111267/1000000)⟩, ⟨138, true, (328727/1000000)⟩, ⟨359, true, (365987/1000000)⟩, ⟨258, true, (99407/250000)⟩, ⟨239, true, (172609/500000)⟩, ⟨379, true, (33781/250000)⟩, ⟨568, true, (203479/1000000)⟩, ⟨346, true, (147411/1000000)⟩, ⟨268, true, (101149/1000000)⟩, ⟨69, true, (101311/500000)⟩, ⟨345, true, (125699/1000000)⟩, ⟨248, true, (5959/40000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (52541180477/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (5752774921/11000000000)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 31, 32, 36, 39, 43, 44, 45, 48, 52, 59, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 54, [79, 3, 56], ⟨56, true, (41987/125000)⟩⟩, ⟨.polynomial 55, [77, 72, 8], ⟨235, true, (328867/1000000)⟩⟩, ⟨.polynomial 90, [78, 71, 7], ⟨237, true, (11601/40000)⟩⟩, ⟨.polynomial 57, [76, 74, 24], ⟨245, true, (89533/250000)⟩⟩, ⟨.polynomial 58, [77, 73, 23], ⟨247, true, (342291/1000000)⟩⟩, ⟨.polynomial 60, [74, 36, 11], ⟨278, true, (333141/1000000)⟩⟩, ⟨.polynomial 88, [36, 72, 26], ⟨134, true, (13709/31250)⟩⟩, ⟨.polynomial 94, [11, 35, 66], ⟨349, true, (201763/500000)⟩⟩]
def state68 : List Endpoint := [⟨349, true, (201763/500000)⟩, ⟨134, true, (13709/31250)⟩, ⟨278, true, (333141/1000000)⟩, ⟨247, true, (342291/1000000)⟩, ⟨245, true, (89533/250000)⟩, ⟨237, true, (11601/40000)⟩, ⟨235, true, (328867/1000000)⟩, ⟨56, true, (41987/125000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 64, [74, 73, 24], ⟨139, true, (6154/15625)⟩⟩, ⟨.polynomial 65, [69, 68, 24], ⟨149, true, (310837/1000000)⟩⟩, ⟨.polynomial 66, [22, 69, 64], ⟨489, true, (82679/250000)⟩⟩, ⟨.polynomial 67, [69, 67, 25], ⟨156, true, (69913/200000)⟩⟩, ⟨.polynomial 68, [68, 67, 29], ⟨569, true, (147869/500000)⟩⟩, ⟨.polynomial 4, [88, 85, 40, 47, 59], ⟨234, true, (16539/125000)⟩⟩, ⟨.polynomial 69, [47, 38, 82, 81, 54], ⟨358, true, (146827/1000000)⟩⟩, ⟨.polynomial 95, [83, 6, 7, 39, 55], ⟨389, true, (117391/500000)⟩⟩]
def state69 : List Endpoint := [⟨389, true, (117391/500000)⟩, ⟨358, true, (146827/1000000)⟩, ⟨234, true, (16539/125000)⟩, ⟨569, true, (147869/500000)⟩, ⟨156, true, (69913/200000)⟩, ⟨489, true, (82679/250000)⟩, ⟨149, true, (310837/1000000)⟩, ⟨139, true, (6154/15625)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 70, [2, 78, 12, 84, 55], ⟨248, true, (2329/15625)⟩⟩, ⟨.polynomial 71, [12, 6, 0, 76, 65], ⟨478, true, (144967/1000000)⟩⟩, ⟨.polynomial 72, [11, 80, 86, 82, 57], ⟨148, true, (5453/25000)⟩⟩, ⟨.polynomial 11, [100, 89, 98, 17, 71], ⟨357, true, (17233/125000)⟩⟩, ⟨.polynomial 73, [87, 82, 5, 84, 62], ⟨345, true, (125703/1000000)⟩⟩, ⟨.polynomial 13, [103, 11, 99, 95, 68], ⟨14, true, (32687/250000)⟩⟩, ⟨.polynomial 74, [95, 9, 93, 40, 31], ⟨269, true, (19939/125000)⟩⟩, ⟨.polynomial 91, [20, 82, 18, 51, 31], ⟨279, true, (79561/500000)⟩⟩]
def state70 : List Endpoint := [⟨279, true, (79561/500000)⟩, ⟨269, true, (19939/125000)⟩, ⟨14, true, (32687/250000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (17233/125000)⟩, ⟨148, true, (5453/25000)⟩, ⟨478, true, (144967/1000000)⟩, ⟨248, true, (2329/15625)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 20, [7, 56, 13, 35, 96, 101, 70], ⟨46, true, (157139/1000000)⟩⟩, ⟨.polynomial 75, [82, 105, 16, 24, 50, 38, 47], ⟨69, true, (101559/500000)⟩⟩, ⟨.polynomial 76, [88, 102, 11, 99, 94, 97, 65], ⟨268, true, (101153/1000000)⟩⟩, ⟨.polynomial 25, [10, 92, 16, 103, 99, 63, 73], ⟨346, true, (147483/1000000)⟩⟩, ⟨.polynomial 77, [98, 17, 22, 89, 54, 87, 76], ⟨578, true, (28157/250000)⟩⟩, ⟨.polynomial 96, [97, 44, 18, 30, 13, 89, 74], ⟨178, true, (48513/250000)⟩⟩, ⟨.polynomial 79, [97, 107, 68, 66, 67, 59, 80], ⟨168, true, (113779/1000000)⟩⟩, ⟨.polynomial 31, [112, 46, 69, 59, 68, 86, 53], ⟨79, true, (1273/10000)⟩⟩]
def state71 : List Endpoint := [⟨79, true, (1273/10000)⟩, ⟨168, true, (113779/1000000)⟩, ⟨178, true, (48513/250000)⟩, ⟨578, true, (28157/250000)⟩, ⟨346, true, (147483/1000000)⟩, ⟨268, true, (101153/1000000)⟩, ⟨69, true, (101559/500000)⟩, ⟨46, true, (157139/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨79, true, (1273/10000)⟩, ⟨168, true, (113779/1000000)⟩, ⟨178, true, (48513/250000)⟩, ⟨578, true, (28157/250000)⟩, ⟨346, true, (147483/1000000)⟩, ⟨268, true, (101153/1000000)⟩, ⟨69, true, (101559/500000)⟩, ⟨46, true, (157139/1000000)⟩, ⟨279, true, (79561/500000)⟩, ⟨269, true, (19939/125000)⟩, ⟨14, true, (32687/250000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨357, true, (17233/125000)⟩, ⟨148, true, (5453/25000)⟩, ⟨478, true, (144967/1000000)⟩, ⟨248, true, (2329/15625)⟩, ⟨358, true, (146827/1000000)⟩, ⟨156, true, (69913/200000)⟩, ⟨139, true, (6154/15625)⟩, ⟨247, true, (342291/1000000)⟩, ⟨245, true, (89533/250000)⟩, ⟨56, true, (41987/125000)⟩, ⟨45, true, (297267/1000000)⟩, ⟨137, true, (194109/500000)⟩, ⟨37, true, (372903/1000000)⟩, ⟨356, true, (142867/1000000)⟩, ⟨17, true, (25199/250000)⟩, ⟨26, true, (2031/15625)⟩, ⟨179, true, (124837/1000000)⟩, ⟨146, true, (198277/1000000)⟩, ⟨47, true, (111267/1000000)⟩, ⟨138, true, (328727/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (1547867783911/2750000000000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 23, 27, 28, 31, 32, 33, 34, 39, 42, 43, 47, 52, 55, 56, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 32, [61, 49, 31, 50, 16, 28, 39], ⟨379, true, (135159/1000000)⟩⟩, ⟨.polynomial 33, [28, 8, 68], ⟨24, true, (380123/1000000)⟩⟩, ⟨.polynomial 82, [76, 8, 61], ⟨39, true, (194559/500000)⟩⟩, ⟨.polynomial 37, [33, 3, 57], ⟨49, true, (331567/1000000)⟩⟩, ⟨.polynomial 83, [74, 13, 63], ⟨239, true, (43189/125000)⟩⟩, ⟨.polynomial 89, [9, 65, 34], ⟨134, true, (10969/25000)⟩⟩, ⟨.polynomial 41, [18, 5, 56], ⟨359, true, (366023/1000000)⟩⟩, ⟨.polynomial 42, [67, 40, 8], ⟨138, true, (328753/1000000)⟩⟩]
def state72 : List Endpoint := [⟨138, true, (328753/1000000)⟩, ⟨359, true, (366023/1000000)⟩, ⟨134, true, (10969/25000)⟩, ⟨239, true, (43189/125000)⟩, ⟨49, true, (331567/1000000)⟩, ⟨39, true, (194559/500000)⟩, ⟨24, true, (380123/1000000)⟩, ⟨379, true, (135159/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 44, [22, 62, 57], ⟨489, true, (330967/1000000)⟩⟩, ⟨.polynomial 92, [28, 57], ⟨47, true, (5571/50000)⟩⟩, ⟨.polynomial 47, [4], ⟨145, false, (14031/25000)⟩⟩, ⟨.polynomial 48, [22], ⟨135, false, (874297/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 17, 83, 39, 34, 32, 68], ⟨456, true, (86099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [59, 18, 84, 40, 23, 81, 26], ⟨146, true, (198323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 19, 85, 41, 4, 33, 28], ⟨467, true, (78281/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [61, 20, 86, 42, 11, 81, 6], ⟨469, true, (195037/500000)⟩⟩]
def state73 : List Endpoint := [⟨469, true, (195037/500000)⟩, ⟨467, true, (78281/500000)⟩, ⟨146, true, (198323/1000000)⟩, ⟨456, true, (86099/500000)⟩, ⟨135, false, (874297/1000000)⟩, ⟨145, false, (14031/25000)⟩, ⟨47, true, (5571/50000)⟩, ⟨489, true, (330967/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [62, 21, 87, 43, 16, 24, 65], ⟨679, true, (109809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 42, 38, 91, 89, 35, 69], ⟨169, true, (26037/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 30, 91, 42, 90, 36, 70], ⟨179, true, (62461/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 52, 90, 93, 45, 42, 21], ⟨167, true, (81847/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [63, 74, 28, 39, 35, 11], ⟨478, true, (29013/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [58, 7, 81, 25, 98, 19, 97], ⟨26, true, (26007/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 39, 82, 47, 58, 11], ⟨456, false, (39949/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [11, 76, 46, 35, 59, 60], ⟨347, false, (460033/1000000)⟩⟩]
def state74 : List Endpoint := [⟨347, false, (460033/1000000)⟩, ⟨456, false, (39949/100000)⟩, ⟨26, true, (26007/200000)⟩, ⟨478, true, (29013/200000)⟩, ⟨167, true, (81847/500000)⟩, ⟨179, true, (62461/500000)⟩, ⟨169, true, (26037/125000)⟩, ⟨679, true, (109809/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨347, false, (460033/1000000)⟩, ⟨456, false, (39949/100000)⟩, ⟨26, true, (26007/200000)⟩, ⟨478, true, (29013/200000)⟩, ⟨167, true, (81847/500000)⟩, ⟨179, true, (62461/500000)⟩, ⟨169, true, (26037/125000)⟩, ⟨679, true, (109809/1000000)⟩, ⟨469, true, (195037/500000)⟩, ⟨467, true, (78281/500000)⟩, ⟨146, true, (198323/1000000)⟩, ⟨456, true, (86099/500000)⟩, ⟨135, false, (874297/1000000)⟩, ⟨47, true, (5571/50000)⟩, ⟨138, true, (328753/1000000)⟩, ⟨359, true, (366023/1000000)⟩, ⟨239, true, (43189/125000)⟩, ⟨39, true, (194559/500000)⟩, ⟨379, true, (135159/1000000)⟩, ⟨578, true, (28157/250000)⟩, ⟨346, true, (147483/1000000)⟩, ⟨345, true, (125703/1000000)⟩, ⟨248, true, (2329/15625)⟩, ⟨139, true, (6154/15625)⟩, ⟨38, true, (153987/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21819589701/31500500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 21, 23, 27, 28, 35, 39, 42, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 99] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [33, 6, 50, 51, 52, 15], ⟨356, true, (17859/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [33, 41, 46, 4, 21, 26, 51], ⟨367, true, (52017/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [32, 42, 43, 21, 66, 26, 19], ⟨37, true, (93249/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [33, 43, 44, 22, 55, 17, 26], ⟨137, true, (388377/1000000)⟩⟩, ⟨.polynomial 93, [17, 67, 52], ⟨45, true, (14871/50000)⟩⟩, ⟨.polynomial 55, [65, 61, 4], ⟨235, true, (41109/125000)⟩⟩, ⟨.polynomial 90, [66, 60, 4], ⟨237, true, (145017/500000)⟩⟩, ⟨.polynomial 57, [65, 63, 18], ⟨245, true, (179099/500000)⟩⟩]
def state75 : List Endpoint := [⟨245, true, (179099/500000)⟩, ⟨237, true, (145017/500000)⟩, ⟨235, true, (41109/125000)⟩, ⟨45, true, (14871/50000)⟩, ⟨137, true, (388377/1000000)⟩, ⟨37, true, (93249/250000)⟩, ⟨367, true, (52017/500000)⟩, ⟨356, true, (17859/125000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 58, [66, 62, 17], ⟨247, true, (171281/500000)⟩⟩, ⟨.polynomial 64, [60, 59, 15], ⟨139, true, (49287/125000)⟩⟩, ⟨.polynomial 66, [13, 55, 50], ⟨489, true, (66213/200000)⟩⟩, ⟨.polynomial 67, [55, 53, 15], ⟨156, true, (174847/500000)⟩⟩, ⟨.polynomial 68, [54, 53, 19], ⟨569, true, (295809/1000000)⟩⟩, ⟨.polynomial 4, [72, 70, 29, 35, 47], ⟨234, true, (66197/500000)⟩⟩, ⟨.polynomial 69, [35, 28, 67, 66, 43], ⟨358, true, (146833/1000000)⟩⟩, ⟨.polynomial 70, [1, 62, 7, 68, 43], ⟨248, true, (149101/1000000)⟩⟩]
def state76 : List Endpoint := [⟨248, true, (149101/1000000)⟩, ⟨358, true, (146833/1000000)⟩, ⟨234, true, (66197/500000)⟩, ⟨569, true, (295809/1000000)⟩, ⟨156, true, (174847/500000)⟩, ⟨489, true, (66213/200000)⟩, ⟨139, true, (49287/125000)⟩, ⟨247, true, (171281/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 71, [7, 5, 0, 61, 51], ⟨478, true, (145211/1000000)⟩⟩, ⟨.polynomial 11, [81, 72, 80, 11, 55], ⟨357, true, (27573/200000)⟩⟩, ⟨.polynomial 73, [70, 65, 3, 67, 49], ⟨345, true, (25141/200000)⟩⟩, ⟨.polynomial 74, [77, 6, 75, 27, 20], ⟨269, true, (159671/1000000)⟩⟩, ⟨.polynomial 91, [13, 65, 11, 38, 20], ⟨279, true, (79639/500000)⟩⟩, ⟨.polynomial 76, [68, 81, 6, 79, 74, 77, 49], ⟨268, true, (20231/200000)⟩⟩, ⟨.polynomial 25, [6, 72, 11, 82, 79, 47, 56], ⟨346, true, (5901/40000)⟩⟩, ⟨.polynomial 31, [87, 28, 50, 41, 49, 64, 35], ⟨79, true, (127373/1000000)⟩⟩]
def state77 : List Endpoint := [⟨79, true, (127373/1000000)⟩, ⟨346, true, (5901/40000)⟩, ⟨268, true, (20231/200000)⟩, ⟨279, true, (79639/500000)⟩, ⟨269, true, (159671/1000000)⟩, ⟨345, true, (25141/200000)⟩, ⟨357, true, (27573/200000)⟩, ⟨478, true, (145211/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨79, true, (127373/1000000)⟩, ⟨346, true, (5901/40000)⟩, ⟨268, true, (20231/200000)⟩, ⟨279, true, (79639/500000)⟩, ⟨269, true, (159671/1000000)⟩, ⟨345, true, (25141/200000)⟩, ⟨357, true, (27573/200000)⟩, ⟨478, true, (145211/1000000)⟩, ⟨248, true, (149101/1000000)⟩, ⟨358, true, (146833/1000000)⟩, ⟨156, true, (174847/500000)⟩, ⟨139, true, (49287/125000)⟩, ⟨247, true, (171281/500000)⟩, ⟨245, true, (179099/500000)⟩, ⟨45, true, (14871/50000)⟩, ⟨137, true, (388377/1000000)⟩, ⟨37, true, (93249/250000)⟩, ⟨356, true, (17859/125000)⟩, ⟨26, true, (26007/200000)⟩, ⟨179, true, (62461/500000)⟩, ⟨146, true, (198323/1000000)⟩, ⟨47, true, (5571/50000)⟩, ⟨138, true, (328753/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (35907007/62750000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 19, 20, 21, 23, 26, 29, 34, 37, 38, 49, 52, 53, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 32, [43, 33, 22, 34, 9, 19, 26], ⟨379, true, (135177/1000000)⟩⟩, ⟨.polynomial 37, [22, 1, 39], ⟨49, true, (331793/1000000)⟩⟩, ⟨.polynomial 83, [53, 6, 43], ⟨239, true, (345671/1000000)⟩⟩, ⟨.polynomial 89, [4, 45, 23], ⟨134, true, (6857/15625)⟩⟩, ⟨.polynomial 44, [11, 42, 37], ⟨489, true, (331211/1000000)⟩⟩, ⟨.polynomial 92, [17, 37], ⟨47, true, (27877/250000)⟩⟩, ⟨.polynomial 47, [2], ⟨145, false, (8768/15625)⟩⟩, ⟨.polynomial 48, [12], ⟨135, false, (174859/200000)⟩⟩]
def state78 : List Endpoint := [⟨135, false, (174859/200000)⟩, ⟨145, false, (8768/15625)⟩, ⟨47, true, (27877/250000)⟩, ⟨489, true, (331211/1000000)⟩, ⟨134, true, (6857/15625)⟩, ⟨239, true, (345671/1000000)⟩, ⟨49, true, (331793/1000000)⟩, ⟨379, true, (135177/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [39, 10, 60, 26, 22, 21, 48], ⟨456, true, (172237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [40, 11, 61, 27, 3, 21, 16], ⟨467, true, (78359/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [41, 12, 62, 28, 8, 58, 5], ⟨469, true, (15611/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [42, 13, 63, 29, 11, 14, 44], ⟨679, true, (13731/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [42, 18, 66, 28, 65, 23, 48], ⟨179, true, (15621/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [42, 51, 16, 25, 21, 8], ⟨478, true, (36317/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [6, 24, 56, 31, 38, 7], ⟨456, false, (24963/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [7, 52, 30, 21, 39, 40], ⟨347, false, (459957/1000000)⟩⟩]
def state79 : List Endpoint := [⟨347, false, (459957/1000000)⟩, ⟨456, false, (24963/62500)⟩, ⟨478, true, (36317/250000)⟩, ⟨179, true, (15621/125000)⟩, ⟨679, true, (13731/125000)⟩, ⟨469, true, (15611/40000)⟩, ⟨467, true, (78359/500000)⟩, ⟨456, true, (172237/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨347, false, (459957/1000000)⟩, ⟨456, false, (24963/62500)⟩, ⟨478, true, (36317/250000)⟩, ⟨179, true, (15621/125000)⟩, ⟨679, true, (13731/125000)⟩, ⟨469, true, (15611/40000)⟩, ⟨467, true, (78359/500000)⟩, ⟨456, true, (172237/1000000)⟩, ⟨239, true, (345671/1000000)⟩, ⟨379, true, (135177/1000000)⟩, ⟨346, true, (5901/40000)⟩, ⟨248, true, (149101/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨345, false, (153/500)⟩, ⟨489, false, (44312056939/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 13, 15, 17, 24, 39, 40, 43, 44, 45, 49, 50, 51, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [14, 17, 20, 2, 10, 12, 23], ⟨367, true, (2601/25000)⟩⟩, ⟨.polynomial 90, [32, 26, 0], ⟨237, true, (7251/25000)⟩⟩, ⟨.polynomial 57, [31, 29, 9], ⟨245, true, (358237/1000000)⟩⟩, ⟨.polynomial 58, [32, 28, 9], ⟨247, true, (171359/500000)⟩⟩, ⟨.polynomial 65, [25, 24, 7], ⟨149, true, (38871/125000)⟩⟩, ⟨.polynomial 66, [7, 25, 22], ⟨489, true, (82817/250000)⟩⟩, ⟨.polynomial 68, [25, 24, 10], ⟨569, true, (36981/125000)⟩⟩, ⟨.polynomial 4, [37, 35, 15, 18, 22], ⟨234, true, (66219/500000)⟩⟩]
def state80 : List Endpoint := [⟨234, true, (66219/500000)⟩, ⟨569, true, (36981/125000)⟩, ⟨489, true, (82817/250000)⟩, ⟨149, true, (38871/125000)⟩, ⟨247, true, (171359/500000)⟩, ⟨245, true, (358237/1000000)⟩, ⟨237, true, (7251/25000)⟩, ⟨367, true, (2601/25000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 70, [0, 30, 5, 32, 21], ⟨248, true, (74563/500000)⟩⟩, ⟨.polynomial 71, [5, 3, 0, 29, 25], ⟨478, true, (18169/125000)⟩⟩, ⟨.polynomial 74, [39, 3, 37, 15, 11], ⟨269, true, (1997/12500)⟩⟩, ⟨.polynomial 91, [9, 31, 7, 20, 11], ⟨279, true, (31873/200000)⟩⟩, ⟨.polynomial 83, [43, 1, 35], ⟨239, true, (2161/6250)⟩⟩, ⟨.polynomial 40, [39, 1, 31], ⟨259, true, (69073/200000)⟩⟩, ⟨.polynomial 44, [4, 34, 31], ⟨489, true, (41419/125000)⟩⟩]
def state81 : List Endpoint := [⟨489, true, (41419/125000)⟩, ⟨259, true, (69073/200000)⟩, ⟨239, true, (2161/6250)⟩, ⟨279, true, (31873/200000)⟩, ⟨269, true, (1997/12500)⟩, ⟨478, true, (18169/125000)⟩, ⟨248, true, (74563/500000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-2161/6250),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-69073/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-41419/125000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-38871/125000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-1997/12500),[])]
def factor6 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-31873/200000),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (2161/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((2161/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (69073/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((69073/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨489, true, (41419/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((41419/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (38871/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((38871/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (1997/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((1997/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (31873/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((31873/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(106147/200000)), ((93853/200000),(220/251)), ((23343/55000),(220/251)), ((446607/1000000),(220/251)), ((23343/55000),(220/251)), ((56653/200000),(36681/50000)), ((31/251),(237349/500000)), ((131037/500000),(73863/100000)), ((258709/500000),(220/251)), ((325077/500000),1), ((31/251),(136937/250000)), ((31/251),(127613/250000)), ((367693/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(106147/200000)), ((93853/200000),(220/251)), ((23343/55000),(220/251)), ((446607/1000000),(220/251)), ((23343/55000),(220/251)), ((56653/200000),(36681/50000)), ((31/251),(11873/25000)), ((131037/500000),(73863/100000)), ((258709/500000),(220/251)), ((325077/500000),1), ((31/251),(136937/250000)), ((31/251),(127613/250000)), ((367693/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(106147/200000)⟩, ⟨0,2,true,(93853/200000)⟩, ⟨1,4,true,(446607/1000000)⟩, ⟨2,10,true,(325077/500000)⟩, ⟨3,11,false,(136937/250000)⟩, ⟨4,13,true,(367693/500000)⟩, ⟨5,6,true,(56653/200000)⟩, ⟨6,8,true,(131037/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨7,7,false,(237349/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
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
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage1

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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmm
