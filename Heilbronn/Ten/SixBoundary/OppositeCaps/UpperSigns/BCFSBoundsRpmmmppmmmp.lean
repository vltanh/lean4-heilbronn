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

/-! The scalar contradiction of the BC/FS route BoundsRpmmmppmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (950539939/1718750000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (138893759/251000000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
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
    cap_seed hs (3,5,8) false (950539939/1718750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((950539939/1718750000))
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
    cap_seed hs (3,4,5) true (138893759/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((138893759/251000000))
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
    cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((2908323117/3465055000))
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmppmmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 5 2 6 8 9
def clause : Clause := [[(-1,[268, 459]), (-1,[689, 245]), (1,[289, 456]), (-1,[269, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (-1,[137, 489]), (1,[347, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by
      have h := p.upper_area.1
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.2
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by simpa [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 78, 84, 81, 21], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 1, [85, 54, 83, 58, 13], ⟨29, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [66, 60, 63, 62, 16], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 3, [52, 45, 51, 50, 8], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [66, 40, 65, 41, 18], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [56, 42, 55, 44, 14], ⟨148, true, (118219/1000000)⟩⟩, ⟨.polynomial 6, [87, 65, 82, 77, 27], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [91, 41, 80, 72, 18], ⟨14, true, (59117/500000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (59117/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (118219/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (107811/1000000)⟩, ⟨13, true, (106073/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 37, 81, 57, 13], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [88, 46, 84, 59, 16], ⟨48, true, (93833/1000000)⟩⟩, ⟨.polynomial 10, [78, 5, 63, 60, 14], ⟨248, true, (21567/200000)⟩⟩, ⟨.polynomial 11, [9, 45, 84, 72, 27], ⟨129, true, (56367/500000)⟩⟩, ⟨.polynomial 12, [79, 35, 65, 53, 16], ⟨279, true, (131143/1000000)⟩⟩, ⟨.polynomial 13, [71, 8, 66, 49, 26], ⟨589, true, (107401/1000000)⟩⟩, ⟨.polynomial 14, [38, 80, 0, 78, 41, 3, 27], ⟨568, true, (13453/100000)⟩⟩, ⟨.polynomial 15, [48, 13, 87, 76, 5, 12, 25], ⟨46, true, (19823/200000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (19823/200000)⟩, ⟨568, true, (13453/100000)⟩, ⟨589, true, (107401/1000000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨48, true, (93833/1000000)⟩, ⟨15, true, (21567/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [51, 69, 48, 4, 10, 3, 29], ⟨178, true, (51643/500000)⟩⟩, ⟨.polynomial 17, [9, 10, 52, 98, 91, 69, 25], ⟨47, true, (104431/1000000)⟩⟩, ⟨.polynomial 18, [73, 54, 42, 84, 15, 55, 28], ⟨456, true, (7037/62500)⟩⟩, ⟨.polynomial 19, [104, 54, 78, 11, 95, 84, 22], ⟨27, true, (66379/500000)⟩⟩, ⟨.polynomial 20, [43, 71, 60, 55, 61, 14, 22], ⟨378, true, (33189/250000)⟩⟩, ⟨.polynomial 21, [17, 94, 98, 66, 101, 50, 40], ⟨169, true, (7037/62500)⟩⟩, ⟨.polynomial 22, [71, 94, 13, 65, 21, 7, 41], ⟨168, true, (101359/1000000)⟩⟩, ⟨.polynomial 23, [74, 46, 58, 63, 69, 18, 23], ⟨347, true, (68849/500000)⟩⟩]
def state2 : List Endpoint := [⟨347, true, (68849/500000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨169, true, (7037/62500)⟩, ⟨378, true, (33189/250000)⟩, ⟨27, true, (66379/500000)⟩, ⟨456, true, (7037/62500)⟩, ⟨47, true, (104431/1000000)⟩, ⟨178, true, (51643/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [4, 100, 83], ⟨25, true, (159379/500000)⟩⟩, ⟨.polynomial 25, [7, 101, 63], ⟨45, true, (290431/1000000)⟩⟩, ⟨.polynomial 26, [96, 86, 22], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 27, [97, 24, 69], ⟨239, true, (317143/1000000)⟩⟩, ⟨.polynomial 28, [92, 88, 9], ⟨245, true, (9331/31250)⟩⟩, ⟨.polynomial 29, [88, 16, 55], ⟨259, true, (317143/1000000)⟩⟩, ⟨.polynomial 30, [6, 71, 61], ⟨349, true, (161849/500000)⟩⟩, ⟨.polynomial 31, [24, 72, 57], ⟨359, true, (317143/1000000)⟩⟩]
def state3 : List Endpoint := [⟨359, true, (317143/1000000)⟩, ⟨349, true, (161849/500000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨245, true, (9331/31250)⟩, ⟨239, true, (317143/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (290431/1000000)⟩, ⟨25, true, (159379/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 74, 10], ⟨139, true, (9331/31250)⟩⟩, ⟨.polynomial 33, [12, 74, 56], ⟨389, true, (79689/250000)⟩⟩, ⟨.polynomial 34, [73], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 35, [84], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [58, 100, 20, 119, 57, 53], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 101, 21, 120, 116, 105, 87], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [59, 97, 114, 18, 119, 11], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 98, 115, 19, 29, 28, 76], ⟨478, true, (95111/1000000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (95111/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨389, true, (79689/250000)⟩, ⟨139, true, (9331/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨478, true, (95111/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨389, true, (79689/250000)⟩, ⟨139, true, (9331/31250)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (161849/500000)⟩, ⟨259, true, (317143/1000000)⟩, ⟨245, true, (9331/31250)⟩, ⟨239, true, (317143/1000000)⟩, ⟨45, true, (290431/1000000)⟩, ⟨25, true, (159379/500000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨47, true, (104431/1000000)⟩, ⟨178, true, (51643/500000)⟩, ⟨46, true, (19823/200000)⟩, ⟨279, true, (131143/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (59117/500000)⟩, ⟨148, true, (118219/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 22, 23, 24, 27, 28, 29, 31, 32, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 81, 82, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 103, 104, 105, 108, 109, 110, 112, 113, 114, 116, 117, 120, 121, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [44, 73, 84, 92, 13, 11, 59], ⟨456, true, (79059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 74, 85, 93, 17, 79, 1], ⟨467, true, (15791/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 28, 90, 91, 87, 9, 55], ⟨169, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [45, 5, 87, 92, 89, 68, 20], ⟨167, true, (24943/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [45, 64, 91, 20, 89, 60, 57], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 4, 81, 84, 98, 28, 27], ⟨16, true, (123/1250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [45, 5, 82, 85, 83, 16], ⟨269, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [46, 6, 83, 86, 45, 65], ⟨469, false, (627687/1000000)⟩⟩]
def state5 : List Endpoint := [⟨469, false, (627687/1000000)⟩, ⟨269, true, (34071/250000)⟩, ⟨16, true, (123/1250)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (24943/200000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (15791/125000)⟩, ⟨456, true, (79059/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 63, 27, 86, 89, 76, 14], ⟨378, true, (164861/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [44, 57, 2, 82, 20, 68, 67], ⟨456, true, (79221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [45, 57, 29, 82, 21, 69, 68], ⟨457, true, (57407/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 65, 76, 12, 105, 25, 104], ⟨27, true, (164861/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [45, 27, 14, 78, 106, 105, 103], ⟨26, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [45, 10, 76, 79, 82, 22], ⟨346, true, (100833/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [46, 11, 77, 80, 81, 22], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [47, 12, 78, 81, 83, 39, 40], ⟨468, true, (98161/1000000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (98161/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨346, true, (100833/1000000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (164861/1000000)⟩, ⟨457, true, (57407/500000)⟩, ⟨456, true, (79221/500000)⟩, ⟨378, true, (164861/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [48, 13, 79, 82, 50, 69], ⟨156, false, (627687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [48, 64, 79, 8, 29, 88], ⟨279, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,1, false⟩, [49, 65, 80, 9, 51, 50], ⟨137, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 73, 76, 8, 37, 107, 13], ⟨67, true, (7981/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [49, 15, 75, 77, 4, 35, 68], ⟨678, true, (15987/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 70, 76, 19, 44, 15, 106], ⟨17, true, (48769/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [5, 18, 74, 76, 92, 91, 8], ⟨347, true, (153281/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [50, 70, 18, 40, 84, 82, 81], ⟨457, true, (118069/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (118069/1000000)⟩, ⟨347, true, (153281/1000000)⟩, ⟨17, true, (48769/500000)⟩, ⟨678, true, (15987/125000)⟩, ⟨67, true, (7981/62500)⟩, ⟨137, false, (597/1000)⟩, ⟨279, true, (34071/250000)⟩, ⟨156, false, (627687/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨457, true, (118069/1000000)⟩, ⟨347, true, (153281/1000000)⟩, ⟨17, true, (48769/500000)⟩, ⟨678, true, (15987/125000)⟩, ⟨67, true, (7981/62500)⟩, ⟨137, false, (597/1000)⟩, ⟨279, true, (34071/250000)⟩, ⟨468, true, (98161/1000000)⟩, ⟨356, true, (34071/250000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (164861/1000000)⟩, ⟨456, true, (79221/500000)⟩, ⟨378, true, (164861/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨269, true, (34071/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (24943/200000)⟩, ⟨169, true, (79221/500000)⟩, ⟨467, true, (15791/125000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨168, true, (101359/1000000)⟩, ⟨47, true, (104431/1000000)⟩, ⟨129, true, (56367/500000)⟩, ⟨248, true, (21567/200000)⟩, ⟨15, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 39, 40, 44, 45, 46, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 117, 118] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 36, [82, 42], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 37, [11, 81, 71], ⟨25, true, (350861/1000000)⟩⟩, ⟨.polynomial 38, [11, 80, 70], ⟨28, true, (304069/1000000)⟩⟩, ⟨.polynomial 39, [84, 7, 64], ⟨37, true, (9803/31250)⟩⟩, ⟨.polynomial 40, [85, 82, 24], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 41, [30, 85, 5], ⟨45, true, (631/2000)⟩⟩, ⟨.polynomial 42, [86, 10, 58], ⟨56, true, (9803/31250)⟩⟩, ⟨.polynomial 43, [84, 78, 15], ⟨235, true, (80571/250000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (80571/250000)⟩, ⟨56, true, (9803/31250)⟩, ⟨45, true, (631/2000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (9803/31250)⟩, ⟨28, true, (304069/1000000)⟩, ⟨25, true, (350861/1000000)⟩, ⟨34, true, (322933/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [85, 22, 68], ⟨239, true, (80571/250000)⟩⟩, ⟨.polynomial 45, [82, 80, 20], ⟨245, true, (172221/500000)⟩⟩, ⟨.polynomial 46, [83, 79, 28], ⟨247, true, (39041/125000)⟩⟩, ⟨.polynomial 47, [81, 17, 61], ⟨259, true, (80571/250000)⟩⟩, ⟨.polynomial 48, [13, 71, 67], ⟨349, true, (339281/1000000)⟩⟩, ⟨.polynomial 49, [32, 72, 63], ⟨359, true, (80571/250000)⟩⟩, ⟨.polynomial 50, [76, 75, 30], ⟨137, true, (62143/200000)⟩⟩, ⟨.polynomial 51, [77, 35, 39], ⟨138, true, (78107/250000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (78107/250000)⟩, ⟨137, true, (62143/200000)⟩, ⟨359, true, (80571/250000)⟩, ⟨349, true, (339281/1000000)⟩, ⟨259, true, (80571/250000)⟩, ⟨247, true, (39041/125000)⟩, ⟨245, true, (172221/500000)⟩, ⟨239, true, (80571/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [78, 76, 33], ⟨139, true, (172221/500000)⟩⟩, ⟨.polynomial 53, [29, 76, 65], ⟨389, true, (350861/1000000)⟩⟩, ⟨.polynomial 54, [18, 74, 72], ⟨145, true, (304069/1000000)⟩⟩, ⟨.polynomial 55, [75, 74, 34], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 56, [23, 69, 68], ⟨689, true, (39237/125000)⟩⟩, ⟨.polynomial 0, [105, 49, 104, 103, 67], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 1, [105, 89, 19, 48, 60], ⟨29, true, (117737/1000000)⟩⟩, ⟨.polynomial 57, [98, 95, 14, 50, 59], ⟨234, true, (113287/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (113287/1000000)⟩, ⟨29, true, (117737/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (39237/125000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (350861/1000000)⟩, ⟨139, true, (172221/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 2, [97, 12, 96, 95, 64], ⟨269, true, (136977/1000000)⟩⟩, ⟨.polynomial 58, [91, 9, 89, 88, 48], ⟨358, true, (28607/200000)⟩⟩, ⟨.polynomial 3, [89, 86, 12, 88, 60], ⟨356, true, (136977/1000000)⟩⟩, ⟨.polynomial 59, [26, 85, 21, 91, 49], ⟨48, true, (194033/1000000)⟩⟩, ⟨.polynomial 60, [4, 86, 18, 92, 50], ⟨248, true, (139113/1000000)⟩⟩, ⟨.polynomial 5, [94, 87, 93, 10, 51], ⟨148, true, (110701/500000)⟩⟩, ⟨.polynomial 61, [94, 87, 17, 88, 52], ⟨489, true, (131379/1000000)⟩⟩, ⟨.polynomial 6, [113, 101, 111, 23, 77], ⟨357, true, (136977/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (136977/1000000)⟩, ⟨489, true, (131379/1000000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (139113/1000000)⟩, ⟨48, true, (194033/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (28607/200000)⟩, ⟨269, true, (136977/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [114, 85, 60, 18, 67], ⟨59, true, (113287/1000000)⟩⟩, ⟨.polynomial 63, [96, 91, 7, 14, 63], ⟨345, true, (25743/200000)⟩⟩, ⟨.polynomial 64, [8, 91, 20, 92, 56], ⟨589, true, (7071/50000)⟩⟩, ⟨.polynomial 7, [118, 15, 114, 109, 72], ⟨14, true, (7653/62500)⟩⟩, ⟨.polynomial 8, [14, 89, 115, 99, 70], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 12, [28, 85, 104, 96, 70], ⟨279, true, (136977/1000000)⟩⟩, ⟨.polynomial 65, [110, 86, 0, 7, 74], ⟨479, true, (11771/125000)⟩⟩, ⟨.polynomial 66, [97, 35, 13, 64, 103, 119, 61], ⟨78, true, (86209/500000)⟩⟩]
def state12 : List Endpoint := [⟨78, true, (86209/500000)⟩, ⟨479, true, (11771/125000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (7653/62500)⟩, ⟨589, true, (7071/50000)⟩, ⟨345, true, (25743/200000)⟩, ⟨59, true, (113287/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨78, true, (86209/500000)⟩, ⟨479, true, (11771/125000)⟩, ⟨279, true, (136977/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (7653/62500)⟩, ⟨589, true, (7071/50000)⟩, ⟨345, true, (25743/200000)⟩, ⟨59, true, (113287/1000000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (131379/1000000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (139113/1000000)⟩, ⟨48, true, (194033/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨358, true, (28607/200000)⟩, ⟨269, true, (136977/1000000)⟩, ⟨234, true, (113287/1000000)⟩, ⟨29, true, (117737/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (39237/125000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (350861/1000000)⟩, ⟨139, true, (172221/500000)⟩, ⟨137, true, (62143/200000)⟩, ⟨247, true, (39041/125000)⟩, ⟨245, true, (172221/500000)⟩, ⟨56, true, (9803/31250)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (350861/1000000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨347, true, (153281/1000000)⟩, ⟨17, true, (48769/500000)⟩, ⟨137, false, (597/1000)⟩, ⟨468, true, (98161/1000000)⟩, ⟨26, true, (118069/1000000)⟩, ⟨27, true, (164861/1000000)⟩, ⟨469, false, (627687/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 29, 30, 33, 35, 38, 40, 41, 42, 45, 47, 49, 50, 53, 55, 60, 61, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 14, [19, 25, 5, 80, 61, 11, 50], ⟨568, true, (2283/12500)⟩⟩, ⟨.polynomial 67, [73, 35, 4, 85, 19, 79, 55], ⟨126, true, (116423/1000000)⟩⟩, ⟨.polynomial 68, [69, 86, 16, 82, 75, 80, 42], ⟨268, true, (1/10)⟩⟩, ⟨.polynomial 15, [36, 20, 88, 82, 15, 18, 51], ⟨46, true, (23429/200000)⟩⟩, ⟨.polynomial 69, [30, 26, 65, 22, 11, 75, 51], ⟨69, true, (5303/31250)⟩⟩, ⟨.polynomial 70, [16, 74, 14, 89, 84, 43, 53], ⟨346, true, (61093/500000)⟩⟩, ⟨.polynomial 71, [95, 71, 9, 36, 24, 35, 53], ⟨47, true, (1071/10000)⟩⟩, ⟨.polynomial 72, [18, 67, 16, 84, 82, 36, 57], ⟨578, true, (61093/500000)⟩⟩]
def state13 : List Endpoint := [⟨578, true, (61093/500000)⟩, ⟨47, true, (1071/10000)⟩, ⟨346, true, (61093/500000)⟩, ⟨69, true, (5303/31250)⟩, ⟨46, true, (23429/200000)⟩, ⟨268, true, (1/10)⟩, ⟨126, true, (116423/1000000)⟩, ⟨568, true, (2283/12500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [75, 31, 22, 73, 81, 72, 48], ⟨178, true, (166169/1000000)⟩⟩, ⟨.polynomial 22, [81, 94, 12, 47, 27, 8, 63], ⟨168, true, (55359/500000)⟩⟩, ⟨.polynomial 74, [26, 68, 34, 31, 93, 19, 58], ⟨347, true, (35773/200000)⟩⟩, ⟨.polynomial 75, [45, 7, 91], ⟨24, true, (164107/500000)⟩⟩, ⟨.polynomial 25, [5, 99, 41], ⟨45, true, (318169/1000000)⟩⟩, ⟨.polynomial 26, [97, 91, 26], ⟨235, true, (322977/1000000)⟩⟩, ⟨.polynomial 27, [98, 29, 83], ⟨239, true, (322977/1000000)⟩⟩, ⟨.polynomial 29, [92, 17, 75], ⟨259, true, (322977/1000000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (322977/1000000)⟩, ⟨239, true, (322977/1000000)⟩, ⟨235, true, (322977/1000000)⟩, ⟨45, true, (318169/1000000)⟩, ⟨24, true, (164107/500000)⟩, ⟨347, true, (35773/200000)⟩, ⟨168, true, (55359/500000)⟩, ⟨178, true, (166169/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [14, 13, 6], ⟨128, true, (327141/1000000)⟩⟩, ⟨.polynomial 30, [6, 85, 18], ⟨349, true, (366033/1000000)⟩⟩, ⟨.polynomial 31, [26, 86, 78], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 77, [10, 56, 77], ⟨189, true, (188619/500000)⟩⟩, ⟨.polynomial 78, [81, 59], ⟨59, true, (116181/1000000)⟩⟩, ⟨.polynomial 34, [41], ⟨134, false, (695931/1000000)⟩⟩, ⟨.polynomial 35, [28], ⟨135, false, (174257/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 103, 19, 57, 50, 105, 96], ⟨368, true, (15181/125000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨189, true, (188619/500000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (366033/1000000)⟩, ⟨128, true, (327141/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 101, 111, 59, 113, 10], ⟨357, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 102, 112, 60, 37, 36, 92], ⟨478, true, (1763/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 23, 111, 60, 13, 51, 93], ⟨456, true, (172747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [82, 24, 112, 61, 31, 108, 37], ⟨146, true, (191537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 25, 113, 62, 21, 52, 2], ⟨467, true, (28287/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 42, 55, 117, 115, 51, 92], ⟨169, true, (18299/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 6, 115, 118, 61, 53, 21], ⟨167, true, (143071/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [83, 23, 31, 118, 117, 94, 11], ⟨179, true, (61579/500000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (61579/500000)⟩, ⟨167, true, (143071/1000000)⟩, ⟨169, true, (18299/100000)⟩, ⟨467, true, (28287/200000)⟩, ⟨146, true, (191537/1000000)⟩, ⟨456, true, (172747/1000000)⟩, ⟨478, true, (1763/15625)⟩, ⟨357, true, (13707/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [83, 5, 110, 112, 122, 36, 35], ⟨16, true, (24751/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [84, 6, 111, 113, 112, 17], ⟨269, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [84, 35, 36, 58, 116, 107, 55], ⟨378, true, (36977/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [83, 54, 1, 32, 60, 102, 101], ⟨456, true, (22881/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 107, 30, 127, 24, 126], ⟨26, true, (7777/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 101, 60, 12, 128, 65, 127], ⟨27, true, (184957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 102, 61, 13, 111, 105, 48], ⟨478, true, (283/2500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [71, 8, 109, 110, 112, 49, 0], ⟨468, true, (116149/1000000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (116149/1000000)⟩, ⟨478, true, (283/2500)⟩, ⟨27, true, (184957/1000000)⟩, ⟨26, true, (7777/62500)⟩, ⟨456, true, (22881/125000)⟩, ⟨378, true, (36977/200000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (24751/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨468, true, (116149/1000000)⟩, ⟨27, true, (184957/1000000)⟩, ⟨26, true, (7777/62500)⟩, ⟨456, true, (22881/125000)⟩, ⟨378, true, (36977/200000)⟩, ⟨269, true, (13707/100000)⟩, ⟨16, true, (24751/250000)⟩, ⟨179, true, (61579/500000)⟩, ⟨167, true, (143071/1000000)⟩, ⟨169, true, (18299/100000)⟩, ⟨467, true, (28287/200000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (366033/1000000)⟩, ⟨128, true, (327141/1000000)⟩, ⟨239, true, (322977/1000000)⟩, ⟨347, true, (35773/200000)⟩, ⟨168, true, (55359/500000)⟩, ⟨178, true, (166169/1000000)⟩, ⟨578, true, (61093/500000)⟩, ⟨47, true, (1071/10000)⟩, ⟨69, true, (5303/31250)⟩, ⟨479, true, (11771/125000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (7653/62500)⟩, ⟨345, true, (25743/200000)⟩, ⟨148, true, (110701/500000)⟩, ⟨248, true, (139113/1000000)⟩, ⟨689, true, (39237/125000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨56, true, (9803/31250)⟩, ⟨469, false, (627687/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23, 25, 29, 30, 31, 32, 33, 35, 41, 43, 44, 46, 50, 51, 59, 60, 66, 76, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 9, 64, 66, 67, 16], ⟨356, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [43, 10, 65, 67, 14, 59], ⟨156, false, (623883/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [43, 55, 65, 6, 21, 72], ⟨279, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [42, 10, 29, 63, 17, 45], ⟨137, false, (116223/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 11, 30, 64, 4, 25, 36], ⟨678, true, (36177/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [40, 59, 31, 15, 33, 11, 86], ⟨17, true, (98263/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 14, 63, 65, 68, 36, 6], ⟨478, true, (115591/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 29, 30, 66, 41, 13, 87], ⟨67, true, (137567/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (137567/1000000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨17, true, (98263/1000000)⟩, ⟨678, true, (36177/250000)⟩, ⟨137, false, (116223/200000)⟩, ⟨279, true, (13707/100000)⟩, ⟨156, false, (623883/1000000)⟩, ⟨356, true, (13707/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [45, 61, 15, 30, 41, 70, 69], ⟨457, true, (15181/125000)⟩⟩, ⟨.polynomial 37, [10, 91, 81], ⟨25, true, (370957/1000000)⟩⟩, ⟨.polynomial 39, [93, 2, 75], ⟨37, true, (323567/1000000)⟩⟩, ⟨.polynomial 40, [94, 91, 23], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 42, [94, 4, 69], ⟨56, true, (323567/1000000)⟩⟩, ⟨.polynomial 43, [92, 86, 12], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 44, [93, 19, 78], ⟨239, true, (32307/100000)⟩⟩, ⟨.polynomial 45, [90, 88, 18], ⟨245, true, (46131/125000)⟩⟩]
def state19 : List Endpoint := [⟨245, true, (46131/125000)⟩, ⟨239, true, (32307/100000)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (323567/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (323567/1000000)⟩, ⟨25, true, (370957/1000000)⟩, ⟨457, true, (15181/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 46, [91, 87, 26], ⟨247, true, (65487/200000)⟩⟩, ⟨.polynomial 47, [89, 14, 72], ⟨259, true, (32307/100000)⟩⟩, ⟨.polynomial 49, [29, 81, 73], ⟨359, true, (32307/100000)⟩⟩, ⟨.polynomial 50, [85, 84, 27], ⟨137, true, (329071/1000000)⟩⟩, ⟨.polynomial 51, [86, 32, 41], ⟨138, true, (162583/500000)⟩⟩, ⟨.polynomial 52, [87, 85, 30], ⟨139, true, (36899/100000)⟩⟩, ⟨.polynomial 53, [26, 85, 75], ⟨389, true, (74177/200000)⟩⟩, ⟨.polynomial 54, [14, 83, 82], ⟨145, true, (38431/125000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (38431/125000)⟩, ⟨389, true, (74177/200000)⟩, ⟨139, true, (36899/100000)⟩, ⟨138, true, (162583/500000)⟩, ⟨137, true, (329071/1000000)⟩, ⟨359, true, (32307/100000)⟩, ⟨259, true, (32307/100000)⟩, ⟨247, true, (65487/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [84, 50, 31], ⟨149, true, (155163/500000)⟩⟩, ⟨.polynomial 79, [84, 82, 33], ⟨156, true, (329071/1000000)⟩⟩, ⟨.polynomial 80, [48, 33, 79], ⟨189, true, (382327/1000000)⟩⟩, ⟨.polynomial 56, [22, 81, 80], ⟨689, true, (82677/250000)⟩⟩, ⟨.polynomial 0, [114, 55, 113, 112, 79], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 57, [106, 103, 14, 60, 72], ⟨234, true, (7807/62500)⟩⟩, ⟨.polynomial 2, [105, 12, 104, 103, 76], ⟨269, true, (137083/1000000)⟩⟩, ⟨.polynomial 58, [60, 10, 99, 98, 45], ⟨358, true, (76441/500000)⟩⟩]
def state21 : List Endpoint := [⟨358, true, (76441/500000)⟩, ⟨269, true, (137083/1000000)⟩, ⟨234, true, (7807/62500)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (82677/250000)⟩, ⟨189, true, (382327/1000000)⟩, ⟨156, true, (329071/1000000)⟩, ⟨149, true, (155163/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 3, [99, 96, 13, 98, 74], ⟨356, true, (137083/1000000)⟩⟩, ⟨.polynomial 60, [3, 95, 17, 101, 69], ⟨248, true, (1201/8000)⟩⟩, ⟨.polynomial 5, [103, 96, 102, 10, 70], ⟨148, true, (222429/1000000)⟩⟩, ⟨.polynomial 61, [103, 96, 52, 97, 71], ⟨489, true, (13951/100000)⟩⟩, ⟨.polynomial 6, [120, 108, 118, 22, 87], ⟨357, true, (137083/1000000)⟩⟩, ⟨.polynomial 63, [104, 99, 5, 13, 75], ⟨345, true, (66449/500000)⟩⟩, ⟨.polynomial 64, [6, 99, 19, 100, 74], ⟨589, true, (36163/250000)⟩⟩, ⟨.polynomial 7, [124, 14, 120, 115, 83], ⟨14, true, (247/2000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (247/2000)⟩, ⟨589, true, (36163/250000)⟩, ⟨345, true, (66449/500000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (13951/100000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (1201/8000)⟩, ⟨356, true, (137083/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨14, true, (247/2000)⟩, ⟨589, true, (36163/250000)⟩, ⟨345, true, (66449/500000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (13951/100000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (1201/8000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨358, true, (76441/500000)⟩, ⟨269, true, (137083/1000000)⟩, ⟨234, true, (7807/62500)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (82677/250000)⟩, ⟨189, true, (382327/1000000)⟩, ⟨156, true, (329071/1000000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (74177/200000)⟩, ⟨139, true, (36899/100000)⟩, ⟨137, true, (329071/1000000)⟩, ⟨247, true, (65487/200000)⟩, ⟨245, true, (46131/125000)⟩, ⟨239, true, (32307/100000)⟩, ⟨56, true, (323567/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (323567/1000000)⟩, ⟨25, true, (370957/1000000)⟩, ⟨457, true, (15181/125000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨17, true, (98263/1000000)⟩, ⟨678, true, (36177/250000)⟩, ⟨137, false, (116223/200000)⟩, ⟨27, true, (184957/1000000)⟩, ⟨26, true, (7777/62500)⟩, ⟨456, true, (22881/125000)⟩, ⟨179, true, (61579/500000)⟩, ⟨467, true, (28287/200000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (174257/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨128, true, (327141/1000000)⟩, ⟨347, true, (35773/200000)⟩, ⟨47, true, (1071/10000)⟩, ⟨69, true, (5303/31250)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 41, 42, 43, 47, 50, 52, 53, 55, 58, 60, 64, 65, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 81, [91, 13, 87, 39, 50], ⟨18, true, (119251/1000000)⟩⟩, ⟨.polynomial 8, [12, 65, 88, 74, 49], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 12, [23, 61, 78, 71, 49], ⟨279, true, (137083/1000000)⟩⟩, ⟨.polynomial 65, [83, 62, 0, 7, 52], ⟨479, true, (19091/200000)⟩⟩, ⟨.polynomial 82, [10, 46, 8, 36, 84, 90, 53], ⟨46, true, (122507/1000000)⟩⟩, ⟨.polynomial 66, [73, 29, 13, 46, 79, 93, 48], ⟨78, true, (11257/62500)⟩⟩, ⟨.polynomial 14, [18, 26, 7, 87, 68, 12, 57], ⟨568, true, (202379/1000000)⟩⟩, ⟨.polynomial 67, [80, 39, 5, 92, 18, 86, 62], ⟨126, true, (24293/200000)⟩⟩]
def state23 : List Endpoint := [⟨126, true, (24293/200000)⟩, ⟨568, true, (202379/1000000)⟩, ⟨78, true, (11257/62500)⟩, ⟨46, true, (122507/1000000)⟩, ⟨479, true, (19091/200000)⟩, ⟨279, true, (137083/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (119251/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [76, 93, 16, 89, 82, 87, 51], ⟨268, true, (102993/1000000)⟩⟩, ⟨.polynomial 69, [31, 26, 71, 20, 47, 81, 46], ⟨69, true, (3681/20000)⟩⟩, ⟨.polynomial 70, [16, 80, 14, 95, 90, 46, 59], ⟨346, true, (126893/1000000)⟩⟩, ⟨.polynomial 71, [101, 77, 9, 51, 22, 37, 48], ⟨47, true, (111339/1000000)⟩⟩, ⟨.polynomial 72, [18, 73, 16, 90, 88, 38, 63], ⟨578, true, (126893/1000000)⟩⟩, ⟨.polynomial 73, [81, 31, 21, 79, 87, 78, 56], ⟨178, true, (8737/50000)⟩⟩, ⟨.polynomial 22, [87, 100, 12, 50, 25, 7, 69], ⟨168, true, (56789/500000)⟩⟩, ⟨.polynomial 74, [25, 74, 34, 31, 99, 19, 64], ⟨347, true, (98107/500000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (98107/500000)⟩, ⟨168, true, (56789/500000)⟩, ⟨178, true, (8737/50000)⟩, ⟨578, true, (126893/1000000)⟩, ⟨47, true, (111339/1000000)⟩, ⟨346, true, (126893/1000000)⟩, ⟨69, true, (3681/20000)⟩, ⟨268, true, (102993/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 75, [48, 11, 97], ⟨24, true, (339939/1000000)⟩⟩, ⟨.polynomial 83, [106, 12, 6], ⟨34, true, (214/625)⟩⟩, ⟨.polynomial 26, [103, 97, 25], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 27, [104, 28, 89], ⟨239, true, (323083/1000000)⟩⟩, ⟨.polynomial 29, [98, 17, 81], ⟨259, true, (323083/1000000)⟩⟩, ⟨.polynomial 76, [13, 12, 6], ⟨128, true, (84509/250000)⟩⟩, ⟨.polynomial 84, [99, 13, 51], ⟨278, true, (340701/1000000)⟩⟩, ⟨.polynomial 30, [7, 92, 19], ⟨349, true, (384669/1000000)⟩⟩]
def state25 : List Endpoint := [⟨349, true, (384669/1000000)⟩, ⟨278, true, (340701/1000000)⟩, ⟨128, true, (84509/250000)⟩, ⟨259, true, (323083/1000000)⟩, ⟨239, true, (323083/1000000)⟩, ⟨235, true, (323083/1000000)⟩, ⟨34, true, (214/625)⟩, ⟨24, true, (339939/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 31, [27, 93, 85], ⟨359, true, (323083/1000000)⟩⟩, ⟨.polynomial 85, [60, 21, 85], ⟨469, true, (32989/100000)⟩⟩, ⟨.polynomial 77, [12, 60, 85], ⟨189, true, (195449/500000)⟩⟩, ⟨.polynomial 86, [25], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 34, [43], ⟨134, false, (86569/125000)⟩⟩, ⟨.polynomial 35, [31], ⟨135, false, (433551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 111, 25, 62, 53, 113, 104], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 109, 119, 62, 121, 12], ⟨357, true, (27417/200000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (433551/500000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨189, true, (195449/500000)⟩, ⟨469, true, (32989/100000)⟩, ⟨359, true, (323083/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 23, 118, 64, 32, 114, 37], ⟨146, true, (193507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 24, 119, 65, 21, 52, 60], ⟨467, true, (73587/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 41, 56, 123, 121, 51, 98], ⟨169, true, (48721/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [89, 4, 121, 124, 63, 53, 21], ⟨167, true, (18489/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [89, 23, 30, 124, 123, 100, 9], ⟨179, true, (1947/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [89, 70, 116, 118, 128, 37, 35], ⟨16, true, (99147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [90, 71, 117, 119, 118, 17], ⟨269, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [90, 13, 0, 120, 122, 113, 55], ⟨368, true, (30621/250000)⟩⟩]
def state27 : List Endpoint := [⟨368, true, (30621/250000)⟩, ⟨269, true, (27417/200000)⟩, ⟨16, true, (99147/1000000)⟩, ⟨179, true, (1947/15625)⟩, ⟨167, true, (18489/125000)⟩, ⟨169, true, (48721/250000)⟩, ⟨467, true, (73587/500000)⟩, ⟨146, true, (193507/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨368, true, (30621/250000)⟩, ⟨269, true, (27417/200000)⟩, ⟨16, true, (99147/1000000)⟩, ⟨179, true, (1947/15625)⟩, ⟨167, true, (18489/125000)⟩, ⟨169, true, (48721/250000)⟩, ⟨467, true, (73587/500000)⟩, ⟨146, true, (193507/1000000)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (433551/500000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (384669/1000000)⟩, ⟨278, true, (340701/1000000)⟩, ⟨128, true, (84509/250000)⟩, ⟨239, true, (323083/1000000)⟩, ⟨34, true, (214/625)⟩, ⟨24, true, (339939/1000000)⟩, ⟨347, true, (98107/500000)⟩, ⟨168, true, (56789/500000)⟩, ⟨178, true, (8737/50000)⟩, ⟨578, true, (126893/1000000)⟩, ⟨47, true, (111339/1000000)⟩, ⟨346, true, (126893/1000000)⟩, ⟨69, true, (3681/20000)⟩, ⟨268, true, (102993/1000000)⟩, ⟨479, true, (19091/200000)⟩, ⟨279, true, (137083/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (119251/1000000)⟩, ⟨345, true, (66449/500000)⟩, ⟨148, true, (222429/1000000)⟩, ⟨248, true, (1201/8000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨689, true, (82677/250000)⟩, ⟨156, true, (329071/1000000)⟩, ⟨389, true, (74177/200000)⟩, ⟨137, true, (329071/1000000)⟩, ⟨247, true, (65487/200000)⟩, ⟨245, true, (46131/125000)⟩, ⟨56, true, (323567/1000000)⟩, ⟨25, true, (370957/1000000)⟩, ⟨478, true, (115591/1000000)⟩, ⟨137, false, (116223/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 42, 45, 46, 47, 52, 54, 56, 58, 59, 60, 62, 65, 67, 70, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 27, 28, 39, 85, 76, 37], ⟨378, true, (19681/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [53, 36, 2, 27, 41, 71, 70], ⟨456, true, (39431/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 63, 30, 16, 42, 72, 71], ⟨457, true, (122289/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 10, 77, 27, 97, 21, 96], ⟨26, true, (1577/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 40, 78, 38, 50, 53], ⟨456, false, (411541/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 72, 43, 13, 99, 47, 98], ⟨27, true, (99243/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [50, 10, 79, 80, 82, 38, 49], ⟨468, true, (7333/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 12, 79, 81, 82, 19], ⟨356, true, (27417/200000)⟩⟩]
def state28 : List Endpoint := [⟨356, true, (27417/200000)⟩, ⟨468, true, (7333/62500)⟩, ⟨27, true, (99243/500000)⟩, ⟨456, false, (411541/1000000)⟩, ⟨26, true, (1577/12500)⟩, ⟨457, true, (122289/1000000)⟩, ⟨456, true, (39431/200000)⟩, ⟨378, true, (19681/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [58, 69, 79, 7, 19, 38, 97], ⟨17, true, (49287/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 70, 80, 8, 25, 87], ⟨279, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [58, 13, 37, 78, 20, 61], ⟨137, false, (577287/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 14, 38, 79, 4, 31, 46], ⟨678, true, (4671/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [59, 33, 34, 79, 53, 14, 100], ⟨67, true, (141931/1000000)⟩⟩, ⟨.polynomial 37, [7, 103, 93], ⟨25, true, (192243/500000)⟩⟩, ⟨.polynomial 39, [105, 1, 87], ⟨37, true, (327931/1000000)⟩⟩, ⟨.polynomial 41, [38, 105, 12], ⟨45, true, (81657/250000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (81657/250000)⟩, ⟨37, true, (327931/1000000)⟩, ⟨25, true, (192243/500000)⟩, ⟨67, true, (141931/1000000)⟩, ⟨678, true, (4671/31250)⟩, ⟨137, false, (577287/1000000)⟩, ⟨279, true, (27417/200000)⟩, ⟨17, true, (49287/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 42, [106, 3, 81], ⟨56, true, (327931/1000000)⟩⟩, ⟨.polynomial 44, [104, 18, 89], ⟨239, true, (64617/200000)⟩⟩, ⟨.polynomial 45, [101, 99, 16], ⟨245, true, (76631/200000)⟩⟩, ⟨.polynomial 46, [102, 98, 25], ⟨247, true, (166587/500000)⟩⟩, ⟨.polynomial 49, [28, 91, 83], ⟨359, true, (64617/200000)⟩⟩, ⟨.polynomial 50, [95, 94, 25], ⟨137, true, (41739/125000)⟩⟩, ⟨.polynomial 51, [96, 22, 42], ⟨138, true, (164531/500000)⟩⟩, ⟨.polynomial 52, [97, 95, 28], ⟨139, true, (95221/250000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (95221/250000)⟩, ⟨138, true, (164531/500000)⟩, ⟨137, true, (41739/125000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (166587/500000)⟩, ⟨245, true, (76631/200000)⟩, ⟨239, true, (64617/200000)⟩, ⟨56, true, (327931/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [23, 95, 85], ⟨389, true, (38281/100000)⟩⟩, ⟨.polynomial 54, [22, 93, 92], ⟨145, true, (308289/1000000)⟩⟩, ⟨.polynomial 55, [94, 53, 29], ⟨149, true, (313063/1000000)⟩⟩, ⟨.polynomial 87, [33, 54, 89], ⟨469, true, (335629/1000000)⟩⟩, ⟨.polynomial 79, [95, 93, 32], ⟨156, true, (41739/125000)⟩⟩, ⟨.polynomial 80, [50, 32, 90], ⟨189, true, (98087/250000)⟩⟩, ⟨.polynomial 56, [18, 92, 91], ⟨689, true, (20967/62500)⟩⟩, ⟨.polynomial 57, [116, 113, 13, 64, 83], ⟨234, true, (64487/500000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (64487/500000)⟩, ⟨689, true, (20967/62500)⟩, ⟨189, true, (98087/250000)⟩, ⟨156, true, (41739/125000)⟩, ⟨469, true, (335629/1000000)⟩, ⟨149, true, (313063/1000000)⟩, ⟨145, true, (308289/1000000)⟩, ⟨389, true, (38281/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨234, true, (64487/500000)⟩, ⟨689, true, (20967/62500)⟩, ⟨189, true, (98087/250000)⟩, ⟨156, true, (41739/125000)⟩, ⟨469, true, (335629/1000000)⟩, ⟨149, true, (313063/1000000)⟩, ⟨145, true, (308289/1000000)⟩, ⟨389, true, (38281/100000)⟩, ⟨139, true, (95221/250000)⟩, ⟨138, true, (164531/500000)⟩, ⟨137, true, (41739/125000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (166587/500000)⟩, ⟨245, true, (76631/200000)⟩, ⟨56, true, (327931/1000000)⟩, ⟨45, true, (81657/250000)⟩, ⟨37, true, (327931/1000000)⟩, ⟨25, true, (192243/500000)⟩, ⟨678, true, (4671/31250)⟩, ⟨137, false, (577287/1000000)⟩, ⟨279, true, (27417/200000)⟩, ⟨17, true, (49287/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨27, true, (99243/500000)⟩, ⟨456, false, (411541/1000000)⟩, ⟨26, true, (1577/12500)⟩, ⟨457, true, (122289/1000000)⟩, ⟨456, true, (39431/200000)⟩, ⟨368, true, (30621/250000)⟩, ⟨179, true, (1947/15625)⟩, ⟨467, true, (73587/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (433551/500000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨349, true, (384669/1000000)⟩, ⟨128, true, (84509/250000)⟩, ⟨34, true, (214/625)⟩, ⟨347, true, (98107/500000)⟩, ⟨47, true, (111339/1000000)⟩, ⟨69, true, (3681/20000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (66449/500000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 35, 38, 40, 41, 42, 43, 45, 47, 49, 51, 55, 57, 61, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [42, 9, 74, 73, 33], ⟨358, true, (7817/50000)⟩⟩, ⟨.polynomial 59, [38, 69, 16, 75, 45], ⟨48, true, (50833/250000)⟩⟩, ⟨.polynomial 60, [2, 70, 15, 76, 46], ⟨248, true, (155647/1000000)⟩⟩, ⟨.polynomial 5, [78, 71, 77, 9, 47], ⟨148, true, (44537/200000)⟩⟩, ⟨.polynomial 61, [78, 71, 39, 72, 48], ⟨489, true, (145173/1000000)⟩⟩, ⟨.polynomial 63, [78, 73, 4, 11, 50], ⟨345, true, (134321/1000000)⟩⟩, ⟨.polynomial 64, [5, 73, 17, 74, 50], ⟨589, true, (145707/1000000)⟩⟩, ⟨.polynomial 7, [98, 12, 94, 89, 58], ⟨14, true, (3099/25000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (3099/25000)⟩, ⟨589, true, (145707/1000000)⟩, ⟨345, true, (134321/1000000)⟩, ⟨489, true, (145173/1000000)⟩, ⟨148, true, (44537/200000)⟩, ⟨248, true, (155647/1000000)⟩, ⟨48, true, (50833/250000)⟩, ⟨358, true, (7817/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 81, [99, 10, 95, 44, 59], ⟨18, true, (122767/1000000)⟩⟩, ⟨.polynomial 88, [90, 71, 88, 13, 33], ⟨269, true, (138893/1000000)⟩⟩, ⟨.polynomial 65, [90, 69, 30, 5, 60], ⟨479, true, (96341/1000000)⟩⟩, ⟨.polynomial 82, [8, 51, 6, 36, 91, 97, 61], ⟨46, true, (25443/200000)⟩⟩, ⟨.polynomial 66, [80, 28, 11, 51, 86, 100, 56], ⟨78, true, (92407/500000)⟩⟩, ⟨.polynomial 14, [14, 26, 6, 94, 75, 10, 65], ⟨568, true, (105827/500000)⟩⟩, ⟨.polynomial 67, [87, 39, 55, 99, 48, 93, 70], ⟨126, true, (61417/500000)⟩⟩, ⟨.polynomial 68, [83, 100, 14, 96, 89, 94, 59], ⟨268, true, (26011/250000)⟩⟩]
def state33 : List Endpoint := [⟨268, true, (26011/250000)⟩, ⟨126, true, (61417/500000)⟩, ⟨568, true, (105827/500000)⟩, ⟨78, true, (92407/500000)⟩, ⟨46, true, (25443/200000)⟩, ⟨479, true, (96341/1000000)⟩, ⟨269, true, (138893/1000000)⟩, ⟨18, true, (122767/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [30, 24, 78, 50, 59, 88, 48], ⟨69, true, (191293/1000000)⟩⟩, ⟨.polynomial 70, [14, 87, 12, 102, 97, 45, 67], ⟨346, true, (1289/10000)⟩⟩, ⟨.polynomial 71, [108, 84, 59, 56, 52, 44, 50], ⟨47, true, (22829/200000)⟩⟩, ⟨.polynomial 72, [16, 80, 14, 97, 95, 45, 71], ⟨578, true, (25749/200000)⟩⟩, ⟨.polynomial 73, [88, 30, 19, 86, 94, 85, 64], ⟨178, true, (88631/500000)⟩⟩, ⟨.polynomial 22, [94, 107, 62, 49, 55, 7, 77], ⟨168, true, (2297/20000)⟩⟩, ⟨.polynomial 74, [22, 81, 34, 29, 106, 17, 72], ⟨347, true, (205409/1000000)⟩⟩, ⟨.polynomial 75, [48, 11, 104], ⟨24, true, (2771/8000)⟩⟩]
def state34 : List Endpoint := [⟨24, true, (2771/8000)⟩, ⟨347, true, (205409/1000000)⟩, ⟨168, true, (2297/20000)⟩, ⟨178, true, (88631/500000)⟩, ⟨578, true, (25749/200000)⟩, ⟨47, true, (22829/200000)⟩, ⟨346, true, (1289/10000)⟩, ⟨69, true, (191293/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 83, [113, 12, 6], ⟨34, true, (69823/200000)⟩⟩, ⟨.polynomial 27, [110, 15, 95], ⟨239, true, (324893/1000000)⟩⟩, ⟨.polynomial 76, [11, 10, 4], ⟨128, true, (10679/31250)⟩⟩, ⟨.polynomial 84, [104, 11, 45], ⟨278, true, (86629/250000)⟩⟩, ⟨.polynomial 30, [5, 97, 17], ⟨349, true, (1579/4000)⟩⟩, ⟨.polynomial 85, [59, 18, 89], ⟨469, true, (67303/200000)⟩⟩, ⟨.polynomial 77, [9, 59, 89], ⟨189, true, (39487/100000)⟩⟩, ⟨.polynomial 34, [37], ⟨134, false, (691711/1000000)⟩⟩]
def state35 : List Endpoint := [⟨134, false, (691711/1000000)⟩, ⟨189, true, (39487/100000)⟩, ⟨469, true, (67303/200000)⟩, ⟨349, true, (1579/4000)⟩, ⟨278, true, (86629/250000)⟩, ⟨128, true, (10679/31250)⟩, ⟨239, true, (324893/1000000)⟩, ⟨34, true, (69823/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [26], ⟨135, false, (865679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [91, 111, 121, 56, 31, 30, 101], ⟨478, true, (58157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [91, 18, 120, 59, 26, 116, 30], ⟨146, true, (38829/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [92, 19, 121, 60, 16, 47, 1], ⟨467, true, (15001/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 58, 50, 125, 123, 44, 100], ⟨169, true, (50177/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [92, 65, 123, 126, 58, 47, 16], ⟨167, true, (2333/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 18, 25, 126, 125, 102, 7], ⟨179, true, (125029/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [92, 66, 118, 120, 130, 31, 80], ⟨16, true, (99209/1000000)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (99209/1000000)⟩, ⟨179, true, (125029/1000000)⟩, ⟨167, true, (2333/15625)⟩, ⟨169, true, (50177/250000)⟩, ⟨467, true, (15001/100000)⟩, ⟨146, true, (38829/200000)⟩, ⟨478, true, (58157/500000)⟩, ⟨135, false, (865679/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨16, true, (99209/1000000)⟩, ⟨179, true, (125029/1000000)⟩, ⟨167, true, (2333/15625)⟩, ⟨169, true, (50177/250000)⟩, ⟨467, true, (15001/100000)⟩, ⟨146, true, (38829/200000)⟩, ⟨478, true, (58157/500000)⟩, ⟨135, false, (865679/1000000)⟩, ⟨134, false, (691711/1000000)⟩, ⟨469, true, (67303/200000)⟩, ⟨349, true, (1579/4000)⟩, ⟨278, true, (86629/250000)⟩, ⟨128, true, (10679/31250)⟩, ⟨239, true, (324893/1000000)⟩, ⟨34, true, (69823/200000)⟩, ⟨24, true, (2771/8000)⟩, ⟨347, true, (205409/1000000)⟩, ⟨168, true, (2297/20000)⟩, ⟨178, true, (88631/500000)⟩, ⟨578, true, (25749/200000)⟩, ⟨47, true, (22829/200000)⟩, ⟨346, true, (1289/10000)⟩, ⟨69, true, (191293/1000000)⟩, ⟨268, true, (26011/250000)⟩, ⟨479, true, (96341/1000000)⟩, ⟨269, true, (138893/1000000)⟩, ⟨18, true, (122767/1000000)⟩, ⟨345, true, (134321/1000000)⟩, ⟨148, true, (44537/200000)⟩, ⟨248, true, (155647/1000000)⟩, ⟨689, true, (20967/62500)⟩, ⟨156, true, (41739/125000)⟩, ⟨389, true, (38281/100000)⟩, ⟨137, true, (41739/125000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (166587/500000)⟩, ⟨245, true, (76631/200000)⟩, ⟨56, true, (327931/1000000)⟩, ⟨25, true, (192243/500000)⟩, ⟨137, false, (577287/1000000)⟩, ⟨279, true, (27417/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 34, 36, 37, 41, 43, 47, 50, 51, 52, 53, 54, 57, 59, 60, 62, 71, 74, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [54, 9, 25, 83, 85, 76, 32], ⟨368, true, (99/800)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 25, 41, 36, 86, 77, 33], ⟨378, true, (101581/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 32, 27, 25, 38, 72, 71], ⟨456, true, (102027/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 64, 43, 14, 39, 73, 72], ⟨457, true, (61893/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 78, 25, 98, 19, 97], ⟨26, true, (63533/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 36, 79, 46, 51, 54], ⟨456, false, (102441/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 73, 39, 48, 100, 44, 99], ⟨27, true, (25679/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [46, 9, 80, 81, 83, 35, 13], ⟨468, true, (117647/1000000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (117647/1000000)⟩, ⟨27, true, (25679/125000)⟩, ⟨456, false, (102441/250000)⟩, ⟨26, true, (63533/500000)⟩, ⟨457, true, (61893/500000)⟩, ⟨456, true, (102027/500000)⟩, ⟨378, true, (101581/500000)⟩, ⟨368, true, (99/800)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [58, 69, 79, 6, 51, 34, 97], ⟨17, true, (12381/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 70, 80, 7, 22, 87], ⟨279, true, (137329/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 11, 34, 78, 2, 27, 40], ⟨678, true, (2361/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 29, 30, 78, 48, 11, 99], ⟨67, true, (8973/62500)⟩⟩, ⟨.polynomial 37, [5, 102, 92], ⟨25, true, (48929/125000)⟩⟩, ⟨.polynomial 39, [104, 1, 86], ⟨37, true, (10299/31250)⟩⟩, ⟨.polynomial 41, [34, 104, 10], ⟨45, true, (330931/1000000)⟩⟩, ⟨.polynomial 42, [105, 3, 80], ⟨56, true, (10299/31250)⟩⟩]
def state38 : List Endpoint := [⟨56, true, (10299/31250)⟩, ⟨45, true, (330931/1000000)⟩, ⟨37, true, (10299/31250)⟩, ⟨25, true, (48929/125000)⟩, ⟨67, true, (8973/62500)⟩, ⟨678, true, (2361/15625)⟩, ⟨279, true, (137329/1000000)⟩, ⟨17, true, (12381/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [99, 97, 13], ⟨245, true, (195027/500000)⟩⟩, ⟨.polynomial 46, [100, 96, 21], ⟨247, true, (33601/100000)⟩⟩, ⟨.polynomial 50, [92, 91, 20], ⟨137, true, (20957/62500)⟩⟩, ⟨.polynomial 51, [93, 18, 36], ⟨138, true, (829/2500)⟩⟩, ⟨.polynomial 52, [94, 92, 23], ⟨139, true, (96677/250000)⟩⟩, ⟨.polynomial 53, [19, 92, 82], ⟨389, true, (194581/500000)⟩⟩, ⟨.polynomial 54, [18, 90, 89], ⟨145, true, (154893/500000)⟩⟩, ⟨.polynomial 55, [91, 47, 24], ⟨149, true, (31437/100000)⟩⟩]
def state39 : List Endpoint := [⟨149, true, (31437/100000)⟩, ⟨145, true, (154893/500000)⟩, ⟨389, true, (194581/500000)⟩, ⟨139, true, (96677/250000)⟩, ⟨138, true, (829/2500)⟩, ⟨137, true, (20957/62500)⟩, ⟨247, true, (33601/100000)⟩, ⟨245, true, (195027/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 87, [28, 48, 86], ⟨469, true, (339351/1000000)⟩⟩, ⟨.polynomial 79, [92, 90, 27], ⟨156, true, (20957/62500)⟩⟩, ⟨.polynomial 80, [44, 27, 87], ⟨189, true, (395291/1000000)⟩⟩, ⟨.polynomial 56, [16, 89, 88], ⟨689, true, (21069/62500)⟩⟩, ⟨.polynomial 57, [113, 110, 41, 57, 80], ⟨234, true, (13133/100000)⟩⟩, ⟨.polynomial 58, [56, 9, 105, 104, 37], ⟨358, true, (1577/10000)⟩⟩, ⟨.polynomial 59, [44, 100, 15, 106, 76], ⟨48, true, (5167/25000)⟩⟩, ⟨.polynomial 60, [2, 101, 14, 107, 77], ⟨248, true, (158459/1000000)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (158459/1000000)⟩, ⟨48, true, (5167/25000)⟩, ⟨358, true, (1577/10000)⟩, ⟨234, true, (13133/100000)⟩, ⟨689, true, (21069/62500)⟩, ⟨189, true, (395291/1000000)⟩, ⟨156, true, (20957/62500)⟩, ⟨469, true, (339351/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨248, true, (158459/1000000)⟩, ⟨48, true, (5167/25000)⟩, ⟨358, true, (1577/10000)⟩, ⟨234, true, (13133/100000)⟩, ⟨689, true, (21069/62500)⟩, ⟨189, true, (395291/1000000)⟩, ⟨156, true, (20957/62500)⟩, ⟨469, true, (339351/1000000)⟩, ⟨149, true, (31437/100000)⟩, ⟨145, true, (154893/500000)⟩, ⟨389, true, (194581/500000)⟩, ⟨139, true, (96677/250000)⟩, ⟨137, true, (20957/62500)⟩, ⟨247, true, (33601/100000)⟩, ⟨245, true, (195027/500000)⟩, ⟨56, true, (10299/31250)⟩, ⟨37, true, (10299/31250)⟩, ⟨25, true, (48929/125000)⟩, ⟨678, true, (2361/15625)⟩, ⟨279, true, (137329/1000000)⟩, ⟨17, true, (12381/125000)⟩, ⟨27, true, (25679/125000)⟩, ⟨456, false, (102441/250000)⟩, ⟨26, true, (63533/500000)⟩, ⟨457, true, (61893/500000)⟩, ⟨456, true, (102027/500000)⟩, ⟨368, true, (99/800)⟩, ⟨179, true, (125029/1000000)⟩, ⟨467, true, (15001/100000)⟩, ⟨135, false, (865679/1000000)⟩, ⟨349, true, (1579/4000)⟩, ⟨128, true, (10679/31250)⟩, ⟨347, true, (205409/1000000)⟩, ⟨47, true, (22829/200000)⟩, ⟨69, true, (191293/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33, 36, 39, 42, 44, 48, 52, 54, 66, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 5, [72, 65, 71, 9, 41], ⟨148, true, (11157/50000)⟩⟩, ⟨.polynomial 61, [72, 65, 31, 66, 42], ⟨489, true, (148237/1000000)⟩⟩, ⟨.polynomial 63, [72, 67, 4, 11, 44], ⟨345, true, (67551/500000)⟩⟩, ⟨.polynomial 64, [5, 67, 38, 68, 44], ⟨589, true, (3653/25000)⟩⟩, ⟨.polynomial 7, [92, 12, 88, 83, 52], ⟨14, true, (124179/1000000)⟩⟩, ⟨.polynomial 81, [93, 10, 89, 36, 53], ⟨18, true, (61941/500000)⟩⟩, ⟨.polynomial 88, [84, 65, 82, 13, 28], ⟨269, true, (7017/50000)⟩⟩, ⟨.polynomial 65, [84, 63, 26, 5, 54], ⟨479, true, (48431/500000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (48431/500000)⟩, ⟨269, true, (7017/50000)⟩, ⟨18, true, (61941/500000)⟩, ⟨14, true, (124179/1000000)⟩, ⟨589, true, (3653/25000)⟩, ⟨345, true, (67551/500000)⟩, ⟨489, true, (148237/1000000)⟩, ⟨148, true, (11157/50000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [8, 42, 6, 31, 85, 91, 55], ⟨46, true, (129709/1000000)⟩⟩, ⟨.polynomial 66, [74, 25, 11, 42, 80, 94, 50], ⟨78, true, (187253/1000000)⟩⟩, ⟨.polynomial 14, [14, 24, 6, 88, 69, 10, 59], ⟨568, true, (5399/25000)⟩⟩, ⟨.polynomial 67, [81, 34, 50, 93, 49, 87, 64], ⟨126, true, (123551/1000000)⟩⟩, ⟨.polynomial 68, [77, 94, 14, 90, 83, 88, 53], ⟨268, true, (104457/1000000)⟩⟩, ⟨.polynomial 69, [28, 24, 72, 51, 53, 82, 42], ⟨69, true, (38909/200000)⟩⟩, ⟨.polynomial 70, [14, 81, 12, 96, 91, 40, 61], ⟨346, true, (5221/40000)⟩⟩, ⟨.polynomial 71, [102, 78, 54, 47, 53, 39, 44], ⟨47, true, (115667/1000000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (115667/1000000)⟩, ⟨346, true, (5221/40000)⟩, ⟨69, true, (38909/200000)⟩, ⟨268, true, (104457/1000000)⟩, ⟨126, true, (123551/1000000)⟩, ⟨568, true, (5399/25000)⟩, ⟨78, true, (187253/1000000)⟩, ⟨46, true, (129709/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 72, [16, 74, 14, 91, 89, 40, 65], ⟨578, true, (65277/500000)⟩⟩, ⟨.polynomial 73, [82, 29, 19, 80, 88, 79, 58], ⟨178, true, (178101/1000000)⟩⟩, ⟨.polynomial 22, [88, 101, 57, 44, 56, 7, 71], ⟨168, true, (115537/1000000)⟩⟩, ⟨.polynomial 74, [22, 75, 32, 29, 100, 17, 66], ⟨347, true, (52577/250000)⟩⟩, ⟨.polynomial 75, [43, 11, 98], ⟨24, true, (13991/40000)⟩⟩, ⟨.polynomial 83, [107, 12, 6], ⟨34, true, (176617/500000)⟩⟩, ⟨.polynomial 27, [104, 15, 89], ⟨239, true, (16317/50000)⟩⟩, ⟨.polynomial 76, [11, 10, 4], ⟨128, true, (68709/200000)⟩⟩]
def state43 : List Endpoint := [⟨128, true, (68709/200000)⟩, ⟨239, true, (16317/50000)⟩, ⟨34, true, (176617/500000)⟩, ⟨24, true, (13991/40000)⟩, ⟨347, true, (52577/250000)⟩, ⟨168, true, (115537/1000000)⟩, ⟨178, true, (178101/1000000)⟩, ⟨578, true, (65277/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 84, [98, 11, 42], ⟨278, true, (348561/1000000)⟩⟩, ⟨.polynomial 30, [5, 91, 17], ⟨349, true, (40017/100000)⟩⟩, ⟨.polynomial 85, [54, 18, 83], ⟨469, true, (10621/31250)⟩⟩, ⟨.polynomial 77, [9, 54, 83], ⟨189, true, (39613/100000)⟩⟩, ⟨.polynomial 34, [37], ⟨134, false, (345107/500000)⟩⟩, ⟨.polynomial 35, [26], ⟨135, false, (432449/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [85, 105, 115, 51, 31, 30, 95], ⟨478, true, (14643/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 18, 114, 54, 26, 110, 30], ⟨146, true, (194537/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (194537/1000000)⟩, ⟨478, true, (14643/125000)⟩, ⟨135, false, (432449/500000)⟩, ⟨134, false, (345107/500000)⟩, ⟨189, true, (39613/100000)⟩, ⟨469, true, (10621/31250)⟩, ⟨349, true, (40017/100000)⟩, ⟨278, true, (348561/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 19, 115, 55, 16, 45, 1], ⟨467, true, (30319/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 69, 48, 119, 117, 44, 94], ⟨169, true, (50859/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [86, 60, 117, 120, 54, 46, 16], ⟨167, true, (29999/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [86, 18, 25, 120, 119, 96, 7], ⟨179, true, (125163/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [86, 61, 112, 114, 124, 31, 75], ⟨16, true, (49619/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 10, 30, 115, 117, 108, 47], ⟨368, true, (15553/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 30, 57, 51, 118, 109, 48], ⟨378, true, (41307/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [86, 43, 32, 26, 53, 104, 103], ⟨456, true, (12953/62500)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (12953/62500)⟩, ⟨378, true, (41307/200000)⟩, ⟨368, true, (15553/125000)⟩, ⟨16, true, (49619/500000)⟩, ⟨179, true, (125163/1000000)⟩, ⟨167, true, (29999/200000)⟩, ⟨169, true, (50859/250000)⟩, ⟨467, true, (30319/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨456, true, (12953/62500)⟩, ⟨378, true, (41307/200000)⟩, ⟨368, true, (15553/125000)⟩, ⟨16, true, (49619/500000)⟩, ⟨179, true, (125163/1000000)⟩, ⟨167, true, (29999/200000)⟩, ⟨169, true, (50859/250000)⟩, ⟨467, true, (30319/200000)⟩, ⟨146, true, (194537/1000000)⟩, ⟨135, false, (432449/500000)⟩, ⟨134, false, (345107/500000)⟩, ⟨349, true, (40017/100000)⟩, ⟨278, true, (348561/1000000)⟩, ⟨128, true, (68709/200000)⟩, ⟨239, true, (16317/50000)⟩, ⟨34, true, (176617/500000)⟩, ⟨24, true, (13991/40000)⟩, ⟨347, true, (52577/250000)⟩, ⟨168, true, (115537/1000000)⟩, ⟨178, true, (178101/1000000)⟩, ⟨578, true, (65277/500000)⟩, ⟨47, true, (115667/1000000)⟩, ⟨346, true, (5221/40000)⟩, ⟨69, true, (38909/200000)⟩, ⟨479, true, (48431/500000)⟩, ⟨18, true, (61941/500000)⟩, ⟨345, true, (67551/500000)⟩, ⟨489, true, (148237/1000000)⟩, ⟨148, true, (11157/50000)⟩, ⟨248, true, (158459/1000000)⟩, ⟨689, true, (21069/62500)⟩, ⟨156, true, (20957/62500)⟩, ⟨137, true, (20957/62500)⟩, ⟨245, true, (195027/500000)⟩, ⟨56, true, (10299/31250)⟩, ⟨25, true, (48929/125000)⟩, ⟨279, true, (137329/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 34, 37, 38, 39, 40, 44, 46, 52, 54, 55, 57, 59, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 58, 36, 12, 33, 67, 66], ⟨457, true, (62259/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 9, 72, 23, 92, 17, 91], ⟨26, true, (63799/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 33, 73, 40, 45, 48], ⟨456, false, (204589/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 67, 35, 42, 94, 38, 93], ⟨27, true, (104349/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [52, 10, 73, 75, 77, 32, 31], ⟨468, true, (23597/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [52, 63, 73, 6, 45, 30, 91], ⟨17, true, (49599/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [53, 64, 74, 7, 20, 81], ⟨279, true, (34381/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [52, 11, 31, 72, 2, 25, 37], ⟨678, true, (151869/1000000)⟩⟩]
def state46 : List Endpoint := [⟨678, true, (151869/1000000)⟩, ⟨279, true, (34381/250000)⟩, ⟨17, true, (49599/500000)⟩, ⟨468, true, (23597/200000)⟩, ⟨27, true, (104349/500000)⟩, ⟨456, false, (204589/500000)⟩, ⟨26, true, (63799/500000)⟩, ⟨457, true, (62259/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [52, 27, 28, 72, 42, 11, 93], ⟨67, true, (18021/125000)⟩⟩, ⟨.polynomial 37, [5, 96, 86], ⟨25, true, (197349/500000)⟩⟩, ⟨.polynomial 39, [98, 1, 80], ⟨37, true, (41271/125000)⟩⟩, ⟨.polynomial 41, [32, 98, 10], ⟨45, true, (66637/200000)⟩⟩, ⟨.polynomial 42, [99, 3, 74], ⟨56, true, (41271/125000)⟩⟩, ⟨.polynomial 45, [93, 91, 13], ⟨245, true, (12289/31250)⟩⟩, ⟨.polynomial 46, [94, 90, 21], ⟨247, true, (67519/200000)⟩⟩, ⟨.polynomial 50, [86, 85, 20], ⟨137, true, (67199/200000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (67199/200000)⟩, ⟨247, true, (67519/200000)⟩, ⟨245, true, (12289/31250)⟩, ⟨56, true, (41271/125000)⟩, ⟨45, true, (66637/200000)⟩, ⟨37, true, (41271/125000)⟩, ⟨25, true, (197349/500000)⟩, ⟨67, true, (18021/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 51, [87, 18, 34], ⟨138, true, (332961/1000000)⟩⟩, ⟨.polynomial 52, [88, 86, 23], ⟨139, true, (97359/250000)⟩⟩, ⟨.polynomial 53, [19, 86, 76], ⟨389, true, (78507/200000)⟩⟩, ⟨.polynomial 54, [18, 84, 83], ⟨145, true, (155259/500000)⟩⟩, ⟨.polynomial 55, [85, 44, 24], ⟨149, true, (12601/40000)⟩⟩, ⟨.polynomial 87, [28, 45, 80], ⟨469, true, (341457/1000000)⟩⟩, ⟨.polynomial 79, [86, 84, 27], ⟨156, true, (67199/200000)⟩⟩, ⟨.polynomial 80, [42, 27, 81], ⟨189, true, (49533/125000)⟩⟩]
def state48 : List Endpoint := [⟨189, true, (49533/125000)⟩, ⟨156, true, (67199/200000)⟩, ⟨469, true, (341457/1000000)⟩, ⟨149, true, (12601/40000)⟩, ⟨145, true, (155259/500000)⟩, ⟨389, true, (78507/200000)⟩, ⟨139, true, (97359/250000)⟩, ⟨138, true, (332961/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 56, [16, 83, 82], ⟨689, true, (337869/1000000)⟩⟩, ⟨.polynomial 57, [107, 104, 39, 54, 74], ⟨234, true, (66317/500000)⟩⟩, ⟨.polynomial 58, [52, 9, 99, 98, 36], ⟨358, true, (158683/1000000)⟩⟩, ⟨.polynomial 59, [42, 94, 15, 100, 70], ⟨48, true, (208617/1000000)⟩⟩, ⟨.polynomial 60, [2, 95, 14, 101, 71], ⟨248, true, (79913/500000)⟩⟩, ⟨.polynomial 5, [103, 96, 102, 9, 72], ⟨148, true, (111681/500000)⟩⟩, ⟨.polynomial 61, [103, 96, 41, 97, 73], ⟨489, true, (29977/200000)⟩⟩, ⟨.polynomial 63, [103, 98, 4, 11, 75], ⟨345, true, (135603/1000000)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (135603/1000000)⟩, ⟨489, true, (29977/200000)⟩, ⟨148, true, (111681/500000)⟩, ⟨248, true, (79913/500000)⟩, ⟨48, true, (208617/1000000)⟩, ⟨358, true, (158683/1000000)⟩, ⟨234, true, (66317/500000)⟩, ⟨689, true, (337869/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨345, true, (135603/1000000)⟩, ⟨489, true, (29977/200000)⟩, ⟨148, true, (111681/500000)⟩, ⟨248, true, (79913/500000)⟩, ⟨48, true, (208617/1000000)⟩, ⟨358, true, (158683/1000000)⟩, ⟨234, true, (66317/500000)⟩, ⟨689, true, (337869/1000000)⟩, ⟨189, true, (49533/125000)⟩, ⟨156, true, (67199/200000)⟩, ⟨469, true, (341457/1000000)⟩, ⟨149, true, (12601/40000)⟩, ⟨145, true, (155259/500000)⟩, ⟨389, true, (78507/200000)⟩, ⟨139, true, (97359/250000)⟩, ⟨137, true, (67199/200000)⟩, ⟨247, true, (67519/200000)⟩, ⟨245, true, (12289/31250)⟩, ⟨56, true, (41271/125000)⟩, ⟨37, true, (41271/125000)⟩, ⟨25, true, (197349/500000)⟩, ⟨678, true, (151869/1000000)⟩, ⟨279, true, (34381/250000)⟩, ⟨17, true, (49599/500000)⟩, ⟨27, true, (104349/500000)⟩, ⟨456, false, (204589/500000)⟩, ⟨26, true, (63799/500000)⟩, ⟨457, true, (62259/500000)⟩, ⟨456, true, (12953/62500)⟩, ⟨368, true, (15553/125000)⟩, ⟨179, true, (125163/1000000)⟩, ⟨467, true, (30319/200000)⟩, ⟨135, false, (432449/500000)⟩, ⟨128, true, (68709/200000)⟩, ⟨347, true, (52577/250000)⟩, ⟨47, true, (115667/1000000)⟩, ⟨69, true, (38909/200000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 34, 36, 39, 41, 45, 49, 53, 55, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [5, 66, 37, 67, 43], ⟨589, true, (146419/1000000)⟩⟩, ⟨.polynomial 7, [91, 12, 87, 82, 51], ⟨14, true, (124289/1000000)⟩⟩, ⟨.polynomial 81, [92, 10, 88, 35, 52], ⟨18, true, (124351/1000000)⟩⟩, ⟨.polynomial 88, [83, 64, 81, 13, 28], ⟨269, true, (7051/50000)⟩⟩, ⟨.polynomial 65, [83, 62, 26, 5, 53], ⟨479, true, (97153/1000000)⟩⟩, ⟨.polynomial 82, [8, 41, 6, 31, 84, 90, 54], ⟨46, true, (130931/1000000)⟩⟩, ⟨.polynomial 66, [73, 25, 11, 41, 79, 93, 49], ⟨78, true, (188591/1000000)⟩⟩, ⟨.polynomial 14, [14, 24, 6, 87, 68, 10, 58], ⟨568, true, (108999/500000)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (108999/500000)⟩, ⟨78, true, (188591/1000000)⟩, ⟨46, true, (130931/1000000)⟩, ⟨479, true, (97153/1000000)⟩, ⟨269, true, (7051/50000)⟩, ⟨18, true, (124351/1000000)⟩, ⟨14, true, (124289/1000000)⟩, ⟨589, true, (146419/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 67, [80, 34, 49, 92, 48, 86, 63], ⟨126, true, (30993/250000)⟩⟩, ⟨.polynomial 68, [76, 93, 14, 89, 82, 87, 52], ⟨268, true, (26189/250000)⟩⟩, ⟨.polynomial 69, [28, 24, 71, 50, 52, 81, 42], ⟨69, true, (196031/1000000)⟩⟩, ⟨.polynomial 70, [14, 80, 12, 95, 90, 40, 60], ⟨346, true, (131379/1000000)⟩⟩, ⟨.polynomial 71, [101, 77, 53, 46, 52, 39, 44], ⟨47, true, (29119/250000)⟩⟩, ⟨.polynomial 72, [16, 73, 14, 90, 88, 40, 64], ⟨578, true, (131453/1000000)⟩⟩, ⟨.polynomial 73, [81, 29, 19, 79, 87, 78, 57], ⟨178, true, (11163/62500)⟩⟩, ⟨.polynomial 22, [87, 100, 56, 44, 55, 7, 70], ⟨168, true, (3621/31250)⟩⟩]
def state51 : List Endpoint := [⟨168, true, (3621/31250)⟩, ⟨178, true, (11163/62500)⟩, ⟨578, true, (131453/1000000)⟩, ⟨47, true, (29119/250000)⟩, ⟨346, true, (131379/1000000)⟩, ⟨69, true, (196031/1000000)⟩, ⟨268, true, (26189/250000)⟩, ⟨126, true, (30993/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [22, 74, 32, 29, 99, 17, 65], ⟨347, true, (106487/500000)⟩⟩, ⟨.polynomial 75, [43, 11, 97], ⟨24, true, (351529/1000000)⟩⟩, ⟨.polynomial 83, [106, 12, 6], ⟨34, true, (35531/100000)⟩⟩, ⟨.polynomial 27, [103, 15, 88], ⟨239, true, (16351/50000)⟩⟩, ⟨.polynomial 76, [11, 10, 4], ⟨128, true, (1723/5000)⟩⟩, ⟨.polynomial 84, [97, 11, 42], ⟨278, true, (2797/8000)⟩⟩, ⟨.polynomial 30, [5, 90, 17], ⟨349, true, (403127/1000000)⟩⟩, ⟨.polynomial 85, [54, 18, 82], ⟨469, true, (85437/250000)⟩⟩]
def state52 : List Endpoint := [⟨469, true, (85437/250000)⟩, ⟨349, true, (403127/1000000)⟩, ⟨278, true, (2797/8000)⟩, ⟨128, true, (1723/5000)⟩, ⟨239, true, (16351/50000)⟩, ⟨34, true, (35531/100000)⟩, ⟨24, true, (351529/1000000)⟩, ⟨347, true, (106487/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 77, [9, 54, 82], ⟨189, true, (396771/1000000)⟩⟩, ⟨.polynomial 34, [37], ⟨134, false, (344741/500000)⟩⟩, ⟨.polynomial 35, [26], ⟨135, false, (864397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [84, 104, 114, 51, 31, 30, 94], ⟨478, true, (11759/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 18, 113, 54, 26, 109, 30], ⟨146, true, (38949/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 19, 114, 55, 16, 45, 1], ⟨467, true, (3049/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 68, 48, 118, 116, 44, 93], ⟨169, true, (25583/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 60, 116, 119, 54, 46, 16], ⟨167, true, (150289/1000000)⟩⟩]
def state53 : List Endpoint := [⟨167, true, (150289/1000000)⟩, ⟨169, true, (25583/125000)⟩, ⟨467, true, (3049/20000)⟩, ⟨146, true, (38949/200000)⟩, ⟨478, true, (11759/100000)⟩, ⟨135, false, (864397/1000000)⟩, ⟨134, false, (344741/500000)⟩, ⟨189, true, (396771/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 18, 25, 119, 118, 95, 7], ⟨179, true, (125231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [85, 61, 111, 113, 123, 31, 74], ⟨16, true, (99253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [85, 10, 30, 114, 116, 107, 47], ⟨368, true, (62391/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [86, 30, 57, 51, 117, 108, 48], ⟨378, true, (20837/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [85, 43, 32, 26, 53, 103, 102], ⟨456, true, (104369/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [86, 95, 59, 15, 54, 104, 103], ⟨457, true, (124857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 9, 109, 26, 129, 20, 128], ⟨26, true, (127871/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 48, 110, 77, 82, 85], ⟨456, false, (102217/250000)⟩⟩]
def state54 : List Endpoint := [⟨456, false, (102217/250000)⟩, ⟨26, true, (127871/1000000)⟩, ⟨457, true, (124857/1000000)⟩, ⟨456, true, (104369/500000)⟩, ⟨378, true, (20837/100000)⟩, ⟨368, true, (62391/500000)⟩, ⟨16, true, (99253/1000000)⟩, ⟨179, true, (125231/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨456, false, (102217/250000)⟩, ⟨26, true, (127871/1000000)⟩, ⟨457, true, (124857/1000000)⟩, ⟨456, true, (104369/500000)⟩, ⟨378, true, (20837/100000)⟩, ⟨368, true, (62391/500000)⟩, ⟨16, true, (99253/1000000)⟩, ⟨179, true, (125231/1000000)⟩, ⟨167, true, (150289/1000000)⟩, ⟨169, true, (25583/125000)⟩, ⟨467, true, (3049/20000)⟩, ⟨135, false, (864397/1000000)⟩, ⟨134, false, (344741/500000)⟩, ⟨349, true, (403127/1000000)⟩, ⟨128, true, (1723/5000)⟩, ⟨239, true, (16351/50000)⟩, ⟨34, true, (35531/100000)⟩, ⟨347, true, (106487/500000)⟩, ⟨168, true, (3621/31250)⟩, ⟨178, true, (11163/62500)⟩, ⟨578, true, (131453/1000000)⟩, ⟨47, true, (29119/250000)⟩, ⟨69, true, (196031/1000000)⟩, ⟨479, true, (97153/1000000)⟩, ⟨18, true, (124351/1000000)⟩, ⟨345, true, (135603/1000000)⟩, ⟨489, true, (29977/200000)⟩, ⟨148, true, (111681/500000)⟩, ⟨248, true, (79913/500000)⟩, ⟨689, true, (337869/1000000)⟩, ⟨137, true, (67199/200000)⟩, ⟨56, true, (41271/125000)⟩, ⟨25, true, (197349/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 19, 20, 21, 23, 24, 25, 26, 27, 29, 35, 37, 40, 41, 42, 43, 47, 55, 58, 60, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 59, 30, 35, 86, 32, 85], ⟨27, true, (210271/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [45, 10, 65, 67, 69, 28, 27], ⟨468, true, (118237/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [45, 55, 65, 6, 38, 26, 83], ⟨17, true, (49631/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [46, 56, 66, 7, 18, 73], ⟨279, true, (27523/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [45, 11, 27, 64, 2, 22, 33], ⟨678, true, (30451/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 24, 25, 64, 36, 11, 85], ⟨67, true, (2257/15625)⟩⟩, ⟨.polynomial 37, [5, 88, 78], ⟨25, true, (396271/1000000)⟩⟩, ⟨.polynomial 39, [90, 1, 72], ⟨37, true, (20653/62500)⟩⟩]
def state55 : List Endpoint := [⟨37, true, (20653/62500)⟩, ⟨25, true, (396271/1000000)⟩, ⟨67, true, (2257/15625)⟩, ⟨678, true, (30451/200000)⟩, ⟨279, true, (27523/200000)⟩, ⟨17, true, (49631/500000)⟩, ⟨468, true, (118237/1000000)⟩, ⟨27, true, (210271/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 41, [29, 90, 10], ⟨45, true, (334333/1000000)⟩⟩, ⟨.polynomial 42, [91, 3, 66], ⟨56, true, (20653/62500)⟩⟩, ⟨.polynomial 45, [85, 83, 13], ⟨245, true, (197369/500000)⟩⟩, ⟨.polynomial 46, [86, 82, 21], ⟨247, true, (6769/20000)⟩⟩, ⟨.polynomial 50, [78, 77, 20], ⟨137, true, (336289/1000000)⟩⟩, ⟨.polynomial 51, [79, 18, 31], ⟨138, true, (166827/500000)⟩⟩, ⟨.polynomial 52, [80, 78, 23], ⟨139, true, (48833/125000)⟩⟩, ⟨.polynomial 53, [19, 78, 68], ⟨389, true, (39437/100000)⟩⟩]
def state56 : List Endpoint := [⟨389, true, (39437/100000)⟩, ⟨139, true, (48833/125000)⟩, ⟨138, true, (166827/500000)⟩, ⟨137, true, (336289/1000000)⟩, ⟨247, true, (6769/20000)⟩, ⟨245, true, (197369/500000)⟩, ⟨56, true, (20653/62500)⟩, ⟨45, true, (334333/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [18, 76, 75], ⟨145, true, (310857/1000000)⟩⟩, ⟨.polynomial 55, [77, 40, 24], ⟨149, true, (39423/125000)⟩⟩, ⟨.polynomial 87, [28, 41, 72], ⟨469, true, (342603/1000000)⟩⟩, ⟨.polynomial 79, [78, 76, 27], ⟨156, true, (336289/1000000)⟩⟩, ⟨.polynomial 80, [39, 27, 73], ⟨189, true, (396839/1000000)⟩⟩, ⟨.polynomial 56, [16, 75, 74], ⟨689, true, (67651/200000)⟩⟩, ⟨.polynomial 57, [99, 96, 37, 50, 67], ⟨234, true, (133267/1000000)⟩⟩, ⟨.polynomial 58, [48, 9, 91, 90, 35], ⟨358, true, (15923/100000)⟩⟩]
def state57 : List Endpoint := [⟨358, true, (15923/100000)⟩, ⟨234, true, (133267/1000000)⟩, ⟨689, true, (67651/200000)⟩, ⟨189, true, (396839/1000000)⟩, ⟨156, true, (336289/1000000)⟩, ⟨469, true, (342603/1000000)⟩, ⟨149, true, (39423/125000)⟩, ⟨145, true, (310857/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [40, 86, 15, 92, 63], ⟨48, true, (209597/1000000)⟩⟩, ⟨.polynomial 60, [2, 87, 14, 93, 64], ⟨248, true, (20059/125000)⟩⟩, ⟨.polynomial 5, [95, 88, 94, 9, 65], ⟨148, true, (44693/200000)⟩⟩, ⟨.polynomial 61, [95, 88, 40, 89, 66], ⟨489, true, (150783/1000000)⟩⟩, ⟨.polynomial 63, [95, 90, 4, 11, 68], ⟨345, true, (13587/100000)⟩⟩, ⟨.polynomial 64, [5, 90, 62, 91, 68], ⟨589, true, (29317/200000)⟩⟩, ⟨.polynomial 7, [115, 12, 111, 106, 76], ⟨14, true, (2487/20000)⟩⟩, ⟨.polynomial 81, [116, 10, 112, 45, 77], ⟨18, true, (997/8000)⟩⟩]
def state58 : List Endpoint := [⟨18, true, (997/8000)⟩, ⟨14, true, (2487/20000)⟩, ⟨589, true, (29317/200000)⟩, ⟨345, true, (13587/100000)⟩, ⟨489, true, (150783/1000000)⟩, ⟨148, true, (44693/200000)⟩, ⟨248, true, (20059/125000)⟩, ⟨48, true, (209597/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 88, [107, 88, 105, 13, 32], ⟨269, true, (35347/250000)⟩⟩, ⟨.polynomial 65, [107, 86, 29, 5, 78], ⟨479, true, (9731/100000)⟩⟩, ⟨.polynomial 82, [8, 56, 6, 35, 108, 114, 79], ⟨46, true, (32881/250000)⟩⟩, ⟨.polynomial 66, [97, 27, 11, 56, 103, 117, 74], ⟨78, true, (23663/125000)⟩⟩, ⟨.polynomial 14, [14, 25, 6, 111, 92, 10, 83], ⟨568, true, (21897/100000)⟩⟩, ⟨.polynomial 68, [99, 116, 13, 112, 105, 110, 76], ⟨268, true, (52461/500000)⟩⟩, ⟨.polynomial 69, [28, 23, 94, 74, 76, 104, 49], ⟨69, true, (9837/50000)⟩⟩, ⟨.polynomial 70, [13, 103, 11, 118, 113, 44, 84], ⟨346, true, (65913/500000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (65913/500000)⟩, ⟨69, true, (9837/50000)⟩, ⟨268, true, (52461/500000)⟩, ⟨568, true, (21897/100000)⟩, ⟨78, true, (23663/125000)⟩, ⟨46, true, (32881/250000)⟩, ⟨479, true, (9731/100000)⟩, ⟨269, true, (35347/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨346, true, (65913/500000)⟩, ⟨69, true, (9837/50000)⟩, ⟨268, true, (52461/500000)⟩, ⟨568, true, (21897/100000)⟩, ⟨78, true, (23663/125000)⟩, ⟨46, true, (32881/250000)⟩, ⟨479, true, (9731/100000)⟩, ⟨269, true, (35347/250000)⟩, ⟨18, true, (997/8000)⟩, ⟨14, true, (2487/20000)⟩, ⟨345, true, (13587/100000)⟩, ⟨489, true, (150783/1000000)⟩, ⟨148, true, (44693/200000)⟩, ⟨248, true, (20059/125000)⟩, ⟨48, true, (209597/1000000)⟩, ⟨358, true, (15923/100000)⟩, ⟨234, true, (133267/1000000)⟩, ⟨689, true, (67651/200000)⟩, ⟨156, true, (336289/1000000)⟩, ⟨145, true, (310857/1000000)⟩, ⟨389, true, (39437/100000)⟩, ⟨139, true, (48833/125000)⟩, ⟨137, true, (336289/1000000)⟩, ⟨247, true, (6769/20000)⟩, ⟨245, true, (197369/500000)⟩, ⟨56, true, (20653/62500)⟩, ⟨25, true, (396271/1000000)⟩, ⟨678, true, (30451/200000)⟩, ⟨279, true, (27523/200000)⟩, ⟨17, true, (49631/500000)⟩, ⟨27, true, (210271/1000000)⟩, ⟨26, true, (127871/1000000)⟩, ⟨457, true, (124857/1000000)⟩, ⟨368, true, (62391/500000)⟩, ⟨179, true, (125231/1000000)⟩, ⟨467, true, (3049/20000)⟩, ⟨135, false, (864397/1000000)⟩, ⟨347, true, (106487/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 27, 28, 29, 30, 33, 35, 36, 37, 39, 41, 42, 45, 47, 50, 51, 57, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 71, [88, 64, 42, 37, 41, 32, 36], ⟨47, true, (116919/1000000)⟩⟩, ⟨.polynomial 72, [14, 60, 12, 77, 75, 33, 52], ⟨578, true, (65943/500000)⟩⟩, ⟨.polynomial 73, [68, 24, 17, 66, 74, 65, 45], ⟨178, true, (178863/1000000)⟩⟩, ⟨.polynomial 22, [74, 87, 45, 36, 44, 6, 57], ⟨168, true, (29009/250000)⟩⟩, ⟨.polynomial 74, [20, 61, 27, 24, 86, 15, 53], ⟨347, true, (107209/500000)⟩⟩, ⟨.polynomial 75, [36, 10, 84], ⟨24, true, (70479/200000)⟩⟩, ⟨.polynomial 83, [93, 11, 6], ⟨34, true, (7127/20000)⟩⟩, ⟨.polynomial 27, [90, 14, 75], ⟨239, true, (81847/250000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (81847/250000)⟩, ⟨34, true, (7127/20000)⟩, ⟨24, true, (70479/200000)⟩, ⟨347, true, (107209/500000)⟩, ⟨168, true, (29009/250000)⟩, ⟨178, true, (178863/1000000)⟩, ⟨578, true, (65943/500000)⟩, ⟨47, true, (116919/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 84, [83, 10, 35], ⟨278, true, (350177/1000000)⟩⟩, ⟨.polynomial 30, [4, 76, 15], ⟨349, true, (50591/125000)⟩⟩, ⟨.polynomial 85, [45, 16, 68], ⟨469, true, (8569/25000)⟩⟩, ⟨.polynomial 77, [8, 45, 68], ⟨189, true, (198547/500000)⟩⟩, ⟨.polynomial 34, [31], ⟨134, false, (689143/1000000)⟩⟩, ⟨.polynomial 35, [23], ⟨135, false, (86413/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [70, 90, 100, 44, 28, 27, 80], ⟨478, true, (117809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 17, 99, 46, 24, 95, 27], ⟨146, true, (194853/1000000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (194853/1000000)⟩, ⟨478, true, (117809/1000000)⟩, ⟨135, false, (86413/100000)⟩, ⟨134, false, (689143/1000000)⟩, ⟨189, true, (198547/500000)⟩, ⟨469, true, (8569/25000)⟩, ⟨349, true, (50591/125000)⟩, ⟨278, true, (350177/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 18, 100, 47, 15, 39, 1], ⟨467, true, (15291/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 56, 42, 104, 102, 38, 79], ⟨169, true, (102611/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 51, 102, 105, 47, 40, 15], ⟨167, true, (150421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 17, 23, 105, 104, 81, 7], ⟨179, true, (25053/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 9, 27, 99, 101, 92, 40], ⟨368, true, (7811/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 27, 49, 44, 102, 93, 41], ⟨378, true, (209371/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [71, 39, 29, 24, 46, 88, 87], ⟨456, true, (104723/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [72, 80, 51, 14, 47, 89, 88], ⟨457, true, (25003/200000)⟩⟩]
def state62 : List Endpoint := [⟨457, true, (25003/200000)⟩, ⟨456, true, (104723/500000)⟩, ⟨378, true, (209371/1000000)⟩, ⟨368, true, (7811/62500)⟩, ⟨179, true, (25053/200000)⟩, ⟨167, true, (150421/1000000)⟩, ⟨169, true, (102611/500000)⟩, ⟨467, true, (15291/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨457, true, (25003/200000)⟩, ⟨456, true, (104723/500000)⟩, ⟨378, true, (209371/1000000)⟩, ⟨368, true, (7811/62500)⟩, ⟨179, true, (25053/200000)⟩, ⟨167, true, (150421/1000000)⟩, ⟨169, true, (102611/500000)⟩, ⟨467, true, (15291/100000)⟩, ⟨146, true, (194853/1000000)⟩, ⟨135, false, (86413/100000)⟩, ⟨134, false, (689143/1000000)⟩, ⟨349, true, (50591/125000)⟩, ⟨239, true, (81847/250000)⟩, ⟨34, true, (7127/20000)⟩, ⟨24, true, (70479/200000)⟩, ⟨347, true, (107209/500000)⟩, ⟨168, true, (29009/250000)⟩, ⟨47, true, (116919/1000000)⟩, ⟨346, true, (65913/500000)⟩, ⟨69, true, (9837/50000)⟩, ⟨479, true, (9731/100000)⟩, ⟨18, true, (997/8000)⟩, ⟨345, true, (13587/100000)⟩, ⟨489, true, (150783/1000000)⟩, ⟨148, true, (44693/200000)⟩, ⟨248, true, (20059/125000)⟩, ⟨689, true, (67651/200000)⟩, ⟨156, true, (336289/1000000)⟩, ⟨137, true, (336289/1000000)⟩, ⟨25, true, (396271/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (138875499/251000000)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 19, 20, 23, 24, 25, 30, 32, 34, 35, 36, 37, 41, 42, 46, 50, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 8, 60, 18, 80, 14, 79], ⟨26, true, (25601/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 28, 61, 32, 36, 39], ⟨456, false, (16349/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 55, 30, 34, 82, 31, 81], ⟨27, true, (105511/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [43, 9, 61, 63, 65, 27, 26], ⟨468, true, (29593/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [43, 52, 61, 6, 37, 25, 79], ⟨17, true, (99299/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 53, 62, 7, 17, 69], ⟨279, true, (27533/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [43, 10, 26, 60, 2, 22, 32], ⟨678, true, (152449/1000000)⟩⟩, ⟨.polynomial 37, [4, 83, 73], ⟨25, true, (198511/500000)⟩⟩]
def state63 : List Endpoint := [⟨25, true, (198511/500000)⟩, ⟨678, true, (152449/1000000)⟩, ⟨279, true, (27533/200000)⟩, ⟨17, true, (99299/1000000)⟩, ⟨468, true, (29593/250000)⟩, ⟨27, true, (105511/500000)⟩, ⟨456, false, (16349/40000)⟩, ⟨26, true, (25601/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 41, [25, 84, 8], ⟨45, true, (167467/500000)⟩⟩, ⟨.polynomial 45, [78, 76, 10], ⟨245, true, (197723/500000)⟩⟩, ⟨.polynomial 46, [79, 75, 17], ⟨247, true, (33891/100000)⟩⟩, ⟨.polynomial 50, [71, 70, 16], ⟨137, true, (336421/1000000)⟩⟩, ⟨.polynomial 51, [72, 15, 28], ⟨138, true, (83503/250000)⟩⟩, ⟨.polynomial 53, [15, 70, 61], ⟨389, true, (395371/1000000)⟩⟩, ⟨.polynomial 54, [14, 68, 67], ⟨145, true, (62203/200000)⟩⟩, ⟨.polynomial 55, [69, 35, 19], ⟨149, true, (12623/40000)⟩⟩]
def state64 : List Endpoint := [⟨149, true, (12623/40000)⟩, ⟨145, true, (62203/200000)⟩, ⟨389, true, (395371/1000000)⟩, ⟨138, true, (83503/250000)⟩, ⟨137, true, (336421/1000000)⟩, ⟨247, true, (33891/100000)⟩, ⟨245, true, (197723/500000)⟩, ⟨45, true, (167467/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 87, [23, 36, 65], ⟨469, true, (17161/50000)⟩⟩, ⟨.polynomial 79, [70, 69, 22], ⟨156, true, (336421/1000000)⟩⟩, ⟨.polynomial 56, [11, 67, 66], ⟨689, true, (338449/1000000)⟩⟩, ⟨.polynomial 57, [90, 87, 31, 44, 60], ⟨234, true, (16697/125000)⟩⟩, ⟨.polynomial 58, [42, 7, 82, 81, 30], ⟨358, true, (39877/250000)⟩⟩, ⟨.polynomial 59, [34, 77, 12, 83, 56], ⟨48, true, (13131/62500)⟩⟩, ⟨.polynomial 60, [2, 78, 12, 84, 57], ⟨248, true, (160781/1000000)⟩⟩, ⟨.polynomial 5, [86, 79, 85, 8, 58], ⟨148, true, (111757/500000)⟩⟩]
def state65 : List Endpoint := [⟨148, true, (111757/500000)⟩, ⟨248, true, (160781/1000000)⟩, ⟨48, true, (13131/62500)⟩, ⟨358, true, (39877/250000)⟩, ⟨234, true, (16697/125000)⟩, ⟨689, true, (338449/1000000)⟩, ⟨156, true, (336421/1000000)⟩, ⟨469, true, (17161/50000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 61, [86, 79, 35, 80, 59], ⟨489, true, (15127/100000)⟩⟩, ⟨.polynomial 63, [86, 81, 4, 10, 61], ⟨345, true, (136003/1000000)⟩⟩, ⟨.polynomial 64, [5, 81, 56, 82, 61], ⟨589, true, (14667/100000)⟩⟩, ⟨.polynomial 7, [106, 11, 102, 97, 69], ⟨14, true, (62191/500000)⟩⟩, ⟨.polynomial 88, [97, 79, 95, 11, 26], ⟨269, true, (141577/1000000)⟩⟩, ⟨.polynomial 65, [97, 77, 23, 4, 70], ⟨479, true, (19479/200000)⟩⟩, ⟨.polynomial 82, [7, 49, 5, 29, 98, 104, 71], ⟨46, true, (131817/1000000)⟩⟩, ⟨.polynomial 14, [12, 21, 4, 100, 82, 8, 74], ⟨568, true, (109719/500000)⟩⟩]
def state66 : List Endpoint := [⟨568, true, (109719/500000)⟩, ⟨46, true, (131817/1000000)⟩, ⟨479, true, (19479/200000)⟩, ⟨269, true, (141577/1000000)⟩, ⟨14, true, (62191/500000)⟩, ⟨589, true, (14667/100000)⟩, ⟨345, true, (136003/1000000)⟩, ⟨489, true, (15127/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨568, true, (109719/500000)⟩, ⟨46, true, (131817/1000000)⟩, ⟨479, true, (19479/200000)⟩, ⟨269, true, (141577/1000000)⟩, ⟨14, true, (62191/500000)⟩, ⟨345, true, (136003/1000000)⟩, ⟨489, true, (15127/100000)⟩, ⟨148, true, (111757/500000)⟩, ⟨248, true, (160781/1000000)⟩, ⟨48, true, (13131/62500)⟩, ⟨358, true, (39877/250000)⟩, ⟨234, true, (16697/125000)⟩, ⟨689, true, (338449/1000000)⟩, ⟨156, true, (336421/1000000)⟩, ⟨145, true, (62203/200000)⟩, ⟨389, true, (395371/1000000)⟩, ⟨137, true, (336421/1000000)⟩, ⟨247, true, (33891/100000)⟩, ⟨245, true, (197723/500000)⟩, ⟨25, true, (198511/500000)⟩, ⟨678, true, (152449/1000000)⟩, ⟨279, true, (27533/200000)⟩, ⟨17, true, (99299/1000000)⟩, ⟨27, true, (105511/500000)⟩, ⟨26, true, (25601/200000)⟩, ⟨457, true, (25003/200000)⟩, ⟨368, true, (7811/62500)⟩, ⟨467, true, (15291/100000)⟩, ⟨135, false, (86413/100000)⟩, ⟨347, true, (107209/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 31, 32, 35, 39, 41, 47, 63, 64, 65, 66, 67, 68, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [52, 67, 10, 63, 57, 61, 34], ⟨268, true, (105007/1000000)⟩⟩, ⟨.polynomial 70, [9, 55, 7, 68, 63, 27, 39], ⟨346, true, (4127/31250)⟩⟩, ⟨.polynomial 71, [73, 52, 35, 31, 34, 27, 30], ⟨47, true, (29289/250000)⟩⟩, ⟨.polynomial 73, [55, 19, 13, 53, 60, 52, 37], ⟨178, true, (44747/250000)⟩⟩, ⟨.polynomial 22, [60, 72, 37, 30, 36, 4, 45], ⟨168, true, (116117/1000000)⟩⟩, ⟨.polynomial 74, [16, 49, 22, 20, 71, 11, 43], ⟨347, true, (269/1250)⟩⟩, ⟨.polynomial 75, [30, 7, 69], ⟨24, true, (176411/500000)⟩⟩, ⟨.polynomial 83, [77, 8, 5], ⟨34, true, (356881/1000000)⟩⟩]
def state67 : List Endpoint := [⟨34, true, (356881/1000000)⟩, ⟨24, true, (176411/500000)⟩, ⟨347, true, (269/1250)⟩, ⟨168, true, (116117/1000000)⟩, ⟨178, true, (44747/250000)⟩, ⟨47, true, (29289/250000)⟩, ⟨346, true, (4127/31250)⟩, ⟨268, true, (105007/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 27, [75, 11, 62], ⟨239, true, (327577/1000000)⟩⟩, ⟨.polynomial 84, [68, 8, 29], ⟨278, true, (43807/125000)⟩⟩, ⟨.polynomial 30, [4, 63, 12], ⟨349, true, (81119/200000)⟩⟩, ⟨.polynomial 85, [38, 13, 56], ⟨469, true, (68661/200000)⟩⟩, ⟨.polynomial 34, [26], ⟨134, false, (137797/200000)⟩⟩, ⟨.polynomial 35, [18], ⟨135, false, (863997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 74, 83, 37, 23, 22, 66], ⟨478, true, (58959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [57, 14, 83, 39, 19, 79, 22], ⟨146, true, (97453/500000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (97453/500000)⟩, ⟨478, true, (58959/500000)⟩, ⟨135, false, (863997/1000000)⟩, ⟨134, false, (137797/200000)⟩, ⟨469, true, (68661/200000)⟩, ⟨349, true, (81119/200000)⟩, ⟨278, true, (43807/125000)⟩, ⟨239, true, (327577/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 15, 84, 40, 13, 33, 1], ⟨467, true, (30631/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [57, 43, 85, 87, 39, 33, 13], ⟨167, true, (150487/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 6, 21, 81, 83, 75, 33], ⟨368, true, (62541/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 21, 40, 36, 84, 76, 34], ⟨378, true, (52479/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 32, 23, 19, 38, 72, 71], ⟨456, true, (104893/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 65, 42, 11, 39, 73, 72], ⟨457, true, (12509/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 77, 20, 95, 15, 94], ⟨26, true, (128071/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 36, 78, 53, 57, 59], ⟨456, false, (204329/500000)⟩⟩]
def state69 : List Endpoint := [⟨456, false, (204329/500000)⟩, ⟨26, true, (128071/1000000)⟩, ⟨457, true, (12509/100000)⟩, ⟨456, true, (104893/500000)⟩, ⟨378, true, (52479/250000)⟩, ⟨368, true, (62541/500000)⟩, ⟨167, true, (150487/1000000)⟩, ⟨467, true, (30631/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨456, false, (204329/500000)⟩, ⟨26, true, (128071/1000000)⟩, ⟨457, true, (12509/100000)⟩, ⟨456, true, (104893/500000)⟩, ⟨378, true, (52479/250000)⟩, ⟨368, true, (62541/500000)⟩, ⟨167, true, (150487/1000000)⟩, ⟨467, true, (30631/200000)⟩, ⟨135, false, (863997/1000000)⟩, ⟨134, false, (137797/200000)⟩, ⟨349, true, (81119/200000)⟩, ⟨239, true, (327577/1000000)⟩, ⟨34, true, (356881/1000000)⟩, ⟨347, true, (269/1250)⟩, ⟨168, true, (116117/1000000)⟩, ⟨47, true, (29289/250000)⟩, ⟨479, true, (19479/200000)⟩, ⟨345, true, (136003/1000000)⟩, ⟨248, true, (160781/1000000)⟩, ⟨137, true, (336421/1000000)⟩, ⟨25, true, (198511/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 16, 18, 19, 21, 26, 29, 32, 40, 43, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 95, 96, 97] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [8, 38, 19, 22, 60, 20, 59], ⟨27, true, (211379/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [29, 34, 43, 5, 12, 48], ⟨279, true, (13769/100000)⟩⟩, ⟨.polynomial 41, [17, 59, 4], ⟨45, true, (167623/500000)⟩⟩, ⟨.polynomial 45, [55, 53, 6], ⟨245, true, (197893/500000)⟩⟩, ⟨.polynomial 46, [56, 52, 11], ⟨247, true, (67831/200000)⟩⟩, ⟨.polynomial 51, [49, 10, 19], ⟨138, true, (334199/1000000)⟩⟩, ⟨.polynomial 53, [10, 48, 39], ⟨389, true, (98979/250000)⟩⟩, ⟨.polynomial 54, [9, 46, 45], ⟨145, true, (31109/100000)⟩⟩]
def state70 : List Endpoint := [⟨145, true, (31109/100000)⟩, ⟨389, true, (98979/250000)⟩, ⟨138, true, (334199/1000000)⟩, ⟨247, true, (67831/200000)⟩, ⟨245, true, (197893/500000)⟩, ⟨45, true, (167623/500000)⟩, ⟨279, true, (13769/100000)⟩, ⟨27, true, (211379/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 87, [15, 24, 42], ⟨469, true, (6871/20000)⟩⟩, ⟨.polynomial 79, [47, 46, 15], ⟨156, true, (336487/1000000)⟩⟩, ⟨.polynomial 57, [63, 61, 21, 28, 39], ⟨234, true, (66863/500000)⟩⟩, ⟨.polynomial 58, [28, 5, 57, 56, 20], ⟨358, true, (79823/500000)⟩⟩, ⟨.polynomial 59, [24, 53, 9, 58, 37], ⟨48, true, (13147/62500)⟩⟩, ⟨.polynomial 60, [2, 54, 9, 59, 38], ⟨248, true, (16093/100000)⟩⟩, ⟨.polynomial 61, [60, 54, 24, 55, 39], ⟨489, true, (151533/1000000)⟩⟩, ⟨.polynomial 63, [60, 56, 3, 7, 41], ⟨345, true, (34017/250000)⟩⟩]
def state71 : List Endpoint := [⟨345, true, (34017/250000)⟩, ⟨489, true, (151533/1000000)⟩, ⟨248, true, (16093/100000)⟩, ⟨48, true, (13147/62500)⟩, ⟨358, true, (79823/500000)⟩, ⟨234, true, (66863/500000)⟩, ⟨156, true, (336487/1000000)⟩, ⟨469, true, (6871/20000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 88, [68, 52, 66, 7, 16], ⟨269, true, (35419/250000)⟩⟩, ⟨.polynomial 65, [68, 50, 15, 2, 46], ⟨479, true, (97441/1000000)⟩⟩, ⟨.polynomial 68, [59, 73, 6, 70, 64, 68, 43], ⟨268, true, (105049/1000000)⟩⟩, ⟨.polynomial 71, [77, 58, 43, 32, 42, 21, 27], ⟨47, true, (117281/1000000)⟩⟩, ⟨.polynomial 74, [9, 53, 15, 13, 74, 5, 49], ⟨347, true, (215621/1000000)⟩⟩, ⟨.polynomial 27, [76, 4, 64], ⟨239, true, (81919/250000)⟩⟩, ⟨.polynomial 30, [1, 64, 4], ⟨349, true, (203031/500000)⟩⟩, ⟨.polynomial 35, [7], ⟨135, false, (215983/250000)⟩⟩]
def state72 : List Endpoint := [⟨135, false, (215983/250000)⟩, ⟨349, true, (203031/500000)⟩, ⟨239, true, (81919/250000)⟩, ⟨347, true, (215621/1000000)⟩, ⟨47, true, (117281/1000000)⟩, ⟨268, true, (105049/1000000)⟩, ⟨479, true, (97441/1000000)⟩, ⟨269, true, (35419/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨135, false, (215983/250000)⟩, ⟨349, true, (203031/500000)⟩, ⟨239, true, (81919/250000)⟩, ⟨47, true, (117281/1000000)⟩, ⟨268, true, (105049/1000000)⟩, ⟨479, true, (97441/1000000)⟩, ⟨248, true, (16093/100000)⟩, ⟨48, true, (13147/62500)⟩, ⟨156, true, (336487/1000000)⟩, ⟨389, true, (98979/250000)⟩, ⟨247, true, (67831/200000)⟩, ⟨279, true, (13769/100000)⟩, ⟨27, true, (211379/1000000)⟩, ⟨26, true, (128071/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (31657/55000)⟩, ⟨389, false, (69/100)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 4, 5, 6, 10, 11, 14, 17, 19, 22, 23, 25, 45, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [21, 34, 41, 12, 7, 6, 27], ⟨478, true, (29493/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [21, 5, 41, 14, 4, 11, 0], ⟨467, true, (38321/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [21, 7, 13, 12, 40, 33, 11], ⟨378, true, (210211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [3, 11, 33, 17, 18, 19], ⟨456, false, (3269/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [21, 26, 32, 1, 6, 36], ⟨279, true, (17213/125000)⟩⟩, ⟨.polynomial 46, [42, 38, 3], ⟨247, true, (84821/250000)⟩⟩, ⟨.polynomial 47, [40, 1, 30], ⟨259, true, (40463/125000)⟩⟩, ⟨.polynomial 53, [4, 35, 29], ⟨389, true, (396211/1000000)⟩⟩]
def state73 : List Endpoint := [⟨389, true, (396211/1000000)⟩, ⟨259, true, (40463/125000)⟩, ⟨247, true, (84821/250000)⟩, ⟨279, true, (17213/125000)⟩, ⟨456, false, (3269/8000)⟩, ⟨378, true, (210211/1000000)⟩, ⟨467, true, (38321/250000)⟩, ⟨478, true, (29493/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 87, [6, 13, 31], ⟨469, true, (13749/40000)⟩⟩, ⟨.polynomial 61, [40, 35, 10, 36, 24], ⟨489, true, (6067/40000)⟩⟩, ⟨.polynomial 88, [47, 35, 45, 1, 6], ⟨269, true, (141727/1000000)⟩⟩, ⟨.polynomial 65, [47, 33, 6, 1, 29], ⟨479, true, (19493/200000)⟩⟩, ⟨.polynomial 27, [51, 1, 41], ⟨239, true, (327727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [32, 1, 8, 7, 51, 44, 5], ⟨378, true, (21037/100000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [31, 36, 42, 0, 1, 46], ⟨279, true, (137711/1000000)⟩⟩]
def state74 : List Endpoint := [⟨279, true, (137711/1000000)⟩, ⟨378, true, (21037/100000)⟩, ⟨239, true, (327727/1000000)⟩, ⟨479, true, (19493/200000)⟩, ⟨269, true, (141727/1000000)⟩, ⟨489, true, (6067/40000)⟩, ⟨469, true, (13749/40000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-327727/1000000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-40463/125000),[])]
def factor3 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-141727/1000000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-137711/1000000),[])]
def factor5 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨239, true, (327727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((327727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (40463/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((40463/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (141727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((141727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (137711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((137711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(17149/31250)), ((14101/31250),(220/251)), ((23343/55000),(220/251)), ((446507/1000000),(220/251)), ((23343/55000),(220/251)), ((16577/62500),(73941/100000)), ((31/251),(241291/500000)), ((50387/200000),(73941/100000)), ((258709/500000),(220/251)), ((163501/200000),1), ((31/251),(31657/55000)), ((31/251),(552791/1000000)), ((79179/100000),1)]

def cutGroup0 : List Cut := [⟨0,1,false,(17149/31250)⟩, ⟨0,2,true,(14101/31250)⟩, ⟨1,10,true,(163501/200000)⟩, ⟨1,13,true,(79179/100000)⟩, ⟨2,12,false,(552791/1000000)⟩, ⟨3,6,true,(16577/62500)⟩, ⟨4,8,true,(50387/200000)⟩, ⟨5,7,false,(241291/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmmppmmm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmppmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state74, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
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
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  exact coordinate_bounds p hbox hs hstate74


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
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmmppmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRpmmmppmmmp
