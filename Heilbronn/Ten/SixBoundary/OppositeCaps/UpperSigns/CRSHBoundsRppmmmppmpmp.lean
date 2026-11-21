module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmppmpm

/-! The scalar contradiction of the CR/SH route BoundsRppmmmppmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppmpmp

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((4331871723/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-476012893649/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((2058355851/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-15265860807/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((4446201951/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((150459891/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-547626034093/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((27189328731/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,7,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,8,0) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (205242994041/250000000000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨258, false, (25654888677/31250000000)⟩, ⟨125, false, (206425173959/250000000000)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨239, false, (187027/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨39, false, (228573663387/275000000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨34, true, (1433504883/4000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (51532904827/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51532904827/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11557/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11557/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (93923/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((93923/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (343572938277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((343572938277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (924778923/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((924778923/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (219059/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((219059/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (205242994041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((205242994041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218923/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218923/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92467557/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92467557/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (13623/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((13623/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (162854673/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((162854673/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25654888677/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25654888677/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (206425173959/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((206425173959/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (13623/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((13623/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218923/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218923/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (187027/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((187027/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (40944511921/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((40944511921/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (23783183117/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((23783183117/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109066043079/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109066043079/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (250136111/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((250136111/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (320787649/500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((320787649/500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (228573663387/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((228573663387/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (22446386439/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((22446386439/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (219059/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((219059/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41926685773/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41926685773/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5836948777819/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5836948777819/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1787654487/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1787654487/3125000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31077/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31077/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (107532443/200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107532443/200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (30941/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30941/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (13443/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-13443/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (43574826041/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-43574826041/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (430090987/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-430090987/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1433504883/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1433504883/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 6 2 5 8 9
def clause : Clause := [[(1,[258, 469]), (-1,[589, 246]), (-1,[289, 456]), (-1,[259, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (1,[58, 247]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.1
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 68, 67], ⟨689, false, (15621/31250)⟩⟩, ⟨.polynomial 1, [96, 88, 95, 89, 23], ⟨37, true, (64939/500000)⟩⟩, ⟨.polynomial 2, [101, 76, 99, 81, 32], ⟨123, true, (110079/1000000)⟩⟩, ⟨.polynomial 3, [100, 75, 99, 77, 15], ⟨24, true, (105521/500000)⟩⟩, ⟨.polynomial 4, [101, 69, 100, 73, 16], ⟨29, true, (108523/1000000)⟩⟩, ⟨.polynomial 5, [104, 69, 99, 84, 31], ⟨235, true, (192603/1000000)⟩⟩, ⟨.polynomial 6, [69, 59, 68, 62, 14], ⟨136, true, (110221/1000000)⟩⟩, ⟨.polynomial 7, [3, 50, 96, 79, 23], ⟨48, true, (156129/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (156129/1000000)⟩, ⟨136, true, (110221/1000000)⟩, ⟨235, true, (192603/1000000)⟩, ⟨29, true, (108523/1000000)⟩, ⟨24, true, (105521/500000)⟩, ⟨123, true, (110079/1000000)⟩, ⟨37, true, (64939/500000)⟩, ⟨689, false, (15621/31250)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [105, 71, 97, 5, 24], ⟨13, true, (4351/40000)⟩⟩, ⟨.polynomial 9, [72, 48, 65, 58, 16], ⟨149, true, (56619/500000)⟩⟩, ⟨.polynomial 10, [73, 43, 67, 54, 13], ⟨137, true, (120429/1000000)⟩⟩, ⟨.polynomial 11, [94, 78, 93, 79, 10], ⟨26, true, (51907/500000)⟩⟩, ⟨.polynomial 12, [95, 77, 92, 80, 40], ⟨689, true, (158183/1000000)⟩⟩, ⟨.polynomial 13, [85, 49, 78, 59, 26], ⟨489, true, (110223/1000000)⟩⟩, ⟨.polynomial 14, [80, 64, 79, 65, 31], ⟨789, true, (120957/1000000)⟩⟩, ⟨.polynomial 15, [85, 1, 80, 60, 30], ⟨589, true, (54649/500000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (54649/500000)⟩, ⟨789, true, (120957/1000000)⟩, ⟨489, true, (110223/1000000)⟩, ⟨689, true, (158183/1000000)⟩, ⟨26, true, (51907/500000)⟩, ⟨137, true, (120429/1000000)⟩, ⟨149, true, (56619/500000)⟩, ⟨13, true, (4351/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 4, 106, 94, 110, 89, 42], ⟨256, true, (105891/1000000)⟩⟩, ⟨.polynomial 17, [80, 113, 106, 94, 8, 89, 43], ⟨128, true, (59609/200000)⟩⟩, ⟨.polynomial 18, [86, 109, 101, 94, 114, 71, 22], ⟨26, true, (113281/1000000)⟩⟩, ⟨.polynomial 19, [63, 69, 52, 78, 62, 70, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [4, 93, 85, 68, 90, 61, 33], ⟨469, true, (24521/200000)⟩⟩, ⟨.polynomial 21, [120, 68, 15, 109, 119, 82, 46], ⟨247, true, (29787/250000)⟩⟩, ⟨.polynomial 22, [94, 59, 8, 93, 87, 69, 37], ⟨578, true, (14443/125000)⟩⟩, ⟨.polynomial 23, [119, 55, 88, 109, 18, 56, 42], ⟨127, true, (1163/10000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (1163/10000)⟩, ⟨578, true, (14443/125000)⟩, ⟨247, true, (29787/250000)⟩, ⟨469, true, (24521/200000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨26, true, (113281/1000000)⟩, ⟨128, true, (59609/200000)⟩, ⟨256, true, (105891/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 6, 90, 81, 100, 57, 24], ⟨237, true, (115379/1000000)⟩⟩, ⟨.polynomial 25, [104, 60, 99, 80, 22, 67, 34], ⟨267, true, (98427/1000000)⟩⟩, ⟨.polynomial 26, [100, 109, 115, 94, 123, 67, 56], ⟨168, true, (61307/500000)⟩⟩, ⟨.polynomial 27, [91, 110, 117, 81, 121, 68, 53], ⟨568, true, (20859/200000)⟩⟩, ⟨.polynomial 28, [123, 61, 117, 80, 19, 8, 37], ⟨78, true, (35241/250000)⟩⟩, ⟨.polynomial 29, [93, 61, 78, 80, 92, 66, 36], ⟨479, true, (99987/1000000)⟩⟩, ⟨.polynomial 30, [11, 113, 98], ⟨28, true, (299281/1000000)⟩⟩, ⟨.polynomial 31, [56, 29, 118], ⟨357, false, (326679/500000)⟩⟩]
def state3 : List Endpoint := [⟨357, false, (326679/500000)⟩, ⟨28, true, (299281/1000000)⟩, ⟨479, true, (99987/1000000)⟩, ⟨78, true, (35241/250000)⟩, ⟨568, true, (20859/200000)⟩, ⟨168, true, (61307/500000)⟩, ⟨267, true, (98427/1000000)⟩, ⟨237, true, (115379/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [120, 113, 2], ⟨49, true, (285987/1000000)⟩⟩, ⟨.polynomial 33, [120, 4, 10], ⟨58, true, (87377/250000)⟩⟩, ⟨.polynomial 34, [5, 115, 19], ⟨89, true, (354921/1000000)⟩⟩, ⟨.polynomial 35, [10, 101, 86], ⟨239, true, (301379/1000000)⟩⟩, ⟨.polynomial 36, [19, 104, 8], ⟨258, true, (151593/500000)⟩⟩, ⟨.polynomial 37, [11, 103, 68], ⟨269, true, (284427/1000000)⟩⟩, ⟨.polynomial 38, [106, 49, 25], ⟨269, false, (620689/1000000)⟩⟩, ⟨.polynomial 39, [105, 50, 24], ⟨278, false, (131583/200000)⟩⟩]
def state4 : List Endpoint := [⟨278, false, (131583/200000)⟩, ⟨269, false, (620689/1000000)⟩, ⟨269, true, (284427/1000000)⟩, ⟨258, true, (151593/500000)⟩, ⟨239, true, (301379/1000000)⟩, ⟨89, true, (354921/1000000)⟩, ⟨58, true, (87377/250000)⟩, ⟨49, true, (285987/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨278, false, (131583/200000)⟩, ⟨269, false, (620689/1000000)⟩, ⟨269, true, (284427/1000000)⟩, ⟨258, true, (151593/500000)⟩, ⟨239, true, (301379/1000000)⟩, ⟨89, true, (354921/1000000)⟩, ⟨58, true, (87377/250000)⟩, ⟨49, true, (285987/1000000)⟩, ⟨357, false, (326679/500000)⟩, ⟨28, true, (299281/1000000)⟩, ⟨479, true, (99987/1000000)⟩, ⟨78, true, (35241/250000)⟩, ⟨168, true, (61307/500000)⟩, ⟨127, true, (1163/10000)⟩, ⟨247, true, (29787/250000)⟩, ⟨469, true, (24521/200000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨26, true, (113281/1000000)⟩, ⟨256, true, (105891/1000000)⟩, ⟨589, true, (54649/500000)⟩, ⟨489, true, (110223/1000000)⟩, ⟨137, true, (120429/1000000)⟩, ⟨149, true, (56619/500000)⟩, ⟨13, true, (4351/40000)⟩, ⟨48, true, (156129/1000000)⟩, ⟨136, true, (110221/1000000)⟩, ⟨29, true, (108523/1000000)⟩, ⟨37, true, (64939/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (205242994041/250000000000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨125, false, (206425173959/250000000000)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨39, false, (228573663387/275000000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 19, 20, 21, 23, 24, 26, 29, 30, 31, 32, 33, 35, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 78, 79, 80, 81, 84, 85, 86, 89, 91, 92, 93, 94, 95, 98, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 137, 138, 139] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [37, 21, 63], ⟨347, false, (662263/1000000)⟩⟩, ⟨.polynomial 41, [76, 70, 16], ⟨349, true, (61721/200000)⟩⟩, ⟨.polynomial 42, [27, 72, 14], ⟨138, true, (65167/200000)⟩⟩, ⟨.polynomial 43, [66, 19, 60], ⟨148, true, (298813/1000000)⟩⟩, ⟨.polynomial 44, [62, 5], ⟨129, true, (109721/1000000)⟩⟩, ⟨.polynomial 45, [14, 5], ⟨27, true, (53403/500000)⟩⟩, ⟨.polynomial 46, [74, 14], ⟨358, true, (100811/1000000)⟩⟩, ⟨.polynomial 47, [81, 45], ⟨357, true, (152907/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (152907/1000000)⟩, ⟨358, true, (100811/1000000)⟩, ⟨27, true, (53403/500000)⟩, ⟨129, true, (109721/1000000)⟩, ⟨148, true, (298813/1000000)⟩, ⟨138, true, (65167/200000)⟩, ⟨349, true, (61721/200000)⟩, ⟨347, false, (662263/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [97], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 49, [85], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 92, 106, 4, 34, 93, 75], ⟨478, true, (63289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,5, false⟩, [65, 91, 103, 28, 66, 57], ⟨56, false, (140201/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [66, 92, 104, 29, 65, 57], ⟨69, false, (669909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [67, 93, 105, 30, 39, 52], ⟨269, false, (570743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 94, 106, 31, 113, 100, 79], ⟨456, true, (27291/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [69, 95, 107, 32, 21, 18], ⟨568, true, (10611/100000)⟩⟩]
def state6 : List Endpoint := [⟨568, true, (10611/100000)⟩, ⟨456, true, (27291/200000)⟩, ⟨269, false, (570743/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨478, true, (63289/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [70, 96, 108, 33, 21, 94], ⟨689, true, (85263/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 87, 109, 118, 114, 91, 6], ⟨467, true, (12939/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [68, 88, 110, 119, 25, 16, 38], ⟨469, true, (172229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 89, 111, 120, 114, 40, 76], ⟨167, true, (19509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [69, 87, 110, 47, 26, 13, 39], ⟨578, true, (129963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [68, 31, 111, 118, 38, 105, 23], ⟨267, true, (58887/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [69, 32, 112, 119, 31, 105, 100], ⟨278, true, (1319/4000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [70, 33, 113, 120, 115, 85, 6], ⟨678, true, (102007/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (102007/1000000)⟩, ⟨278, true, (1319/4000)⟩, ⟨267, true, (58887/500000)⟩, ⟨578, true, (129963/1000000)⟩, ⟨167, true, (19509/200000)⟩, ⟨469, true, (172229/1000000)⟩, ⟨467, true, (12939/100000)⟩, ⟨689, true, (85263/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [12, 83, 117, 120, 118, 84, 82], ⟨179, true, (29419/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [71, 4, 36, 121, 75, 59], ⟨378, false, (485391/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [13, 82, 116, 119, 125, 11, 90], ⟨457, true, (62427/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [14, 83, 117, 120, 33, 11, 46], ⟨578, true, (70171/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 103, 112, 116, 110, 20, 1], ⟨567, true, (53013/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 92, 42, 43, 110, 93, 89], ⟨579, true, (112753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [72, 40, 109, 44, 133, 128, 124], ⟨17, true, (2821/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [72, 92, 44, 113, 114, 96, 27], ⟨478, true, (13713/100000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (13713/100000)⟩, ⟨17, true, (2821/25000)⟩, ⟨579, true, (112753/1000000)⟩, ⟨567, true, (53013/500000)⟩, ⟨578, true, (70171/500000)⟩, ⟨457, true, (62427/500000)⟩, ⟨378, false, (485391/1000000)⟩, ⟨179, true, (29419/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (13713/100000)⟩, ⟨17, true, (2821/25000)⟩, ⟨579, true, (112753/1000000)⟩, ⟨567, true, (53013/500000)⟩, ⟨578, true, (70171/500000)⟩, ⟨457, true, (62427/500000)⟩, ⟨378, false, (485391/1000000)⟩, ⟨179, true, (29419/250000)⟩, ⟨678, true, (102007/1000000)⟩, ⟨278, true, (1319/4000)⟩, ⟨267, true, (58887/500000)⟩, ⟨167, true, (19509/200000)⟩, ⟨469, true, (172229/1000000)⟩, ⟨467, true, (12939/100000)⟩, ⟨689, true, (85263/500000)⟩, ⟨568, true, (10611/100000)⟩, ⟨456, true, (27291/200000)⟩, ⟨269, false, (570743/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (152907/1000000)⟩, ⟨129, true, (109721/1000000)⟩, ⟨138, true, (65167/200000)⟩, ⟨347, false, (662263/1000000)⟩, ⟨239, true, (301379/1000000)⟩, ⟨28, true, (299281/1000000)⟩, ⟨78, true, (35241/250000)⟩, ⟨256, true, (105891/1000000)⟩, ⟨137, true, (120429/1000000)⟩, ⟨149, true, (56619/500000)⟩, ⟨13, true, (4351/40000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (205242994041/250000000000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨125, false, (206425173959/250000000000)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 29, 31, 36, 41, 43, 50, 53, 54, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 89, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 129, 130, 132, 134, 135, 136, 137] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [17, 58, 77, 10, 76, 14], ⟨789, true, (14087/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [26, 14, 71, 74, 33, 94, 2], ⟨16, true, (533/4000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [43, 14, 70, 75, 40, 37], ⟨169, false, (586041/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 64, 33, 25, 101, 100, 99], ⟨27, true, (118563/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 12, 73, 74, 102, 0, 31], ⟨26, true, (6871/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [41, 64, 5, 68, 47, 77], ⟨347, false, (64741/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [42, 65, 6, 69, 80, 30], ⟨137, true, (63113/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [41, 66, 11, 68, 104, 103, 34], ⟨27, true, (68623/500000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (68623/500000)⟩, ⟨137, true, (63113/500000)⟩, ⟨347, false, (64741/100000)⟩, ⟨26, true, (6871/50000)⟩, ⟨27, true, (118563/1000000)⟩, ⟨169, false, (586041/1000000)⟩, ⟨16, true, (533/4000)⟩, ⟨789, true, (14087/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [42, 67, 12, 69, 103, 40, 102], ⟨37, true, (22043/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [42, 8, 16, 68, 7, 98, 97], ⟨67, true, (63143/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [43, 9, 17, 69, 31, 94, 36], ⟨237, true, (159059/1000000)⟩⟩, ⟨.polynomial 50, [91, 68], ⟨48, true, (19271/100000)⟩⟩, ⟨.polynomial 51, [88, 69], ⟨89, true, (96591/250000)⟩⟩, ⟨.polynomial 52, [5, 104, 92], ⟨25, true, (161623/500000)⟩⟩, ⟨.polynomial 53, [9, 103, 92], ⟨28, true, (16171/50000)⟩⟩, ⟨.polynomial 54, [6, 102, 82], ⟨39, true, (45293/125000)⟩⟩]
def state10 : List Endpoint := [⟨39, true, (45293/125000)⟩, ⟨28, true, (16171/50000)⟩, ⟨25, true, (161623/500000)⟩, ⟨89, true, (96591/250000)⟩, ⟨48, true, (19271/100000)⟩, ⟨237, true, (159059/1000000)⟩, ⟨67, true, (63143/500000)⟩, ⟨37, true, (22043/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [108, 107, 21], ⟨45, true, (155427/500000)⟩⟩, ⟨.polynomial 56, [109, 18, 80], ⟨14, true, (7471/25000)⟩⟩, ⟨.polynomial 57, [109, 46, 22], ⟨58, true, (187153/500000)⟩⟩, ⟨.polynomial 58, [9, 106, 77], ⟨69, true, (156143/500000)⟩⟩, ⟨.polynomial 59, [9, 97, 87], ⟨239, true, (345059/1000000)⟩⟩, ⟨.polynomial 60, [50, 99, 36], ⟨258, true, (305001/1000000)⟩⟩, ⟨.polynomial 61, [101, 99, 24], ⟨259, true, (298753/1000000)⟩⟩, ⟨.polynomial 62, [96, 93, 36], ⟨347, true, (31539/100000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (31539/100000)⟩, ⟨259, true, (298753/1000000)⟩, ⟨258, true, (305001/1000000)⟩, ⟨239, true, (345059/1000000)⟩, ⟨69, true, (156143/500000)⟩, ⟨58, true, (187153/500000)⟩, ⟨14, true, (7471/25000)⟩, ⟨45, true, (155427/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [97, 92, 36], ⟨349, true, (358229/1000000)⟩⟩, ⟨.polynomial 64, [18, 92, 32], ⟨139, true, (168451/500000)⟩⟩, ⟨.polynomial 65, [96, 95, 34], ⟨378, true, (288007/1000000)⟩⟩, ⟨.polynomial 66, [96, 95, 41], ⟨389, true, (178263/500000)⟩⟩, ⟨.polynomial 67, [91, 28, 87], ⟨148, true, (32313/100000)⟩⟩, ⟨.polynomial 68, [90, 33, 88], ⟨158, true, (163171/500000)⟩⟩, ⟨.polynomial 69, [41, 37, 88], ⟨169, true, (308221/1000000)⟩⟩, ⟨.polynomial 4, [127, 107, 16, 54, 76], ⟨29, true, (29991/250000)⟩⟩]
def state12 : List Endpoint := [⟨29, true, (29991/250000)⟩, ⟨169, true, (308221/1000000)⟩, ⟨158, true, (163171/500000)⟩, ⟨148, true, (32313/100000)⟩, ⟨389, true, (178263/500000)⟩, ⟨378, true, (288007/1000000)⟩, ⟨139, true, (168451/500000)⟩, ⟨349, true, (358229/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [118, 103, 53, 107, 74], ⟨235, true, (210733/1000000)⟩⟩, ⟨.polynomial 71, [107, 103, 106, 26, 27], ⟨136, true, (1841/15625)⟩⟩, ⟨.polynomial 72, [99, 65, 98, 5, 54], ⟨489, true, (132621/1000000)⟩⟩, ⟨.polynomial 73, [100, 95, 99, 5, 55], ⟨589, true, (127447/1000000)⟩⟩, ⟨.polynomial 8, [132, 110, 18, 57, 84], ⟨13, true, (33783/200000)⟩⟩, ⟨.polynomial 9, [111, 97, 11, 103, 77], ⟨149, true, (121453/1000000)⟩⟩, ⟨.polynomial 74, [19, 116, 127, 16, 95], ⟨568, true, (110437/1000000)⟩⟩, ⟨.polynomial 12, [128, 115, 26, 117, 96], ⟨689, true, (87819/500000)⟩⟩]
def state13 : List Endpoint := [⟨689, true, (87819/500000)⟩, ⟨568, true, (110437/1000000)⟩, ⟨149, true, (121453/1000000)⟩, ⟨13, true, (33783/200000)⟩, ⟨589, true, (127447/1000000)⟩, ⟨489, true, (132621/1000000)⟩, ⟨136, true, (1841/15625)⟩, ⟨235, true, (210733/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨689, true, (87819/500000)⟩, ⟨568, true, (110437/1000000)⟩, ⟨149, true, (121453/1000000)⟩, ⟨13, true, (33783/200000)⟩, ⟨589, true, (127447/1000000)⟩, ⟨489, true, (132621/1000000)⟩, ⟨136, true, (1841/15625)⟩, ⟨235, true, (210733/1000000)⟩, ⟨29, true, (29991/250000)⟩, ⟨169, true, (308221/1000000)⟩, ⟨148, true, (32313/100000)⟩, ⟨389, true, (178263/500000)⟩, ⟨378, true, (288007/1000000)⟩, ⟨349, true, (358229/1000000)⟩, ⟨347, true, (31539/100000)⟩, ⟨259, true, (298753/1000000)⟩, ⟨239, true, (345059/1000000)⟩, ⟨69, true, (156143/500000)⟩, ⟨14, true, (7471/25000)⟩, ⟨45, true, (155427/500000)⟩, ⟨39, true, (45293/125000)⟩, ⟨28, true, (16171/50000)⟩, ⟨25, true, (161623/500000)⟩, ⟨48, true, (19271/100000)⟩, ⟨67, true, (63143/500000)⟩, ⟨37, true, (22043/125000)⟩, ⟨27, true, (68623/500000)⟩, ⟨347, false, (64741/100000)⟩, ⟨169, false, (586041/1000000)⟩, ⟨17, true, (2821/25000)⟩, ⟨579, true, (112753/1000000)⟩, ⟨567, true, (53013/500000)⟩, ⟨457, true, (62427/500000)⟩, ⟨179, true, (29419/250000)⟩, ⟨278, true, (1319/4000)⟩, ⟨167, true, (19509/200000)⟩, ⟨467, true, (12939/100000)⟩, ⟨456, true, (27291/200000)⟩, ⟨269, false, (570743/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨125, false, (206425173959/250000000000)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 28, 30, 31, 32, 34, 37, 41, 42, 43, 45, 47, 49, 51, 53, 56, 57, 58, 59, 60, 61, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 135, 136, 138] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [86, 0, 85, 67, 38], ⟨789, true, (141703/1000000)⟩⟩, ⟨.polynomial 76, [70, 100, 3, 99, 74, 30, 42], ⟨79, true, (99471/1000000)⟩⟩, ⟨.polynomial 77, [21, 36, 76, 28, 25, 90, 62], ⟨247, true, (19081/125000)⟩⟩, ⟨.polynomial 17, [86, 24, 21, 96, 6, 92, 57], ⟨34, true, (359039/1000000)⟩⟩, ⟨.polynomial 78, [81, 25, 21, 97, 24, 91, 57], ⟨36, true, (106459/1000000)⟩⟩, ⟨.polynomial 79, [97, 11, 42, 47, 95, 85, 56], ⟨256, true, (124027/1000000)⟩⟩, ⟨.polynomial 18, [93, 26, 102, 22, 27, 83, 53], ⟨26, true, (69757/500000)⟩⟩, ⟨.polynomial 19, [79, 18, 75, 20, 17, 83, 55], ⟨478, true, (8743/62500)⟩⟩]
def state14 : List Endpoint := [⟨478, true, (8743/62500)⟩, ⟨26, true, (69757/500000)⟩, ⟨256, true, (124027/1000000)⟩, ⟨36, true, (106459/1000000)⟩, ⟨34, true, (359039/1000000)⟩, ⟨247, true, (19081/125000)⟩, ⟨79, true, (99471/1000000)⟩, ⟨789, true, (141703/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [97, 38, 13, 96, 93, 40, 64], ⟨578, true, (149609/1000000)⟩⟩, ⟨.polynomial 23, [30, 42, 94, 38, 17, 77, 68], ⟨127, true, (2304/15625)⟩⟩, ⟨.polynomial 25, [105, 45, 101, 89, 52, 46, 61], ⟨267, true, (129409/1000000)⟩⟩, ⟨.polynomial 80, [94, 107, 29, 89, 14, 82, 76], ⟨168, true, (128847/1000000)⟩⟩, ⟨.polynomial 28, [8, 80, 30, 24, 15, 4, 63], ⟨78, true, (163399/1000000)⟩⟩, ⟨.polynomial 29, [97, 46, 88, 89, 96, 43, 63], ⟨479, true, (119117/1000000)⟩⟩, ⟨.polynomial 30, [7, 110, 101], ⟨28, true, (162757/500000)⟩⟩, ⟨.polynomial 81, [10, 111, 93], ⟨38, true, (292459/1000000)⟩⟩]
def state15 : List Endpoint := [⟨38, true, (292459/1000000)⟩, ⟨28, true, (162757/500000)⟩, ⟨479, true, (119117/1000000)⟩, ⟨78, true, (163399/1000000)⟩, ⟨168, true, (128847/1000000)⟩, ⟨267, true, (129409/1000000)⟩, ⟨127, true, (2304/15625)⟩, ⟨578, true, (149609/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 32, [115, 14, 2], ⟨49, true, (77897/250000)⟩⟩, ⟨.polynomial 33, [115, 4, 8], ⟨58, true, (50751/125000)⟩⟩, ⟨.polynomial 82, [42, 16, 85], ⟨69, true, (318757/1000000)⟩⟩, ⟨.polynomial 34, [6, 17, 18], ⟨89, true, (404573/1000000)⟩⟩, ⟨.polynomial 36, [14, 107, 21], ⟨258, true, (40933/125000)⟩⟩, ⟨.polynomial 42, [27, 99, 9], ⟨138, true, (339671/1000000)⟩⟩, ⟨.polynomial 43, [94, 14, 90], ⟨148, true, (5092/15625)⟩⟩, ⟨.polynomial 44, [32, 61], ⟨129, true, (136261/1000000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (136261/1000000)⟩, ⟨148, true, (5092/15625)⟩, ⟨138, true, (339671/1000000)⟩, ⟨258, true, (40933/125000)⟩, ⟨89, true, (404573/1000000)⟩, ⟨69, true, (318757/1000000)⟩, ⟨58, true, (50751/125000)⟩, ⟨49, true, (77897/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 83, [42, 86], ⟨15, true, (55711/500000)⟩⟩, ⟨.polynomial 47, [39, 77], ⟨357, true, (172851/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [92, 113, 122, 19, 34, 79], ⟨269, false, (568883/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 114, 123, 20, 46, 119, 101], ⟨456, true, (70817/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [94, 115, 124, 21, 10, 7], ⟨568, true, (119243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 116, 125, 22, 58, 19, 97], ⟨167, true, (52539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [96, 117, 126, 23, 10, 115], ⟨689, true, (89299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [95, 5, 129, 56, 94, 80], ⟨378, false, (481723/1000000)⟩⟩]
def state17 : List Endpoint := [⟨378, false, (481723/1000000)⟩, ⟨689, true, (89299/500000)⟩, ⟨167, true, (52539/500000)⟩, ⟨568, true, (119243/1000000)⟩, ⟨456, true, (70817/500000)⟩, ⟨269, false, (568883/1000000)⟩, ⟨357, true, (172851/1000000)⟩, ⟨15, true, (55711/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [95, 110, 128, 27, 50, 115, 9], ⟨146, true, (18473/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [96, 111, 129, 28, 132, 47, 25], ⟨467, true, (138751/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [97, 112, 130, 29, 17, 47, 39], ⟨469, true, (19967/100000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [96, 21, 33, 134, 131, 106, 4], ⟨678, true, (20589/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [76, 67, 60, 134, 133, 105, 45], ⟨179, true, (7597/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [76, 104, 35, 61, 56, 9, 110], ⟨457, true, (4077/31250)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [77, 105, 36, 62, 20, 9, 42], ⟨578, true, (160599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [97, 121, 129, 133, 127, 13, 1], ⟨567, true, (54827/500000)⟩⟩]
def state18 : List Endpoint := [⟨567, true, (54827/500000)⟩, ⟨578, true, (160599/1000000)⟩, ⟨457, true, (4077/31250)⟩, ⟨179, true, (7597/62500)⟩, ⟨678, true, (20589/200000)⟩, ⟨469, true, (19967/100000)⟩, ⟨467, true, (138751/1000000)⟩, ⟨146, true, (18473/50000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨567, true, (54827/500000)⟩, ⟨578, true, (160599/1000000)⟩, ⟨457, true, (4077/31250)⟩, ⟨179, true, (7597/62500)⟩, ⟨678, true, (20589/200000)⟩, ⟨469, true, (19967/100000)⟩, ⟨467, true, (138751/1000000)⟩, ⟨146, true, (18473/50000)⟩, ⟨378, false, (481723/1000000)⟩, ⟨689, true, (89299/500000)⟩, ⟨167, true, (52539/500000)⟩, ⟨568, true, (119243/1000000)⟩, ⟨456, true, (70817/500000)⟩, ⟨269, false, (568883/1000000)⟩, ⟨15, true, (55711/500000)⟩, ⟨129, true, (136261/1000000)⟩, ⟨148, true, (5092/15625)⟩, ⟨138, true, (339671/1000000)⟩, ⟨69, true, (318757/1000000)⟩, ⟨38, true, (292459/1000000)⟩, ⟨28, true, (162757/500000)⟩, ⟨479, true, (119117/1000000)⟩, ⟨78, true, (163399/1000000)⟩, ⟨168, true, (128847/1000000)⟩, ⟨267, true, (129409/1000000)⟩, ⟨127, true, (2304/15625)⟩, ⟨256, true, (124027/1000000)⟩, ⟨247, true, (19081/125000)⟩, ⟨79, true, (99471/1000000)⟩, ⟨149, true, (121453/1000000)⟩, ⟨13, true, (33783/200000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨259, true, (298753/1000000)⟩, ⟨239, true, (345059/1000000)⟩, ⟨14, true, (7471/25000)⟩, ⟨25, true, (161623/500000)⟩, ⟨27, true, (68623/500000)⟩, ⟨347, false, (64741/100000)⟩, ⟨169, false, (586041/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨125, false, (206425173959/250000000000)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 24, 25, 26, 27, 28, 29, 30, 34, 37, 38, 42, 43, 47, 55, 56, 58, 62, 66, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 71, 25, 27, 32, 72, 68], ⟨579, true, (114851/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 22, 85, 28, 100, 35, 96], ⟨17, true, (28739/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [57, 71, 27, 88, 89, 75, 18], ⟨478, true, (7009/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [16, 69, 87, 27, 86, 12], ⟨789, true, (2853/20000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [41, 10, 82, 85, 34, 38, 2], ⟨16, true, (30587/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [42, 11, 83, 86, 47, 94, 30], ⟨126, true, (231709/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 10, 83, 84, 106, 42, 26], ⟨26, true, (14643/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [53, 74, 4, 78, 89, 24], ⟨137, true, (127939/1000000)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (127939/1000000)⟩, ⟨26, true, (14643/100000)⟩, ⟨126, true, (231709/1000000)⟩, ⟨16, true, (30587/200000)⟩, ⟨789, true, (2853/20000)⟩, ⟨478, true, (7009/50000)⟩, ⟨17, true, (28739/250000)⟩, ⟨579, true, (114851/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [52, 75, 9, 77, 43, 107, 28], ⟨27, true, (29039/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [53, 76, 10, 78, 107, 39, 28], ⟨37, true, (56109/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [48, 76, 13, 20, 52, 102, 43], ⟨237, true, (167711/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [54, 7, 14, 78, 6, 105, 29], ⟨67, true, (135819/1000000)⟩⟩, ⟨.polynomial 52, [3, 108, 98], ⟨25, true, (66239/200000)⟩⟩, ⟨.polynomial 53, [6, 107, 98], ⟨28, true, (33243/100000)⟩⟩, ⟨.polynomial 54, [4, 42, 89], ⟨39, true, (416907/1000000)⟩⟩, ⟨.polynomial 55, [112, 111, 17], ⟨45, true, (19779/62500)⟩⟩]
def state20 : List Endpoint := [⟨45, true, (19779/62500)⟩, ⟨39, true, (416907/1000000)⟩, ⟨28, true, (33243/100000)⟩, ⟨25, true, (66239/200000)⟩, ⟨67, true, (135819/1000000)⟩, ⟨237, true, (167711/1000000)⟩, ⟨37, true, (56109/250000)⟩, ⟨27, true, (29039/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 56, [113, 14, 87], ⟨14, true, (75239/250000)⟩⟩, ⟨.polynomial 57, [113, 39, 18], ⟨58, true, (208499/500000)⟩⟩, ⟨.polynomial 58, [6, 46, 84], ⟨69, true, (32829/100000)⟩⟩, ⟨.polynomial 84, [41, 47, 15], ⟨89, true, (5069/12500)⟩⟩, ⟨.polynomial 59, [9, 104, 95], ⟨239, true, (353711/1000000)⟩⟩, ⟨.polynomial 60, [47, 106, 32], ⟨258, true, (33627/100000)⟩⟩, ⟨.polynomial 61, [108, 106, 21], ⟨259, true, (300851/1000000)⟩⟩, ⟨.polynomial 85, [17, 108, 46], ⟨128, true, (113389/250000)⟩⟩]
def state21 : List Endpoint := [⟨128, true, (113389/250000)⟩, ⟨259, true, (300851/1000000)⟩, ⟨258, true, (33627/100000)⟩, ⟨239, true, (353711/1000000)⟩, ⟨89, true, (5069/12500)⟩, ⟨69, true, (32829/100000)⟩, ⟨58, true, (208499/500000)⟩, ⟨14, true, (75239/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [105, 102, 30], ⟨347, true, (324751/1000000)⟩⟩, ⟨.polynomial 63, [106, 101, 30], ⟨349, true, (38567/100000)⟩⟩, ⟨.polynomial 64, [18, 101, 29], ⟨139, true, (342491/1000000)⟩⟩, ⟨.polynomial 65, [105, 104, 31], ⟨378, true, (57789/200000)⟩⟩, ⟨.polynomial 66, [105, 104, 37], ⟨389, true, (182299/500000)⟩⟩, ⟨.polynomial 67, [100, 26, 96], ⟨148, true, (16309/50000)⟩⟩, ⟨.polynomial 68, [99, 31, 97], ⟨158, true, (346599/1000000)⟩⟩, ⟨.polynomial 69, [41, 34, 97], ⟨169, true, (31963/100000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (31963/100000)⟩, ⟨158, true, (346599/1000000)⟩, ⟨148, true, (16309/50000)⟩, ⟨389, true, (182299/500000)⟩, ⟨378, true, (57789/200000)⟩, ⟨139, true, (342491/1000000)⟩, ⟨349, true, (38567/100000)⟩, ⟨347, true, (324751/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨169, true, (31963/100000)⟩, ⟨158, true, (346599/1000000)⟩, ⟨148, true, (16309/50000)⟩, ⟨389, true, (182299/500000)⟩, ⟨378, true, (57789/200000)⟩, ⟨139, true, (342491/1000000)⟩, ⟨349, true, (38567/100000)⟩, ⟨347, true, (324751/1000000)⟩, ⟨128, true, (113389/250000)⟩, ⟨259, true, (300851/1000000)⟩, ⟨258, true, (33627/100000)⟩, ⟨239, true, (353711/1000000)⟩, ⟨89, true, (5069/12500)⟩, ⟨69, true, (32829/100000)⟩, ⟨58, true, (208499/500000)⟩, ⟨14, true, (75239/250000)⟩, ⟨45, true, (19779/62500)⟩, ⟨39, true, (416907/1000000)⟩, ⟨28, true, (33243/100000)⟩, ⟨25, true, (66239/200000)⟩, ⟨67, true, (135819/1000000)⟩, ⟨37, true, (56109/250000)⟩, ⟨27, true, (29039/200000)⟩, ⟨126, true, (231709/1000000)⟩, ⟨17, true, (28739/250000)⟩, ⟨567, true, (54827/500000)⟩, ⟨578, true, (160599/1000000)⟩, ⟨457, true, (4077/31250)⟩, ⟨179, true, (7597/62500)⟩, ⟨467, true, (138751/1000000)⟩, ⟨146, true, (18473/50000)⟩, ⟨167, true, (52539/500000)⟩, ⟨456, true, (70817/500000)⟩, ⟨269, false, (568883/1000000)⟩, ⟨15, true, (55711/500000)⟩, ⟨129, true, (136261/1000000)⟩, ⟨38, true, (292459/1000000)⟩, ⟨149, true, (121453/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨347, false, (64741/100000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 30, 32, 33, 34, 35, 38, 39, 42, 44, 45, 46, 47, 51, 61, 63, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 4, [97, 82, 18, 35, 54], ⟨29, true, (13173/100000)⟩⟩, ⟨.polynomial 72, [73, 38, 72, 3, 43], ⟨489, true, (27209/200000)⟩⟩, ⟨.polynomial 86, [18, 69, 36, 73, 44], ⟨59, true, (130043/1000000)⟩⟩, ⟨.polynomial 73, [75, 70, 74, 4, 45], ⟨589, true, (133603/1000000)⟩⟩, ⟨.polynomial 8, [101, 85, 19, 47, 60], ⟨13, true, (16959/100000)⟩⟩, ⟨.polynomial 87, [102, 7, 20, 13, 61], ⟨18, true, (95259/500000)⟩⟩, ⟨.polynomial 9, [87, 73, 11, 79, 56], ⟨149, true, (61123/500000)⟩⟩, ⟨.polynomial 74, [21, 91, 100, 17, 71], ⟨568, true, (122461/1000000)⟩⟩]
def state23 : List Endpoint := [⟨568, true, (122461/1000000)⟩, ⟨149, true, (61123/500000)⟩, ⟨18, true, (95259/500000)⟩, ⟨13, true, (16959/100000)⟩, ⟨589, true, (133603/1000000)⟩, ⟨59, true, (130043/1000000)⟩, ⟨489, true, (27209/200000)⟩, ⟨29, true, (13173/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [101, 90, 20, 92, 72], ⟨689, true, (2793/15625)⟩⟩, ⟨.polynomial 75, [92, 0, 91, 74, 42], ⟨789, true, (5707/40000)⟩⟩, ⟨.polynomial 88, [17, 7, 84, 26, 16, 105, 72], ⟨479, true, (61359/500000)⟩⟩, ⟨.polynomial 76, [78, 107, 4, 106, 82, 35, 53], ⟨79, true, (20071/200000)⟩⟩, ⟨.polynomial 17, [93, 30, 27, 102, 7, 98, 66], ⟨34, true, (367/1000)⟩⟩, ⟨.polynomial 78, [88, 31, 26, 103, 30, 97, 66], ⟨36, true, (114947/1000000)⟩⟩, ⟨.polynomial 89, [14, 104, 89, 22, 19, 98, 67], ⟨136, true, (23801/200000)⟩⟩, ⟨.polynomial 79, [104, 0, 47, 58, 102, 93, 66], ⟨256, true, (15739/125000)⟩⟩]
def state24 : List Endpoint := [⟨256, true, (15739/125000)⟩, ⟨136, true, (23801/200000)⟩, ⟨36, true, (114947/1000000)⟩, ⟨34, true, (367/1000)⟩, ⟨79, true, (20071/200000)⟩, ⟨479, true, (61359/500000)⟩, ⟨789, true, (5707/40000)⟩, ⟨689, true, (2793/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [100, 33, 109, 27, 34, 91, 63], ⟨26, true, (149289/1000000)⟩⟩, ⟨.polynomial 19, [87, 20, 83, 23, 19, 91, 65], ⟨478, true, (72543/500000)⟩⟩, ⟨.polynomial 90, [115, 87, 12, 105, 36, 48, 72], ⟨46, true, (4473/25000)⟩⟩, ⟨.polynomial 21, [117, 46, 57, 115, 38, 26, 81], ⟨247, true, (1987/12500)⟩⟩, ⟨.polynomial 23, [38, 48, 102, 44, 19, 86, 78], ⟨127, true, (30627/200000)⟩⟩, ⟨.polynomial 91, [57, 49, 24, 45, 38, 87, 79], ⟨137, true, (134399/1000000)⟩⟩, ⟨.polynomial 25, [114, 53, 110, 99, 65, 51, 73], ⟨267, true, (134791/1000000)⟩⟩, ⟨.polynomial 80, [104, 116, 38, 99, 18, 92, 86], ⟨168, true, (129157/1000000)⟩⟩]
def state25 : List Endpoint := [⟨168, true, (129157/1000000)⟩, ⟨267, true, (134791/1000000)⟩, ⟨137, true, (134399/1000000)⟩, ⟨127, true, (30627/200000)⟩, ⟨247, true, (1987/12500)⟩, ⟨46, true, (4473/25000)⟩, ⟨478, true, (72543/500000)⟩, ⟨26, true, (149289/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [11, 90, 39, 28, 19, 6, 75], ⟨78, true, (166377/1000000)⟩⟩, ⟨.polynomial 30, [8, 118, 109], ⟨28, true, (335289/1000000)⟩⟩, ⟨.polynomial 92, [12, 7, 106], ⟨34, true, (386867/1000000)⟩⟩, ⟨.polynomial 81, [13, 120, 103], ⟨38, true, (300947/1000000)⟩⟩, ⟨.polynomial 93, [49, 16, 102], ⟨39, true, (417791/1000000)⟩⟩, ⟨.polynomial 32, [125, 17, 18], ⟨49, true, (316073/1000000)⟩⟩, ⟨.polynomial 33, [125, 5, 56], ⟨58, true, (52497/125000)⟩⟩, ⟨.polynomial 82, [51, 19, 96], ⟨69, true, (164587/500000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (164587/500000)⟩, ⟨58, true, (52497/125000)⟩, ⟨49, true, (316073/1000000)⟩, ⟨39, true, (417791/1000000)⟩, ⟨38, true, (300947/1000000)⟩, ⟨34, true, (386867/1000000)⟩, ⟨28, true, (335289/1000000)⟩, ⟨78, true, (166377/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [7, 20, 22], ⟨89, true, (409407/1000000)⟩⟩, ⟨.polynomial 36, [17, 117, 25], ⟨258, true, (341373/1000000)⟩⟩, ⟨.polynomial 94, [57, 118, 10], ⟨128, true, (226933/500000)⟩⟩, ⟨.polynomial 43, [105, 17, 101], ⟨148, true, (165543/500000)⟩⟩, ⟨.polynomial 44, [36, 69], ⟨129, true, (70943/500000)⟩⟩, ⟨.polynomial 83, [52, 97], ⟨15, true, (112211/1000000)⟩⟩, ⟨.polynomial 47, [45, 90], ⟨357, true, (88991/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [103, 123, 132, 22, 38, 92], ⟨269, false, (56697/100000)⟩⟩]
def state27 : List Endpoint := [⟨269, false, (56697/100000)⟩, ⟨357, true, (88991/500000)⟩, ⟨15, true, (112211/1000000)⟩, ⟨129, true, (70943/500000)⟩, ⟨148, true, (165543/500000)⟩, ⟨128, true, (226933/500000)⟩, ⟨258, true, (341373/1000000)⟩, ⟨89, true, (409407/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨269, false, (56697/100000)⟩, ⟨357, true, (88991/500000)⟩, ⟨15, true, (112211/1000000)⟩, ⟨129, true, (70943/500000)⟩, ⟨148, true, (165543/500000)⟩, ⟨128, true, (226933/500000)⟩, ⟨258, true, (341373/1000000)⟩, ⟨89, true, (409407/1000000)⟩, ⟨69, true, (164587/500000)⟩, ⟨58, true, (52497/125000)⟩, ⟨49, true, (316073/1000000)⟩, ⟨39, true, (417791/1000000)⟩, ⟨38, true, (300947/1000000)⟩, ⟨34, true, (386867/1000000)⟩, ⟨28, true, (335289/1000000)⟩, ⟨78, true, (166377/1000000)⟩, ⟨168, true, (129157/1000000)⟩, ⟨267, true, (134791/1000000)⟩, ⟨137, true, (134399/1000000)⟩, ⟨127, true, (30627/200000)⟩, ⟨247, true, (1987/12500)⟩, ⟨478, true, (72543/500000)⟩, ⟨26, true, (149289/1000000)⟩, ⟨256, true, (15739/125000)⟩, ⟨136, true, (23801/200000)⟩, ⟨36, true, (114947/1000000)⟩, ⟨79, true, (20071/200000)⟩, ⟨479, true, (61359/500000)⟩, ⟨149, true, (61123/500000)⟩, ⟨13, true, (16959/100000)⟩, ⟨589, true, (133603/1000000)⟩, ⟨489, true, (27209/200000)⟩, ⟨169, true, (31963/100000)⟩, ⟨349, true, (38567/100000)⟩, ⟨347, true, (324751/1000000)⟩, ⟨259, true, (300851/1000000)⟩, ⟨239, true, (353711/1000000)⟩, ⟨14, true, (75239/250000)⟩, ⟨45, true, (19779/62500)⟩, ⟨25, true, (66239/200000)⟩, ⟨67, true, (135819/1000000)⟩, ⟨37, true, (56109/250000)⟩, ⟨27, true, (29039/200000)⟩, ⟨17, true, (28739/250000)⟩, ⟨567, true, (54827/500000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨347, false, (64741/100000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨149, false, (11557/25000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 33, 35, 36, 38, 40, 46, 47, 49, 51, 55, 56, 59, 60, 61, 62, 64, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 91, 99, 22, 38, 95, 79], ⟨456, true, (71273/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [72, 92, 100, 23, 10, 7], ⟨568, true, (4951/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 93, 101, 24, 45, 21, 75], ⟨167, true, (21269/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [74, 94, 102, 25, 10, 92], ⟨689, true, (22423/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [73, 5, 105, 45, 72, 60], ⟨378, false, (238151/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [73, 88, 104, 30, 42, 93, 9], ⟨146, true, (186133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [74, 89, 105, 31, 108, 40, 27], ⟨467, true, (35519/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 90, 106, 32, 17, 40, 38], ⟨469, true, (829/4000)⟩⟩]
def state28 : List Endpoint := [⟨469, true, (829/4000)⟩, ⟨467, true, (35519/250000)⟩, ⟨146, true, (186133/500000)⟩, ⟨378, false, (238151/500000)⟩, ⟨689, true, (22423/125000)⟩, ⟨167, true, (21269/200000)⟩, ⟨568, true, (4951/40000)⟩, ⟨456, true, (71273/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [74, 35, 34, 110, 107, 84, 4], ⟨678, true, (25759/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [57, 53, 49, 110, 109, 83, 41], ⟨179, true, (61533/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 82, 36, 50, 48, 9, 88], ⟨457, true, (32861/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [58, 83, 37, 51, 20, 9, 41], ⟨578, true, (166887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [76, 99, 105, 109, 104, 13, 1], ⟨567, true, (110521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [76, 90, 32, 33, 48, 91, 87], ⟨579, true, (57537/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [76, 41, 104, 34, 117, 51, 114], ⟨17, true, (57591/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 87, 105, 32, 104, 11], ⟨789, true, (143261/1000000)⟩⟩]
def state29 : List Endpoint := [⟨789, true, (143261/1000000)⟩, ⟨17, true, (57591/500000)⟩, ⟨579, true, (57537/500000)⟩, ⟨567, true, (110521/1000000)⟩, ⟨578, true, (166887/1000000)⟩, ⟨457, true, (32861/250000)⟩, ⟨179, true, (61533/500000)⟩, ⟨678, true, (25759/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [74, 10, 40, 103, 71, 69], ⟨169, false, (23431/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [63, 10, 101, 104, 46, 54, 2], ⟨16, true, (9613/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 9, 101, 102, 122, 60, 32], ⟨26, true, (150499/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [14, 10, 102, 103, 69, 38, 24], ⟨126, true, (239081/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [72, 93, 8, 95, 59, 123, 34], ⟨27, true, (73597/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [4, 93, 11, 18, 71, 118, 57], ⟨237, true, (169861/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [73, 6, 12, 95, 51, 34, 33], ⟨37, true, (226471/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [74, 7, 13, 96, 5, 122, 31], ⟨67, true, (137457/1000000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (137457/1000000)⟩, ⟨37, true, (226471/1000000)⟩, ⟨237, true, (169861/1000000)⟩, ⟨27, true, (73597/500000)⟩, ⟨126, true, (239081/1000000)⟩, ⟨26, true, (150499/1000000)⟩, ⟨16, true, (9613/62500)⟩, ⟨169, false, (23431/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨67, true, (137457/1000000)⟩, ⟨37, true, (226471/1000000)⟩, ⟨237, true, (169861/1000000)⟩, ⟨27, true, (73597/500000)⟩, ⟨126, true, (239081/1000000)⟩, ⟨26, true, (150499/1000000)⟩, ⟨789, true, (143261/1000000)⟩, ⟨17, true, (57591/500000)⟩, ⟨579, true, (57537/500000)⟩, ⟨567, true, (110521/1000000)⟩, ⟨578, true, (166887/1000000)⟩, ⟨457, true, (32861/250000)⟩, ⟨179, true, (61533/500000)⟩, ⟨678, true, (25759/250000)⟩, ⟨469, true, (829/4000)⟩, ⟨467, true, (35519/250000)⟩, ⟨146, true, (186133/500000)⟩, ⟨689, true, (22423/125000)⟩, ⟨167, true, (21269/200000)⟩, ⟨568, true, (4951/40000)⟩, ⟨456, true, (71273/500000)⟩, ⟨269, false, (56697/100000)⟩, ⟨15, true, (112211/1000000)⟩, ⟨129, true, (70943/500000)⟩, ⟨148, true, (165543/500000)⟩, ⟨38, true, (300947/1000000)⟩, ⟨34, true, (386867/1000000)⟩, ⟨78, true, (166377/1000000)⟩, ⟨168, true, (129157/1000000)⟩, ⟨137, true, (134399/1000000)⟩, ⟨256, true, (15739/125000)⟩, ⟨79, true, (20071/200000)⟩, ⟨149, true, (61123/500000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 36, 37, 39, 40, 42, 47, 50, 52, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 52, [3, 87, 78], ⟨25, true, (166597/500000)⟩⟩, ⟨.polynomial 53, [6, 86, 78], ⟨28, true, (336499/1000000)⟩⟩, ⟨.polynomial 54, [3, 33, 69], ⟨39, true, (209913/500000)⟩⟩, ⟨.polynomial 55, [91, 90, 14], ⟨45, true, (79361/250000)⟩⟩, ⟨.polynomial 56, [92, 11, 67], ⟨14, true, (150591/500000)⟩⟩, ⟨.polynomial 57, [92, 32, 15], ⟨58, true, (53283/125000)⟩⟩, ⟨.polynomial 58, [6, 37, 64], ⟨69, true, (82703/250000)⟩⟩, ⟨.polynomial 84, [34, 38, 13], ⟨89, true, (409993/1000000)⟩⟩]
def state31 : List Endpoint := [⟨89, true, (409993/1000000)⟩, ⟨69, true, (82703/250000)⟩, ⟨58, true, (53283/125000)⟩, ⟨14, true, (150591/500000)⟩, ⟨45, true, (79361/250000)⟩, ⟨39, true, (209913/500000)⟩, ⟨28, true, (336499/1000000)⟩, ⟨25, true, (166597/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [10, 84, 75], ⟨239, true, (355861/1000000)⟩⟩, ⟨.polynomial 60, [39, 86, 28], ⟨258, true, (342687/1000000)⟩⟩, ⟨.polynomial 61, [88, 86, 18], ⟨259, true, (150537/500000)⟩⟩, ⟨.polynomial 85, [15, 88, 39], ⟨128, true, (230619/500000)⟩⟩, ⟨.polynomial 62, [85, 82, 27], ⟨347, true, (82019/250000)⟩⟩, ⟨.polynomial 63, [86, 81, 27], ⟨349, true, (1573/4000)⟩⟩, ⟨.polynomial 64, [43, 81, 26], ⟨139, true, (70093/200000)⟩⟩, ⟨.polynomial 65, [85, 84, 28], ⟨378, true, (72259/250000)⟩⟩]
def state32 : List Endpoint := [⟨378, true, (72259/250000)⟩, ⟨139, true, (70093/200000)⟩, ⟨349, true, (1573/4000)⟩, ⟨347, true, (82019/250000)⟩, ⟨128, true, (230619/500000)⟩, ⟨259, true, (150537/500000)⟩, ⟨258, true, (342687/1000000)⟩, ⟨239, true, (355861/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [85, 84, 33], ⟨389, true, (45673/125000)⟩⟩, ⟨.polynomial 68, [78, 27, 76], ⟨158, true, (352887/1000000)⟩⟩, ⟨.polynomial 69, [36, 30, 76], ⟨169, true, (322411/1000000)⟩⟩, ⟨.polynomial 4, [108, 94, 17, 42, 66], ⟨29, true, (26933/200000)⟩⟩, ⟨.polynomial 72, [85, 52, 84, 44, 56], ⟨489, true, (137777/1000000)⟩⟩, ⟨.polynomial 86, [17, 81, 43, 85, 57], ⟨59, true, (130581/1000000)⟩⟩, ⟨.polynomial 73, [87, 82, 86, 4, 58], ⟨589, true, (67757/500000)⟩⟩, ⟨.polynomial 8, [112, 97, 18, 60, 72], ⟨13, true, (84831/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (84831/500000)⟩, ⟨589, true, (67757/500000)⟩, ⟨59, true, (130581/1000000)⟩, ⟨489, true, (137777/1000000)⟩, ⟨29, true, (26933/200000)⟩, ⟨169, true, (322411/1000000)⟩, ⟨158, true, (352887/1000000)⟩, ⟨389, true, (45673/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 87, [113, 48, 19, 12, 73], ⟨18, true, (96899/500000)⟩⟩, ⟨.polynomial 9, [99, 85, 10, 91, 68], ⟨149, true, (123377/1000000)⟩⟩, ⟨.polynomial 74, [20, 103, 111, 16, 83], ⟨568, true, (12501/100000)⟩⟩, ⟨.polynomial 12, [112, 102, 19, 104, 84], ⟨689, true, (179479/1000000)⟩⟩, ⟨.polynomial 75, [104, 0, 103, 86, 49], ⟨789, true, (35819/250000)⟩⟩, ⟨.polynomial 88, [16, 7, 96, 25, 15, 116, 84], ⟨479, true, (124321/1000000)⟩⟩, ⟨.polynomial 76, [90, 118, 4, 117, 94, 37, 66], ⟨79, true, (100767/1000000)⟩⟩, ⟨.polynomial 78, [99, 29, 24, 113, 28, 108, 77], ⟨36, true, (115961/1000000)⟩⟩]
def state34 : List Endpoint := [⟨36, true, (115961/1000000)⟩, ⟨79, true, (100767/1000000)⟩, ⟨479, true, (124321/1000000)⟩, ⟨789, true, (35819/250000)⟩, ⟨689, true, (179479/1000000)⟩, ⟨568, true, (12501/100000)⟩, ⟨149, true, (123377/1000000)⟩, ⟨18, true, (96899/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 89, [13, 114, 100, 20, 17, 109, 78], ⟨136, true, (30243/250000)⟩⟩, ⟨.polynomial 79, [114, 0, 53, 70, 112, 104, 77], ⟨256, true, (25319/200000)⟩⟩, ⟨.polynomial 18, [111, 31, 119, 25, 32, 102, 74], ⟨26, true, (6021/40000)⟩⟩, ⟨.polynomial 19, [98, 18, 94, 21, 59, 102, 76], ⟨478, true, (47/320)⟩⟩, ⟨.polynomial 90, [125, 98, 11, 115, 34, 52, 83], ⟨46, true, (182221/1000000)⟩⟩, ⟨.polynomial 21, [127, 48, 70, 125, 36, 24, 92], ⟨247, true, (16107/100000)⟩⟩, ⟨.polynomial 23, [36, 50, 113, 45, 18, 97, 89], ⟨127, true, (154793/1000000)⟩⟩, ⟨.polynomial 91, [64, 51, 22, 46, 36, 98, 90], ⟨137, true, (17079/125000)⟩⟩]
def state35 : List Endpoint := [⟨137, true, (17079/125000)⟩, ⟨127, true, (154793/1000000)⟩, ⟨247, true, (16107/100000)⟩, ⟨46, true, (182221/1000000)⟩, ⟨478, true, (47/320)⟩, ⟨26, true, (6021/40000)⟩, ⟨256, true, (25319/200000)⟩, ⟨136, true, (30243/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨137, true, (17079/125000)⟩, ⟨127, true, (154793/1000000)⟩, ⟨247, true, (16107/100000)⟩, ⟨46, true, (182221/1000000)⟩, ⟨478, true, (47/320)⟩, ⟨26, true, (6021/40000)⟩, ⟨256, true, (25319/200000)⟩, ⟨36, true, (115961/1000000)⟩, ⟨79, true, (100767/1000000)⟩, ⟨479, true, (124321/1000000)⟩, ⟨789, true, (35819/250000)⟩, ⟨568, true, (12501/100000)⟩, ⟨149, true, (123377/1000000)⟩, ⟨13, true, (84831/500000)⟩, ⟨589, true, (67757/500000)⟩, ⟨489, true, (137777/1000000)⟩, ⟨29, true, (26933/200000)⟩, ⟨169, true, (322411/1000000)⟩, ⟨378, true, (72259/250000)⟩, ⟨349, true, (1573/4000)⟩, ⟨347, true, (82019/250000)⟩, ⟨259, true, (150537/500000)⟩, ⟨14, true, (150591/500000)⟩, ⟨45, true, (79361/250000)⟩, ⟨25, true, (166597/500000)⟩, ⟨67, true, (137457/1000000)⟩, ⟨37, true, (226471/1000000)⟩, ⟨27, true, (73597/500000)⟩, ⟨126, true, (239081/1000000)⟩, ⟨17, true, (57591/500000)⟩, ⟨567, true, (110521/1000000)⟩, ⟨578, true, (166887/1000000)⟩, ⟨467, true, (35519/250000)⟩, ⟨167, true, (21269/200000)⟩, ⟨269, false, (56697/100000)⟩, ⟨34, true, (386867/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 24, 26, 27, 29, 35, 36, 39, 40, 41, 43, 44, 47, 49, 50, 55, 58, 61, 66, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 25, [86, 33, 82, 72, 40, 32, 46], ⟨267, true, (27251/200000)⟩⟩, ⟨.polynomial 80, [77, 88, 23, 72, 14, 65, 59], ⟨168, true, (12919/100000)⟩⟩, ⟨.polynomial 28, [37, 63, 24, 20, 15, 6, 48], ⟨78, true, (21119/125000)⟩⟩, ⟨.polynomial 30, [8, 90, 82], ⟨28, true, (13461/40000)⟩⟩, ⟨.polynomial 92, [11, 7, 79], ⟨34, true, (195591/500000)⟩⟩, ⟨.polynomial 81, [12, 92, 76], ⟨38, true, (301961/1000000)⟩⟩, ⟨.polynomial 93, [32, 14, 75], ⟨39, true, (210119/500000)⟩⟩, ⟨.polynomial 32, [97, 15, 16], ⟨49, true, (39761/125000)⟩⟩]
def state36 : List Endpoint := [⟨49, true, (39761/125000)⟩, ⟨39, true, (210119/500000)⟩, ⟨38, true, (301961/1000000)⟩, ⟨34, true, (195591/500000)⟩, ⟨28, true, (13461/40000)⟩, ⟨78, true, (21119/125000)⟩, ⟨168, true, (12919/100000)⟩, ⟨267, true, (27251/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 33, [97, 5, 39], ⟨58, true, (428839/1000000)⟩⟩, ⟨.polynomial 82, [34, 17, 69], ⟨69, true, (41403/125000)⟩⟩, ⟨.polynomial 34, [7, 18, 20], ⟨89, true, (82599/200000)⟩⟩, ⟨.polynomial 36, [17, 90, 22], ⟨258, true, (68921/200000)⟩⟩, ⟨.polynomial 94, [40, 91, 10], ⟨128, true, (461271/1000000)⟩⟩, ⟨.polynomial 40, [59, 13, 78], ⟨347, false, (32303/50000)⟩⟩, ⟨.polynomial 43, [79, 18, 75], ⟨148, true, (2663/8000)⟩⟩, ⟨.polynomial 44, [32, 49], ⟨129, true, (143723/1000000)⟩⟩]
def state37 : List Endpoint := [⟨129, true, (143723/1000000)⟩, ⟨148, true, (2663/8000)⟩, ⟨347, false, (32303/50000)⟩, ⟨128, true, (461271/1000000)⟩, ⟨258, true, (68921/200000)⟩, ⟨89, true, (82599/200000)⟩, ⟨69, true, (41403/125000)⟩, ⟨58, true, (428839/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 83, [38, 71], ⟨15, true, (22459/200000)⟩⟩, ⟨.polynomial 47, [37, 64], ⟨357, true, (44951/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [77, 97, 105, 23, 34, 66], ⟨269, false, (566493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 98, 106, 24, 42, 102, 86], ⟨456, true, (28541/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [79, 99, 107, 25, 11, 8], ⟨568, true, (125741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [80, 100, 108, 26, 50, 22, 82], ⟨167, true, (26663/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [81, 101, 109, 27, 11, 99], ⟨689, true, (179967/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [80, 5, 112, 49, 79, 67], ⟨378, false, (476073/1000000)⟩⟩]
def state38 : List Endpoint := [⟨378, false, (476073/1000000)⟩, ⟨689, true, (179967/1000000)⟩, ⟨167, true, (26663/250000)⟩, ⟨568, true, (125741/1000000)⟩, ⟨456, true, (28541/200000)⟩, ⟨269, false, (566493/1000000)⟩, ⟨357, true, (44951/250000)⟩, ⟨15, true, (22459/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [80, 95, 111, 31, 46, 100, 9], ⟨146, true, (11651/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [81, 96, 112, 32, 115, 45, 29], ⟨467, true, (143091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [82, 97, 113, 33, 18, 45, 41], ⟨469, true, (104999/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [81, 36, 35, 117, 114, 91, 4], ⟨678, true, (1611/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [66, 58, 53, 117, 116, 90, 45], ⟨179, true, (24687/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [66, 89, 37, 54, 52, 9, 95], ⟨457, true, (65817/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [67, 90, 38, 55, 21, 9, 44], ⟨578, true, (169823/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [83, 106, 112, 116, 111, 13, 1], ⟨567, true, (110807/1000000)⟩⟩]
def state39 : List Endpoint := [⟨567, true, (110807/1000000)⟩, ⟨578, true, (169823/1000000)⟩, ⟨457, true, (65817/500000)⟩, ⟨179, true, (24687/200000)⟩, ⟨678, true, (1611/15625)⟩, ⟨469, true, (104999/500000)⟩, ⟨467, true, (143091/1000000)⟩, ⟨146, true, (11651/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [83, 97, 33, 34, 53, 98, 94], ⟨579, true, (115097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [83, 42, 111, 35, 124, 55, 121], ⟨17, true, (57603/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 94, 112, 33, 111, 11], ⟨789, true, (143477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [21, 9, 107, 110, 48, 57, 1], ⟨16, true, (77019/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 8, 107, 108, 128, 63, 32], ⟨26, true, (75579/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [13, 9, 108, 109, 77, 38, 24], ⟨126, true, (120781/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [80, 99, 7, 101, 62, 129, 34], ⟨27, true, (147559/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [80, 4, 10, 100, 52, 33, 32], ⟨37, true, (113551/500000)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (113551/500000)⟩, ⟨27, true, (147559/1000000)⟩, ⟨126, true, (120781/500000)⟩, ⟨26, true, (75579/500000)⟩, ⟨16, true, (77019/500000)⟩, ⟨789, true, (143477/1000000)⟩, ⟨17, true, (57603/500000)⟩, ⟨579, true, (115097/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨37, true, (113551/500000)⟩, ⟨27, true, (147559/1000000)⟩, ⟨126, true, (120781/500000)⟩, ⟨26, true, (75579/500000)⟩, ⟨16, true, (77019/500000)⟩, ⟨789, true, (143477/1000000)⟩, ⟨17, true, (57603/500000)⟩, ⟨579, true, (115097/1000000)⟩, ⟨567, true, (110807/1000000)⟩, ⟨578, true, (169823/1000000)⟩, ⟨457, true, (65817/500000)⟩, ⟨179, true, (24687/200000)⟩, ⟨678, true, (1611/15625)⟩, ⟨469, true, (104999/500000)⟩, ⟨467, true, (143091/1000000)⟩, ⟨146, true, (11651/31250)⟩, ⟨689, true, (179967/1000000)⟩, ⟨167, true, (26663/250000)⟩, ⟨568, true, (125741/1000000)⟩, ⟨456, true, (28541/200000)⟩, ⟨269, false, (566493/1000000)⟩, ⟨15, true, (22459/200000)⟩, ⟨129, true, (143723/1000000)⟩, ⟨148, true, (2663/8000)⟩, ⟨69, true, (41403/125000)⟩, ⟨38, true, (301961/1000000)⟩, ⟨34, true, (195591/500000)⟩, ⟨78, true, (21119/125000)⟩, ⟨168, true, (12919/100000)⟩, ⟨137, true, (17079/125000)⟩, ⟨256, true, (25319/200000)⟩, ⟨79, true, (100767/1000000)⟩, ⟨149, true, (123377/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 30, 34, 35, 37, 38, 40, 46, 48, 52, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [38, 5, 11, 58, 4, 84, 24], ⟨67, true, (689/5000)⟩⟩, ⟨.polynomial 52, [2, 87, 78], ⟨25, true, (333559/1000000)⟩⟩, ⟨.polynomial 53, [5, 86, 78], ⟨28, true, (168579/500000)⟩⟩, ⟨.polynomial 54, [3, 34, 69], ⟨39, true, (420869/1000000)⟩⟩, ⟨.polynomial 55, [91, 90, 14], ⟨45, true, (158817/500000)⟩⟩, ⟨.polynomial 56, [92, 11, 67], ⟨14, true, (150603/500000)⟩⟩, ⟨.polynomial 57, [92, 33, 15], ⟨58, true, (17271/40000)⟩⟩, ⟨.polynomial 58, [6, 38, 64], ⟨69, true, (331567/1000000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (331567/1000000)⟩, ⟨58, true, (17271/40000)⟩, ⟨14, true, (150603/500000)⟩, ⟨45, true, (158817/500000)⟩, ⟨39, true, (420869/1000000)⟩, ⟨28, true, (168579/500000)⟩, ⟨25, true, (333559/1000000)⟩, ⟨67, true, (689/5000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 84, [35, 39, 13], ⟨89, true, (103299/250000)⟩⟩, ⟨.polynomial 60, [39, 85, 27], ⟨258, true, (43167/125000)⟩⟩, ⟨.polynomial 61, [87, 85, 17], ⟨259, true, (301097/1000000)⟩⟩, ⟨.polynomial 85, [13, 87, 39], ⟨128, true, (57969/125000)⟩⟩, ⟨.polynomial 62, [84, 81, 26], ⟨347, true, (329091/1000000)⟩⟩, ⟨.polynomial 63, [85, 80, 26], ⟨349, true, (197999/500000)⟩⟩, ⟨.polynomial 64, [43, 80, 25], ⟨139, true, (353067/1000000)⟩⟩, ⟨.polynomial 65, [84, 83, 27], ⟨378, true, (18069/62500)⟩⟩]
def state42 : List Endpoint := [⟨378, true, (18069/62500)⟩, ⟨139, true, (353067/1000000)⟩, ⟨349, true, (197999/500000)⟩, ⟨347, true, (329091/1000000)⟩, ⟨128, true, (57969/125000)⟩, ⟨259, true, (301097/1000000)⟩, ⟨258, true, (43167/125000)⟩, ⟨89, true, (103299/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 66, [84, 83, 32], ⟨389, true, (365967/1000000)⟩⟩, ⟨.polynomial 68, [77, 26, 75], ⟨158, true, (355823/1000000)⟩⟩, ⟨.polynomial 69, [35, 29, 75], ⟨169, true, (323087/1000000)⟩⟩, ⟨.polynomial 4, [107, 93, 16, 41, 65], ⟨29, true, (847/6250)⟩⟩, ⟨.polynomial 72, [84, 52, 83, 43, 56], ⟨489, true, (17333/125000)⟩⟩, ⟨.polynomial 86, [16, 80, 42, 84, 57], ⟨59, true, (16333/125000)⟩⟩, ⟨.polynomial 73, [86, 81, 85, 4, 58], ⟨589, true, (68203/500000)⟩⟩, ⟨.polynomial 8, [111, 96, 17, 60, 71], ⟨13, true, (169669/1000000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (169669/1000000)⟩, ⟨589, true, (68203/500000)⟩, ⟨59, true, (16333/125000)⟩, ⟨489, true, (17333/125000)⟩, ⟨29, true, (847/6250)⟩, ⟨169, true, (323087/1000000)⟩, ⟨158, true, (355823/1000000)⟩, ⟨389, true, (365967/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 87, [112, 47, 18, 12, 72], ⟨18, true, (38973/200000)⟩⟩, ⟨.polynomial 9, [98, 84, 10, 90, 67], ⟨149, true, (61873/500000)⟩⟩, ⟨.polynomial 74, [19, 102, 110, 16, 82], ⟨568, true, (126337/1000000)⟩⟩, ⟨.polynomial 12, [111, 101, 18, 103, 83], ⟨689, true, (9/50)⟩⟩, ⟨.polynomial 75, [103, 0, 102, 85, 48], ⟨789, true, (71741/500000)⟩⟩, ⟨.polynomial 88, [16, 7, 95, 24, 15, 115, 83], ⟨479, true, (24963/200000)⟩⟩, ⟨.polynomial 76, [89, 117, 4, 116, 93, 36, 66], ⟨79, true, (100887/1000000)⟩⟩, ⟨.polynomial 78, [98, 28, 23, 112, 27, 107, 76], ⟨36, true, (116223/1000000)⟩⟩]
def state44 : List Endpoint := [⟨36, true, (116223/1000000)⟩, ⟨79, true, (100887/1000000)⟩, ⟨479, true, (24963/200000)⟩, ⟨789, true, (71741/500000)⟩, ⟨689, true, (9/50)⟩, ⟨568, true, (126337/1000000)⟩, ⟨149, true, (61873/500000)⟩, ⟨18, true, (38973/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 89, [13, 113, 99, 20, 17, 108, 77], ⟨136, true, (12159/100000)⟩⟩, ⟨.polynomial 79, [113, 0, 52, 70, 111, 103, 76], ⟨256, true, (7923/62500)⟩⟩, ⟨.polynomial 19, [96, 17, 92, 20, 57, 100, 74], ⟨478, true, (29513/200000)⟩⟩, ⟨.polynomial 90, [123, 96, 10, 113, 32, 50, 81], ⟨46, true, (182863/1000000)⟩⟩, ⟨.polynomial 21, [125, 46, 69, 123, 34, 23, 90], ⟨247, true, (161613/1000000)⟩⟩, ⟨.polynomial 23, [34, 48, 111, 43, 17, 95, 87], ⟨127, true, (155141/1000000)⟩⟩, ⟨.polynomial 91, [63, 49, 21, 44, 34, 96, 88], ⟨137, true, (27421/200000)⟩⟩, ⟨.polynomial 25, [122, 56, 118, 108, 76, 53, 82], ⟨267, true, (34169/250000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (34169/250000)⟩, ⟨137, true, (27421/200000)⟩, ⟨127, true, (155141/1000000)⟩, ⟨247, true, (161613/1000000)⟩, ⟨46, true, (182863/1000000)⟩, ⟨478, true, (29513/200000)⟩, ⟨256, true, (7923/62500)⟩, ⟨136, true, (12159/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨267, true, (34169/250000)⟩, ⟨137, true, (27421/200000)⟩, ⟨127, true, (155141/1000000)⟩, ⟨247, true, (161613/1000000)⟩, ⟨46, true, (182863/1000000)⟩, ⟨478, true, (29513/200000)⟩, ⟨256, true, (7923/62500)⟩, ⟨36, true, (116223/1000000)⟩, ⟨79, true, (100887/1000000)⟩, ⟨479, true, (24963/200000)⟩, ⟨789, true, (71741/500000)⟩, ⟨568, true, (126337/1000000)⟩, ⟨149, true, (61873/500000)⟩, ⟨13, true, (169669/1000000)⟩, ⟨589, true, (68203/500000)⟩, ⟨489, true, (17333/125000)⟩, ⟨29, true, (847/6250)⟩, ⟨169, true, (323087/1000000)⟩, ⟨378, true, (18069/62500)⟩, ⟨349, true, (197999/500000)⟩, ⟨347, true, (329091/1000000)⟩, ⟨259, true, (301097/1000000)⟩, ⟨14, true, (150603/500000)⟩, ⟨45, true, (158817/500000)⟩, ⟨28, true, (168579/500000)⟩, ⟨25, true, (333559/1000000)⟩, ⟨67, true, (689/5000)⟩, ⟨37, true, (113551/500000)⟩, ⟨27, true, (147559/1000000)⟩, ⟨126, true, (120781/500000)⟩, ⟨26, true, (75579/500000)⟩, ⟨17, true, (57603/500000)⟩, ⟨567, true, (110807/1000000)⟩, ⟨578, true, (169823/1000000)⟩, ⟨269, false, (566493/1000000)⟩, ⟨34, true, (195591/500000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨249, false, (13623/15625)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 24, 26, 27, 29, 34, 35, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 60, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 80, [75, 86, 22, 70, 13, 63, 57], ⟨168, true, (129193/1000000)⟩⟩, ⟨.polynomial 28, [36, 61, 23, 19, 14, 6, 46], ⟨78, true, (21197/125000)⟩⟩, ⟨.polynomial 92, [9, 6, 76], ⟨34, true, (196043/500000)⟩⟩, ⟨.polynomial 81, [10, 89, 73], ⟨38, true, (302223/1000000)⟩⟩, ⟨.polynomial 93, [31, 12, 72], ⟨39, true, (420989/1000000)⟩⟩, ⟨.polynomial 32, [94, 13, 14], ⟨49, true, (159351/500000)⟩⟩, ⟨.polynomial 33, [94, 4, 39], ⟨58, true, (432399/1000000)⟩⟩, ⟨.polynomial 82, [33, 15, 66], ⟨69, true, (331687/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (331687/1000000)⟩, ⟨58, true, (432399/1000000)⟩, ⟨49, true, (159351/500000)⟩, ⟨39, true, (420989/1000000)⟩, ⟨38, true, (302223/1000000)⟩, ⟨34, true, (196043/500000)⟩, ⟨78, true, (21197/125000)⟩, ⟨168, true, (129193/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [6, 16, 18], ⟨89, true, (82789/200000)⟩⟩, ⟨.polynomial 36, [15, 87, 20], ⟨258, true, (69221/200000)⟩⟩, ⟨.polynomial 94, [39, 88, 9], ⟨128, true, (92751/200000)⟩⟩, ⟨.polynomial 40, [56, 12, 75], ⟨347, false, (645587/1000000)⟩⟩, ⟨.polynomial 43, [76, 17, 72], ⟨148, true, (66713/200000)⟩⟩, ⟨.polynomial 44, [30, 47], ⟨129, true, (5767/40000)⟩⟩, ⟨.polynomial 83, [36, 68], ⟨15, true, (7019/62500)⟩⟩, ⟨.polynomial 47, [35, 61], ⟨357, true, (4509/25000)⟩⟩]
def state47 : List Endpoint := [⟨357, true, (4509/25000)⟩, ⟨15, true, (7019/62500)⟩, ⟨129, true, (5767/40000)⟩, ⟨148, true, (66713/200000)⟩, ⟨347, false, (645587/1000000)⟩, ⟨128, true, (92751/200000)⟩, ⟨258, true, (69221/200000)⟩, ⟨89, true, (82789/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [74, 94, 102, 46, 32, 63], ⟨269, false, (283177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 95, 103, 47, 40, 99, 83], ⟨456, true, (8921/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [76, 96, 104, 48, 11, 8], ⟨568, true, (31641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 97, 105, 49, 50, 21, 79], ⟨167, true, (13339/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [78, 98, 106, 50, 11, 96], ⟨689, true, (90061/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [77, 5, 109, 48, 76, 64], ⟨378, false, (238001/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [77, 92, 108, 29, 44, 97, 9], ⟨146, true, (93251/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [78, 93, 109, 30, 112, 43, 28], ⟨467, true, (35857/250000)⟩⟩]
def state48 : List Endpoint := [⟨467, true, (35857/250000)⟩, ⟨146, true, (93251/250000)⟩, ⟨378, false, (238001/500000)⟩, ⟨689, true, (90061/500000)⟩, ⟨167, true, (13339/125000)⟩, ⟨568, true, (31641/250000)⟩, ⟨456, true, (8921/62500)⟩, ⟨269, false, (283177/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [79, 94, 110, 31, 18, 43, 39], ⟨469, true, (52787/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [78, 34, 33, 114, 111, 88, 4], ⟨678, true, (51561/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [63, 58, 52, 114, 113, 87, 43], ⟨179, true, (30881/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [63, 86, 35, 53, 50, 9, 92], ⟨457, true, (65837/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [64, 87, 36, 54, 21, 9, 42], ⟨578, true, (34209/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [80, 103, 109, 113, 108, 13, 1], ⟨567, true, (110891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 94, 32, 33, 51, 95, 91], ⟨579, true, (1151/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [80, 40, 108, 34, 121, 53, 118], ⟨17, true, (14401/125000)⟩⟩]
def state49 : List Endpoint := [⟨17, true, (14401/125000)⟩, ⟨579, true, (1151/10000)⟩, ⟨567, true, (110891/1000000)⟩, ⟨578, true, (34209/200000)⟩, ⟨457, true, (65837/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨678, true, (51561/500000)⟩, ⟨469, true, (52787/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 91, 109, 32, 108, 11], ⟨789, true, (71769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [21, 9, 104, 107, 46, 55, 1], ⟨16, true, (154101/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [12, 8, 104, 105, 125, 62, 58], ⟨26, true, (75681/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [13, 9, 105, 106, 74, 37, 24], ⟨126, true, (24227/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [77, 96, 7, 98, 61, 126, 60], ⟨27, true, (18459/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [77, 4, 10, 97, 50, 33, 32], ⟨37, true, (28409/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [78, 5, 11, 98, 4, 124, 30], ⟨67, true, (137881/1000000)⟩⟩, ⟨.polynomial 52, [2, 127, 118], ⟨25, true, (41709/125000)⟩⟩]
def state50 : List Endpoint := [⟨25, true, (41709/125000)⟩, ⟨67, true, (137881/1000000)⟩, ⟨37, true, (28409/125000)⟩, ⟨27, true, (18459/125000)⟩, ⟨126, true, (24227/100000)⟩, ⟨26, true, (75681/500000)⟩, ⟨16, true, (154101/1000000)⟩, ⟨789, true, (71769/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨25, true, (41709/125000)⟩, ⟨67, true, (137881/1000000)⟩, ⟨37, true, (28409/125000)⟩, ⟨27, true, (18459/125000)⟩, ⟨126, true, (24227/100000)⟩, ⟨26, true, (75681/500000)⟩, ⟨789, true, (71769/500000)⟩, ⟨17, true, (14401/125000)⟩, ⟨579, true, (1151/10000)⟩, ⟨567, true, (110891/1000000)⟩, ⟨578, true, (34209/200000)⟩, ⟨457, true, (65837/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨678, true, (51561/500000)⟩, ⟨469, true, (52787/250000)⟩, ⟨467, true, (35857/250000)⟩, ⟨146, true, (93251/250000)⟩, ⟨689, true, (90061/500000)⟩, ⟨167, true, (13339/125000)⟩, ⟨568, true, (31641/250000)⟩, ⟨456, true, (8921/62500)⟩, ⟨269, false, (283177/500000)⟩, ⟨15, true, (7019/62500)⟩, ⟨129, true, (5767/40000)⟩, ⟨148, true, (66713/200000)⟩, ⟨38, true, (302223/1000000)⟩, ⟨34, true, (196043/500000)⟩, ⟨78, true, (21197/125000)⟩, ⟨168, true, (129193/1000000)⟩, ⟨137, true, (27421/200000)⟩, ⟨256, true, (7923/62500)⟩, ⟨79, true, (100887/1000000)⟩, ⟨149, true, (61873/500000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 36, 37, 38, 39, 41, 46, 48, 52, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [5, 82, 74], ⟨28, true, (168681/500000)⟩⟩, ⟨.polynomial 54, [3, 32, 65], ⟨39, true, (421159/1000000)⟩⟩, ⟨.polynomial 55, [87, 86, 13], ⟨45, true, (158837/500000)⟩⟩, ⟨.polynomial 56, [88, 10, 63], ⟨14, true, (37651/125000)⟩⟩, ⟨.polynomial 57, [88, 31, 14], ⟨58, true, (433621/1000000)⟩⟩, ⟨.polynomial 58, [6, 36, 60], ⟨69, true, (41471/125000)⟩⟩, ⟨.polynomial 84, [33, 37, 12], ⟨89, true, (414001/1000000)⟩⟩, ⟨.polynomial 60, [37, 81, 26], ⟨258, true, (86583/250000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (86583/250000)⟩, ⟨89, true, (414001/1000000)⟩, ⟨69, true, (41471/125000)⟩, ⟨58, true, (433621/1000000)⟩, ⟨14, true, (37651/125000)⟩, ⟨45, true, (158837/500000)⟩, ⟨39, true, (421159/1000000)⟩, ⟨28, true, (168681/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [83, 81, 16], ⟨259, true, (3011/10000)⟩⟩, ⟨.polynomial 85, [13, 83, 37], ⟨128, true, (464463/1000000)⟩⟩, ⟨.polynomial 62, [80, 77, 25], ⟨347, true, (82357/250000)⟩⟩, ⟨.polynomial 63, [81, 76, 25], ⟨349, true, (99287/250000)⟩⟩, ⟨.polynomial 64, [41, 76, 24], ⟨139, true, (353629/1000000)⟩⟩, ⟨.polynomial 65, [80, 79, 26], ⟨378, true, (144561/500000)⟩⟩, ⟨.polynomial 66, [80, 79, 31], ⟨389, true, (183061/500000)⟩⟩, ⟨.polynomial 68, [73, 25, 71], ⟨158, true, (71409/200000)⟩⟩]
def state52 : List Endpoint := [⟨158, true, (71409/200000)⟩, ⟨389, true, (183061/500000)⟩, ⟨378, true, (144561/500000)⟩, ⟨139, true, (353629/1000000)⟩, ⟨349, true, (99287/250000)⟩, ⟨347, true, (82357/250000)⟩, ⟨128, true, (464463/1000000)⟩, ⟨259, true, (3011/10000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 69, [34, 28, 71], ⟨169, true, (80809/250000)⟩⟩, ⟨.polynomial 4, [103, 89, 16, 40, 62], ⟨29, true, (67869/500000)⟩⟩, ⟨.polynomial 72, [80, 50, 79, 42, 53], ⟨489, true, (69493/500000)⟩⟩, ⟨.polynomial 86, [16, 76, 41, 80, 54], ⟨59, true, (130679/1000000)⟩⟩, ⟨.polynomial 73, [82, 77, 81, 4, 55], ⟨589, true, (68389/500000)⟩⟩, ⟨.polynomial 8, [107, 92, 17, 57, 67], ⟨13, true, (16967/100000)⟩⟩, ⟨.polynomial 87, [108, 46, 18, 12, 68], ⟨18, true, (12199/62500)⟩⟩, ⟨.polynomial 9, [94, 80, 10, 86, 64], ⟨149, true, (61913/500000)⟩⟩]
def state53 : List Endpoint := [⟨149, true, (61913/500000)⟩, ⟨18, true, (12199/62500)⟩, ⟨13, true, (16967/100000)⟩, ⟨589, true, (68389/500000)⟩, ⟨59, true, (130679/1000000)⟩, ⟨489, true, (69493/500000)⟩, ⟨29, true, (67869/500000)⟩, ⟨169, true, (80809/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 74, [19, 98, 106, 16, 78], ⟨568, true, (126799/1000000)⟩⟩, ⟨.polynomial 12, [107, 97, 18, 99, 79], ⟨689, true, (180131/1000000)⟩⟩, ⟨.polynomial 75, [99, 0, 98, 81, 47], ⟨789, true, (143539/1000000)⟩⟩, ⟨.polynomial 88, [16, 7, 91, 24, 15, 111, 79], ⟨479, true, (62499/500000)⟩⟩, ⟨.polynomial 76, [85, 113, 4, 112, 89, 35, 63], ⟨79, true, (6307/62500)⟩⟩, ⟨.polynomial 78, [94, 28, 23, 108, 27, 103, 73], ⟨36, true, (116297/1000000)⟩⟩, ⟨.polynomial 89, [13, 109, 95, 20, 17, 104, 74], ⟨136, true, (60871/500000)⟩⟩, ⟨.polynomial 79, [109, 0, 51, 67, 107, 99, 73], ⟨256, true, (15851/125000)⟩⟩]
def state54 : List Endpoint := [⟨256, true, (15851/125000)⟩, ⟨136, true, (60871/500000)⟩, ⟨36, true, (116297/1000000)⟩, ⟨79, true, (6307/62500)⟩, ⟨479, true, (62499/500000)⟩, ⟨789, true, (143539/1000000)⟩, ⟨689, true, (180131/1000000)⟩, ⟨568, true, (126799/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 19, [92, 17, 88, 20, 56, 96, 71], ⟨478, true, (73917/500000)⟩⟩, ⟨.polynomial 90, [119, 92, 10, 109, 32, 49, 78], ⟨46, true, (9153/50000)⟩⟩, ⟨.polynomial 23, [33, 46, 106, 41, 16, 90, 82], ⟨127, true, (15523/100000)⟩⟩, ⟨.polynomial 91, [60, 47, 20, 42, 33, 91, 83], ⟨137, true, (68613/500000)⟩⟩, ⟨.polynomial 25, [117, 54, 113, 103, 72, 51, 78], ⟨267, true, (68401/500000)⟩⟩, ⟨.polynomial 80, [108, 119, 33, 103, 15, 96, 90], ⟨168, true, (64597/500000)⟩⟩, ⟨.polynomial 28, [64, 94, 34, 24, 16, 5, 80], ⟨78, true, (169731/1000000)⟩⟩, ⟨.polynomial 92, [9, 5, 109], ⟨34, true, (392357/1000000)⟩⟩]
def state55 : List Endpoint := [⟨34, true, (392357/1000000)⟩, ⟨78, true, (169731/1000000)⟩, ⟨168, true, (64597/500000)⟩, ⟨267, true, (68401/500000)⟩, ⟨137, true, (68613/500000)⟩, ⟨127, true, (15523/100000)⟩, ⟨46, true, (9153/50000)⟩, ⟨478, true, (73917/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨34, true, (392357/1000000)⟩, ⟨78, true, (169731/1000000)⟩, ⟨168, true, (64597/500000)⟩, ⟨267, true, (68401/500000)⟩, ⟨137, true, (68613/500000)⟩, ⟨127, true, (15523/100000)⟩, ⟨478, true, (73917/500000)⟩, ⟨256, true, (15851/125000)⟩, ⟨36, true, (116297/1000000)⟩, ⟨79, true, (6307/62500)⟩, ⟨479, true, (62499/500000)⟩, ⟨789, true, (143539/1000000)⟩, ⟨568, true, (126799/1000000)⟩, ⟨149, true, (61913/500000)⟩, ⟨13, true, (16967/100000)⟩, ⟨589, true, (68389/500000)⟩, ⟨489, true, (69493/500000)⟩, ⟨29, true, (67869/500000)⟩, ⟨169, true, (80809/250000)⟩, ⟨349, true, (99287/250000)⟩, ⟨347, true, (82357/250000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨45, true, (158837/500000)⟩, ⟨28, true, (168681/500000)⟩, ⟨25, true, (41709/125000)⟩, ⟨67, true, (137881/1000000)⟩, ⟨37, true, (28409/125000)⟩, ⟨27, true, (18459/125000)⟩, ⟨126, true, (24227/100000)⟩, ⟨26, true, (75681/500000)⟩, ⟨17, true, (14401/125000)⟩, ⟨567, true, (110891/1000000)⟩, ⟨578, true, (34209/200000)⟩, ⟨269, false, (283177/500000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 28, 29, 31, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 49, 50, 61, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [8, 83, 67], ⟨38, true, (302297/1000000)⟩⟩, ⟨.polynomial 93, [28, 10, 66], ⟨39, true, (6581/15625)⟩⟩, ⟨.polynomial 32, [88, 11, 12], ⟨49, true, (31891/100000)⟩⟩, ⟨.polynomial 33, [88, 4, 36], ⟨58, true, (27111/62500)⟩⟩, ⟨.polynomial 82, [30, 13, 60], ⟨69, true, (331793/1000000)⟩⟩, ⟨.polynomial 34, [6, 14, 16], ⟨89, true, (207091/500000)⟩⟩, ⟨.polynomial 36, [13, 81, 18], ⟨258, true, (346607/1000000)⟩⟩, ⟨.polynomial 94, [36, 82, 9], ⟨128, true, (29029/62500)⟩⟩]
def state56 : List Endpoint := [⟨128, true, (29029/62500)⟩, ⟨258, true, (346607/1000000)⟩, ⟨89, true, (207091/500000)⟩, ⟨69, true, (331793/1000000)⟩, ⟨58, true, (27111/62500)⟩, ⟨49, true, (31891/100000)⟩, ⟨39, true, (6581/15625)⟩, ⟨38, true, (302297/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 40, [52, 12, 69], ⟨347, false, (322733/500000)⟩⟩, ⟨.polynomial 43, [70, 15, 66], ⟨148, true, (166917/500000)⟩⟩, ⟨.polynomial 44, [28, 44], ⟨129, true, (28857/200000)⟩⟩, ⟨.polynomial 83, [33, 63], ⟨15, true, (22461/200000)⟩⟩, ⟨.polynomial 47, [32, 57], ⟨357, true, (36109/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [68, 88, 96, 43, 30, 59], ⟨269, false, (566319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 89, 97, 44, 37, 93, 77], ⟨456, true, (142743/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [70, 90, 98, 45, 11, 8], ⟨568, true, (126869/1000000)⟩⟩]
def state57 : List Endpoint := [⟨568, true, (126869/1000000)⟩, ⟨456, true, (142743/1000000)⟩, ⟨269, false, (566319/1000000)⟩, ⟨357, true, (36109/200000)⟩, ⟨15, true, (22461/200000)⟩, ⟨129, true, (28857/200000)⟩, ⟨148, true, (166917/500000)⟩, ⟨347, false, (322733/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 91, 99, 46, 47, 21, 73], ⟨167, true, (106727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [72, 92, 100, 47, 11, 90], ⟨689, true, (563/3125)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 5, 103, 45, 71, 60], ⟨378, false, (475983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 86, 102, 27, 41, 91, 9], ⟨146, true, (186533/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 87, 103, 28, 106, 40, 26], ⟨467, true, (71773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [74, 88, 104, 29, 18, 40, 37], ⟨469, true, (211589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [73, 32, 31, 108, 105, 82, 4], ⟨678, true, (51563/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [59, 55, 49, 108, 107, 81, 41], ⟨179, true, (15443/125000)⟩⟩]
def state58 : List Endpoint := [⟨179, true, (15443/125000)⟩, ⟨678, true, (51563/500000)⟩, ⟨469, true, (211589/1000000)⟩, ⟨467, true, (71773/500000)⟩, ⟨146, true, (186533/500000)⟩, ⟨378, false, (475983/1000000)⟩, ⟨689, true, (563/3125)⟩, ⟨167, true, (106727/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [59, 80, 33, 50, 47, 9, 86], ⟨457, true, (131683/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [60, 81, 34, 51, 21, 9, 40], ⟨578, true, (85757/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 97, 103, 107, 102, 13, 1], ⟨567, true, (110919/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [13, 83, 101, 30, 100, 9], ⟨789, true, (143553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 7, 96, 99, 42, 50, 59], ⟨16, true, (154119/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 6, 96, 97, 117, 57, 53], ⟨26, true, (75713/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [11, 7, 97, 98, 68, 35, 22], ⟨126, true, (48493/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [71, 88, 5, 90, 56, 118, 55], ⟨27, true, (147707/1000000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (147707/1000000)⟩, ⟨126, true, (48493/200000)⟩, ⟨26, true, (75713/500000)⟩, ⟨16, true, (154119/1000000)⟩, ⟨789, true, (143553/1000000)⟩, ⟨567, true, (110919/1000000)⟩, ⟨578, true, (85757/500000)⟩, ⟨457, true, (131683/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨27, true, (147707/1000000)⟩, ⟨126, true, (48493/200000)⟩, ⟨26, true, (75713/500000)⟩, ⟨16, true, (154119/1000000)⟩, ⟨789, true, (143553/1000000)⟩, ⟨567, true, (110919/1000000)⟩, ⟨578, true, (85757/500000)⟩, ⟨457, true, (131683/1000000)⟩, ⟨179, true, (15443/125000)⟩, ⟨678, true, (51563/500000)⟩, ⟨469, true, (211589/1000000)⟩, ⟨467, true, (71773/500000)⟩, ⟨146, true, (186533/500000)⟩, ⟨689, true, (563/3125)⟩, ⟨167, true, (106727/1000000)⟩, ⟨568, true, (126869/1000000)⟩, ⟨456, true, (142743/1000000)⟩, ⟨269, false, (566319/1000000)⟩, ⟨15, true, (22461/200000)⟩, ⟨129, true, (28857/200000)⟩, ⟨148, true, (166917/500000)⟩, ⟨69, true, (331793/1000000)⟩, ⟨39, true, (6581/15625)⟩, ⟨38, true, (302297/1000000)⟩, ⟨34, true, (392357/1000000)⟩, ⟨78, true, (169731/1000000)⟩, ⟨168, true, (64597/500000)⟩, ⟨137, true, (68613/500000)⟩, ⟨256, true, (15851/125000)⟩, ⟨79, true, (6307/62500)⟩, ⟨149, true, (61913/500000)⟩, ⟨13, true, (16967/100000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨17, true, (14401/125000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 27, 30, 31, 32, 33, 34, 36, 39, 41, 45, 46, 53, 54, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [39, 4, 8, 56, 31, 23, 22], ⟨37, true, (56829/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [40, 5, 9, 57, 4, 83, 22], ⟨67, true, (1379/10000)⟩⟩, ⟨.polynomial 52, [2, 86, 77], ⟨25, true, (333707/1000000)⟩⟩, ⟨.polynomial 53, [5, 85, 77], ⟨28, true, (168713/500000)⟩⟩, ⟨.polynomial 54, [3, 33, 68], ⟨39, true, (105307/250000)⟩⟩, ⟨.polynomial 55, [90, 89, 12], ⟨45, true, (317683/1000000)⟩⟩, ⟨.polynomial 57, [90, 31, 12], ⟨58, true, (86849/200000)⟩⟩, ⟨.polynomial 58, [5, 36, 62], ⟨69, true, (82953/250000)⟩⟩]
def state60 : List Endpoint := [⟨69, true, (82953/250000)⟩, ⟨58, true, (86849/200000)⟩, ⟨45, true, (317683/1000000)⟩, ⟨39, true, (105307/250000)⟩, ⟨28, true, (168713/500000)⟩, ⟨25, true, (333707/1000000)⟩, ⟨67, true, (1379/10000)⟩, ⟨37, true, (56829/250000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 60, [36, 82, 23], ⟨258, true, (346677/1000000)⟩⟩, ⟨.polynomial 85, [10, 83, 35], ⟨128, true, (464659/1000000)⟩⟩, ⟨.polynomial 62, [80, 77, 21], ⟨347, true, (164773/500000)⟩⟩, ⟨.polynomial 63, [81, 76, 21], ⟨349, true, (397589/1000000)⟩⟩, ⟨.polynomial 64, [39, 76, 20], ⟨139, true, (35377/100000)⟩⟩, ⟨.polynomial 65, [80, 79, 22], ⟨378, true, (144563/500000)⟩⟩, ⟨.polynomial 66, [80, 79, 27], ⟨389, true, (4577/12500)⟩⟩, ⟨.polynomial 68, [73, 21, 71], ⟨158, true, (178757/500000)⟩⟩]
def state61 : List Endpoint := [⟨158, true, (178757/500000)⟩, ⟨389, true, (4577/12500)⟩, ⟨378, true, (144563/500000)⟩, ⟨139, true, (35377/100000)⟩, ⟨349, true, (397589/1000000)⟩, ⟨347, true, (164773/500000)⟩, ⟨128, true, (464659/1000000)⟩, ⟨258, true, (346677/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 69, [30, 24, 71], ⟨169, true, (323271/1000000)⟩⟩, ⟨.polynomial 4, [103, 89, 13, 36, 64], ⟨29, true, (67897/500000)⟩⟩, ⟨.polynomial 72, [80, 48, 79, 38, 55], ⟨489, true, (34773/250000)⟩⟩, ⟨.polynomial 86, [13, 76, 37, 80, 56], ⟨59, true, (65341/500000)⟩⟩, ⟨.polynomial 73, [82, 77, 81, 4, 57], ⟨589, true, (3423/25000)⟩⟩, ⟨.polynomial 87, [107, 41, 54, 11, 69], ⟨18, true, (2441/12500)⟩⟩, ⟨.polynomial 9, [93, 79, 9, 85, 65], ⟨149, true, (61923/500000)⟩⟩, ⟨.polynomial 74, [16, 97, 105, 14, 77], ⟨568, true, (126957/1000000)⟩⟩]
def state62 : List Endpoint := [⟨568, true, (126957/1000000)⟩, ⟨149, true, (61923/500000)⟩, ⟨18, true, (2441/12500)⟩, ⟨589, true, (3423/25000)⟩, ⟨59, true, (65341/500000)⟩, ⟨489, true, (34773/250000)⟩, ⟨29, true, (67897/500000)⟩, ⟨169, true, (323271/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 88, [13, 4, 88, 18, 12, 108, 77], ⟨479, true, (15633/125000)⟩⟩, ⟨.polynomial 76, [82, 110, 2, 109, 86, 59, 62], ⟨79, true, (50459/500000)⟩⟩, ⟨.polynomial 78, [91, 22, 18, 105, 21, 100, 72], ⟨36, true, (29079/250000)⟩⟩, ⟨.polynomial 89, [10, 106, 92, 17, 14, 101, 73], ⟨136, true, (121781/1000000)⟩⟩, ⟨.polynomial 79, [106, 0, 44, 66, 104, 96, 72], ⟨256, true, (63409/500000)⟩⟩, ⟨.polynomial 19, [89, 14, 85, 17, 49, 93, 70], ⟨478, true, (29587/200000)⟩⟩, ⟨.polynomial 90, [116, 89, 8, 106, 26, 42, 77], ⟨46, true, (45781/250000)⟩⟩, ⟨.polynomial 23, [27, 39, 103, 65, 13, 87, 81], ⟨127, true, (155253/1000000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (155253/1000000)⟩, ⟨46, true, (45781/250000)⟩, ⟨478, true, (29587/200000)⟩, ⟨256, true, (63409/500000)⟩, ⟨136, true, (121781/1000000)⟩, ⟨36, true, (29079/250000)⟩, ⟨79, true, (50459/500000)⟩, ⟨479, true, (15633/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 91, [55, 40, 17, 66, 27, 88, 82], ⟨137, true, (17157/125000)⟩⟩, ⟨.polynomial 25, [114, 47, 110, 100, 71, 44, 77], ⟨267, true, (27369/200000)⟩⟩, ⟨.polynomial 28, [58, 90, 67, 20, 65, 4, 78], ⟨78, true, (169781/1000000)⟩⟩, ⟨.polynomial 92, [8, 4, 105], ⟨34, true, (9811/25000)⟩⟩, ⟨.polynomial 81, [9, 118, 102], ⟨38, true, (75579/250000)⟩⟩, ⟨.polynomial 93, [36, 11, 101], ⟨39, true, (210617/500000)⟩⟩, ⟨.polynomial 32, [123, 12, 13], ⟨49, true, (159491/500000)⟩⟩, ⟨.polynomial 33, [123, 4, 45], ⟨58, true, (86859/200000)⟩⟩]
def state64 : List Endpoint := [⟨58, true, (86859/200000)⟩, ⟨49, true, (159491/500000)⟩, ⟨39, true, (210617/500000)⟩, ⟨38, true, (75579/250000)⟩, ⟨34, true, (9811/25000)⟩, ⟨78, true, (169781/1000000)⟩, ⟨267, true, (27369/200000)⟩, ⟨137, true, (17157/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨58, true, (86859/200000)⟩, ⟨49, true, (159491/500000)⟩, ⟨39, true, (210617/500000)⟩, ⟨38, true, (75579/250000)⟩, ⟨34, true, (9811/25000)⟩, ⟨78, true, (169781/1000000)⟩, ⟨267, true, (27369/200000)⟩, ⟨137, true, (17157/125000)⟩, ⟨127, true, (155253/1000000)⟩, ⟨478, true, (29587/200000)⟩, ⟨256, true, (63409/500000)⟩, ⟨36, true, (29079/250000)⟩, ⟨79, true, (50459/500000)⟩, ⟨479, true, (15633/125000)⟩, ⟨568, true, (126957/1000000)⟩, ⟨149, true, (61923/500000)⟩, ⟨589, true, (3423/25000)⟩, ⟨489, true, (34773/250000)⟩, ⟨29, true, (67897/500000)⟩, ⟨169, true, (323271/1000000)⟩, ⟨349, true, (397589/1000000)⟩, ⟨347, true, (164773/500000)⟩, ⟨128, true, (464659/1000000)⟩, ⟨45, true, (317683/1000000)⟩, ⟨28, true, (168713/500000)⟩, ⟨25, true, (333707/1000000)⟩, ⟨67, true, (1379/10000)⟩, ⟨37, true, (56829/250000)⟩, ⟨27, true, (147707/1000000)⟩, ⟨26, true, (75713/500000)⟩, ⟨789, true, (143553/1000000)⟩, ⟨567, true, (110919/1000000)⟩, ⟨269, false, (566319/1000000)⟩, ⟨15, true, (22461/200000)⟩, ⟨168, true, (64597/500000)⟩, ⟨13, true, (16967/100000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨17, true, (14401/125000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 19, 21, 22, 23, 28, 29, 30, 34, 36, 37, 38, 39, 40, 42, 44, 45, 57, 58, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 82, [26, 12, 59], ⟨69, true, (165909/500000)⟩⟩, ⟨.polynomial 34, [6, 13, 31], ⟨89, true, (103563/250000)⟩⟩, ⟨.polynomial 36, [12, 80, 16], ⟨258, true, (13871/40000)⟩⟩, ⟨.polynomial 40, [51, 10, 67], ⟨347, false, (161359/250000)⟩⟩, ⟨.polynomial 43, [68, 13, 64], ⟨148, true, (66787/200000)⟩⟩, ⟨.polynomial 44, [24, 37], ⟨129, true, (18039/125000)⟩⟩, ⟨.polynomial 47, [27, 55], ⟨357, true, (180609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [65, 85, 93, 36, 25, 57], ⟨269, false, (56631/100000)⟩⟩]
def state65 : List Endpoint := [⟨269, false, (56631/100000)⟩, ⟨357, true, (180609/1000000)⟩, ⟨129, true, (18039/125000)⟩, ⟨148, true, (66787/200000)⟩, ⟨347, false, (161359/250000)⟩, ⟨258, true, (13871/40000)⟩, ⟨89, true, (103563/250000)⟩, ⟨69, true, (165909/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 86, 94, 37, 31, 90, 74], ⟨456, true, (17843/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [67, 87, 95, 38, 9, 6], ⟨568, true, (126981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [68, 88, 96, 39, 48, 18, 70], ⟨167, true, (106731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [69, 89, 97, 40, 9, 87], ⟨689, true, (45043/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [69, 5, 100, 39, 68, 58], ⟨378, false, (237989/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [69, 83, 99, 24, 50, 88, 8], ⟨146, true, (11659/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [70, 84, 100, 25, 103, 35, 23], ⟨467, true, (143589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [71, 85, 101, 26, 16, 35, 32], ⟨469, true, (42349/200000)⟩⟩]
def state66 : List Endpoint := [⟨469, true, (42349/200000)⟩, ⟨467, true, (143589/1000000)⟩, ⟨146, true, (11659/31250)⟩, ⟨378, false, (237989/500000)⟩, ⟨689, true, (45043/250000)⟩, ⟨167, true, (106731/1000000)⟩, ⟨568, true, (126981/1000000)⟩, ⟨456, true, (17843/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [71, 29, 28, 105, 102, 79, 4], ⟨678, true, (12891/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [57, 48, 43, 105, 104, 78, 36], ⟨179, true, (123549/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 77, 30, 44, 41, 9, 83], ⟨457, true, (26337/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [58, 78, 31, 45, 19, 9, 35], ⟨578, true, (171689/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 94, 100, 104, 99, 13, 1], ⟨567, true, (6933/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [13, 80, 98, 27, 97, 9], ⟨789, true, (143557/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 7, 93, 96, 57, 59, 60], ⟨16, true, (38531/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 6, 93, 94, 114, 51, 47], ⟨26, true, (75723/500000)⟩⟩]
def state67 : List Endpoint := [⟨26, true, (75723/500000)⟩, ⟨16, true, (38531/250000)⟩, ⟨789, true, (143557/1000000)⟩, ⟨567, true, (6933/62500)⟩, ⟨578, true, (171689/1000000)⟩, ⟨457, true, (26337/200000)⟩, ⟨179, true, (123549/1000000)⟩, ⟨678, true, (12891/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [11, 7, 94, 95, 66, 32, 46], ⟨126, true, (121259/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [69, 85, 5, 87, 50, 115, 49], ⟨27, true, (147719/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [69, 4, 8, 86, 61, 29, 28], ⟨37, true, (227327/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [70, 5, 9, 87, 4, 113, 26], ⟨67, true, (27581/200000)⟩⟩, ⟨.polynomial 52, [2, 116, 107], ⟨25, true, (333719/1000000)⟩⟩, ⟨.polynomial 53, [5, 115, 107], ⟨28, true, (168723/500000)⟩⟩, ⟨.polynomial 54, [3, 42, 98], ⟨39, true, (84249/200000)⟩⟩, ⟨.polynomial 55, [120, 119, 12], ⟨45, true, (63537/200000)⟩⟩]
def state68 : List Endpoint := [⟨45, true, (63537/200000)⟩, ⟨39, true, (84249/200000)⟩, ⟨28, true, (168723/500000)⟩, ⟨25, true, (333719/1000000)⟩, ⟨67, true, (27581/200000)⟩, ⟨37, true, (227327/1000000)⟩, ⟨27, true, (147719/1000000)⟩, ⟨126, true, (121259/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨45, true, (63537/200000)⟩, ⟨39, true, (84249/200000)⟩, ⟨28, true, (168723/500000)⟩, ⟨25, true, (333719/1000000)⟩, ⟨67, true, (27581/200000)⟩, ⟨37, true, (227327/1000000)⟩, ⟨27, true, (147719/1000000)⟩, ⟨126, true, (121259/500000)⟩, ⟨26, true, (75723/500000)⟩, ⟨789, true, (143557/1000000)⟩, ⟨567, true, (6933/62500)⟩, ⟨578, true, (171689/1000000)⟩, ⟨179, true, (123549/1000000)⟩, ⟨678, true, (12891/125000)⟩, ⟨469, true, (42349/200000)⟩, ⟨467, true, (143589/1000000)⟩, ⟨146, true, (11659/31250)⟩, ⟨689, true, (45043/250000)⟩, ⟨167, true, (106731/1000000)⟩, ⟨568, true, (126981/1000000)⟩, ⟨456, true, (17843/125000)⟩, ⟨129, true, (18039/125000)⟩, ⟨148, true, (66787/200000)⟩, ⟨38, true, (75579/250000)⟩, ⟨34, true, (9811/25000)⟩, ⟨78, true, (169781/1000000)⟩, ⟨137, true, (17157/125000)⟩, ⟨256, true, (63409/500000)⟩, ⟨79, true, (50459/500000)⟩, ⟨149, true, (61923/500000)⟩, ⟨15, true, (22461/200000)⟩, ⟨168, true, (64597/500000)⟩, ⟨13, true, (16967/100000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨17, true, (14401/125000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 35, 36, 37, 39, 42, 44, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 57, [82, 25, 11], ⟨58, true, (43447/100000)⟩⟩, ⟨.polynomial 58, [5, 29, 55], ⟨69, true, (331823/1000000)⟩⟩, ⟨.polynomial 60, [29, 75, 21], ⟨258, true, (346799/1000000)⟩⟩, ⟨.polynomial 85, [10, 76, 34], ⟨128, true, (58089/125000)⟩⟩, ⟨.polynomial 62, [73, 70, 19], ⟨347, true, (329589/1000000)⟩⟩, ⟨.polynomial 63, [74, 69, 19], ⟨349, true, (79549/200000)⟩⟩, ⟨.polynomial 64, [32, 69, 18], ⟨139, true, (70761/200000)⟩⟩, ⟨.polynomial 65, [73, 72, 20], ⟨378, true, (36141/125000)⟩⟩]
def state69 : List Endpoint := [⟨378, true, (36141/125000)⟩, ⟨139, true, (70761/200000)⟩, ⟨349, true, (79549/200000)⟩, ⟨347, true, (329589/1000000)⟩, ⟨128, true, (58089/125000)⟩, ⟨258, true, (346799/1000000)⟩, ⟨69, true, (331823/1000000)⟩, ⟨58, true, (43447/100000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 66, [73, 72, 25], ⟨389, true, (91543/250000)⟩⟩, ⟨.polynomial 68, [66, 20, 64], ⟨158, true, (357689/1000000)⟩⟩, ⟨.polynomial 69, [28, 22, 64], ⟨169, true, (4041/12500)⟩⟩, ⟨.polynomial 4, [95, 82, 13, 32, 59], ⟨29, true, (2122/15625)⟩⟩, ⟨.polynomial 72, [73, 41, 72, 34, 50], ⟨489, true, (139129/1000000)⟩⟩, ⟨.polynomial 86, [13, 69, 43, 73, 51], ⟨59, true, (130683/1000000)⟩⟩, ⟨.polynomial 73, [75, 70, 74, 4, 52], ⟨589, true, (68487/500000)⟩⟩, ⟨.polynomial 87, [99, 37, 49, 11, 64], ⟨18, true, (195309/1000000)⟩⟩]
def state70 : List Endpoint := [⟨18, true, (195309/1000000)⟩, ⟨589, true, (68487/500000)⟩, ⟨59, true, (130683/1000000)⟩, ⟨489, true, (139129/1000000)⟩, ⟨29, true, (2122/15625)⟩, ⟨169, true, (4041/12500)⟩, ⟨158, true, (357689/1000000)⟩, ⟨389, true, (91543/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 9, [86, 72, 9, 78, 60], ⟨149, true, (123851/1000000)⟩⟩, ⟨.polynomial 74, [16, 90, 97, 14, 70], ⟨568, true, (127013/1000000)⟩⟩, ⟨.polynomial 88, [13, 4, 81, 18, 12, 100, 70], ⟨479, true, (3909/31250)⟩⟩, ⟨.polynomial 76, [75, 102, 2, 101, 79, 54, 57], ⟨79, true, (100919/1000000)⟩⟩, ⟨.polynomial 78, [84, 22, 18, 97, 21, 93, 67], ⟨36, true, (116321/1000000)⟩⟩, ⟨.polynomial 89, [10, 98, 85, 17, 14, 94, 68], ⟨136, true, (1903/15625)⟩⟩, ⟨.polynomial 79, [98, 0, 42, 61, 96, 89, 67], ⟨256, true, (126821/1000000)⟩⟩, ⟨.polynomial 19, [82, 14, 78, 17, 45, 86, 65], ⟨478, true, (147971/1000000)⟩⟩]
def state71 : List Endpoint := [⟨478, true, (147971/1000000)⟩, ⟨256, true, (126821/1000000)⟩, ⟨136, true, (1903/15625)⟩, ⟨36, true, (116321/1000000)⟩, ⟨79, true, (100919/1000000)⟩, ⟨479, true, (3909/31250)⟩, ⟨568, true, (127013/1000000)⟩, ⟨149, true, (123851/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 90, [108, 82, 8, 98, 26, 40, 72], ⟨46, true, (36629/200000)⟩⟩, ⟨.polynomial 23, [27, 37, 96, 60, 13, 80, 75], ⟨127, true, (7763/50000)⟩⟩, ⟨.polynomial 91, [49, 38, 17, 61, 27, 81, 76], ⟨137, true, (8579/62500)⟩⟩, ⟨.polynomial 25, [106, 45, 102, 93, 66, 42, 72], ⟨267, true, (6843/50000)⟩⟩, ⟨.polynomial 28, [52, 83, 62, 20, 60, 4, 73], ⟨78, true, (84899/500000)⟩⟩, ⟨.polynomial 92, [8, 4, 98], ⟨34, true, (196233/500000)⟩⟩, ⟨.polynomial 81, [9, 110, 95], ⟨38, true, (302321/1000000)⟩⟩, ⟨.polynomial 93, [36, 11, 94], ⟨39, true, (210623/500000)⟩⟩]
def state72 : List Endpoint := [⟨39, true, (210623/500000)⟩, ⟨38, true, (302321/1000000)⟩, ⟨34, true, (196233/500000)⟩, ⟨78, true, (84899/500000)⟩, ⟨267, true, (6843/50000)⟩, ⟨137, true, (8579/62500)⟩, ⟨127, true, (7763/50000)⟩, ⟨46, true, (36629/200000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨39, true, (210623/500000)⟩, ⟨38, true, (302321/1000000)⟩, ⟨34, true, (196233/500000)⟩, ⟨78, true, (84899/500000)⟩, ⟨267, true, (6843/50000)⟩, ⟨137, true, (8579/62500)⟩, ⟨127, true, (7763/50000)⟩, ⟨478, true, (147971/1000000)⟩, ⟨256, true, (126821/1000000)⟩, ⟨36, true, (116321/1000000)⟩, ⟨79, true, (100919/1000000)⟩, ⟨479, true, (3909/31250)⟩, ⟨568, true, (127013/1000000)⟩, ⟨149, true, (123851/1000000)⟩, ⟨589, true, (68487/500000)⟩, ⟨59, true, (130683/1000000)⟩, ⟨489, true, (139129/1000000)⟩, ⟨29, true, (2122/15625)⟩, ⟨169, true, (4041/12500)⟩, ⟨378, true, (36141/125000)⟩, ⟨349, true, (79549/200000)⟩, ⟨347, true, (329589/1000000)⟩, ⟨45, true, (63537/200000)⟩, ⟨28, true, (168723/500000)⟩, ⟨25, true, (333719/1000000)⟩, ⟨67, true, (27581/200000)⟩, ⟨37, true, (227327/1000000)⟩, ⟨27, true, (147719/1000000)⟩, ⟨26, true, (75723/500000)⟩, ⟨789, true, (143557/1000000)⟩, ⟨567, true, (6933/62500)⟩, ⟨578, true, (171689/1000000)⟩, ⟨678, true, (12891/125000)⟩, ⟨13, true, (16967/100000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨17, true, (14401/125000)⟩, ⟨69, false, (669909/1000000)⟩, ⟨56, false, (140201/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 27, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 32, [77, 10, 11], ⟨49, true, (319007/1000000)⟩⟩, ⟨.polynomial 33, [77, 4, 32], ⟨58, true, (434487/1000000)⟩⟩, ⟨.polynomial 82, [27, 12, 54], ⟨69, true, (20739/62500)⟩⟩, ⟨.polynomial 34, [6, 13, 32], ⟨89, true, (207137/500000)⟩⟩, ⟨.polynomial 36, [12, 73, 16], ⟨258, true, (173417/500000)⟩⟩, ⟨.polynomial 40, [51, 10, 61], ⟨347, false, (161357/250000)⟩⟩, ⟨.polynomial 43, [62, 13, 59], ⟨148, true, (333971/1000000)⟩⟩, ⟨.polynomial 47, [28, 54], ⟨357, true, (180633/1000000)⟩⟩]
def state73 : List Endpoint := [⟨357, true, (180633/1000000)⟩, ⟨148, true, (333971/1000000)⟩, ⟨347, false, (161357/250000)⟩, ⟨258, true, (173417/500000)⟩, ⟨89, true, (207137/500000)⟩, ⟨69, true, (20739/62500)⟩, ⟨58, true, (434487/1000000)⟩, ⟨49, true, (319007/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [59, 77, 82, 36, 25, 56], ⟨269, false, (566307/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [60, 78, 83, 37, 7, 4], ⟨568, true, (127021/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [61, 79, 84, 38, 46, 16, 63], ⟨167, true, (26683/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [62, 80, 85, 39, 7, 78], ⟨689, true, (7207/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [62, 4, 88, 38, 61, 56], ⟨378, false, (475977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 75, 87, 22, 90, 34, 20], ⟨467, true, (35901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 76, 88, 23, 13, 34, 30], ⟨469, true, (211799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [53, 45, 40, 91, 90, 69, 33], ⟨179, true, (2471/20000)⟩⟩]
def state74 : List Endpoint := [⟨179, true, (2471/20000)⟩, ⟨469, true, (211799/1000000)⟩, ⟨467, true, (35901/250000)⟩, ⟨378, false, (475977/1000000)⟩, ⟨689, true, (7207/40000)⟩, ⟨167, true, (26683/250000)⟩, ⟨568, true, (127021/1000000)⟩, ⟨269, false, (566307/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [53, 68, 26, 41, 14, 6, 30], ⟨578, true, (171753/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 69, 85, 21, 84, 5], ⟨789, true, (71779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 4, 81, 83, 51, 53, 54], ⟨16, true, (77063/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [6, 51, 81, 82, 98, 46, 42], ⟨26, true, (151453/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [62, 73, 3, 75, 44, 98, 43], ⟨27, true, (73861/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [62, 3, 5, 74, 54, 22, 21], ⟨37, true, (22733/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [63, 4, 6, 75, 3, 96, 19], ⟨67, true, (68953/500000)⟩⟩, ⟨.polynomial 53, [3, 97, 92], ⟨28, true, (337453/1000000)⟩⟩]
def state75 : List Endpoint := [⟨28, true, (337453/1000000)⟩, ⟨67, true, (68953/500000)⟩, ⟨37, true, (22733/100000)⟩, ⟨27, true, (73861/500000)⟩, ⟨26, true, (151453/1000000)⟩, ⟨16, true, (77063/500000)⟩, ⟨789, true, (71779/500000)⟩, ⟨578, true, (171753/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨28, true, (337453/1000000)⟩, ⟨67, true, (68953/500000)⟩, ⟨37, true, (22733/100000)⟩, ⟨27, true, (73861/500000)⟩, ⟨26, true, (151453/1000000)⟩, ⟨789, true, (71779/500000)⟩, ⟨179, true, (2471/20000)⟩, ⟨469, true, (211799/1000000)⟩, ⟨467, true, (35901/250000)⟩, ⟨689, true, (7207/40000)⟩, ⟨167, true, (26683/250000)⟩, ⟨148, true, (333971/1000000)⟩, ⟨34, true, (196233/500000)⟩, ⟨137, true, (8579/62500)⟩, ⟨79, true, (100919/1000000)⟩, ⟨149, true, (123851/1000000)⟩, ⟨59, true, (130683/1000000)⟩, ⟨378, true, (36141/125000)⟩, ⟨45, true, (63537/200000)⟩, ⟨678, true, (12891/125000)⟩, ⟨13, true, (16967/100000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨17, true, (14401/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (924778923/2000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨345, false, (92467557/200000000)⟩, ⟨289, false, (13623/15625)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 17, 26, 29, 34, 37, 39, 43, 46, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 54, [2, 14, 42], ⟨39, true, (421249/1000000)⟩⟩, ⟨.polynomial 58, [2, 15, 36], ⟨69, true, (13273/40000)⟩⟩, ⟨.polynomial 62, [49, 47, 10], ⟨347, true, (82401/250000)⟩⟩, ⟨.polynomial 63, [50, 46, 10], ⟨349, true, (397799/1000000)⟩⟩, ⟨.polynomial 64, [17, 46, 10], ⟨139, true, (176907/500000)⟩⟩, ⟨.polynomial 66, [49, 48, 14], ⟨389, true, (14647/40000)⟩⟩, ⟨.polynomial 72, [46, 21, 45, 17, 30], ⟨489, true, (139141/1000000)⟩⟩, ⟨.polynomial 9, [55, 44, 2, 48, 35], ⟨149, true, (30963/250000)⟩⟩]
def state76 : List Endpoint := [⟨149, true, (30963/250000)⟩, ⟨489, true, (139141/1000000)⟩, ⟨389, true, (14647/40000)⟩, ⟨139, true, (176907/500000)⟩, ⟨349, true, (397799/1000000)⟩, ⟨347, true, (82401/250000)⟩, ⟨69, true, (13273/40000)⟩, ⟨39, true, (421249/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 88, [5, 24, 50, 26, 4, 66, 41], ⟨479, true, (15637/125000)⟩⟩, ⟨.polynomial 76, [46, 68, 1, 67, 48, 32, 33], ⟨79, true, (2523/25000)⟩⟩, ⟨.polynomial 78, [53, 10, 8, 63, 9, 61, 41], ⟨36, true, (116323/1000000)⟩⟩, ⟨.polynomial 19, [49, 5, 47, 7, 22, 53, 37], ⟨478, true, (147983/1000000)⟩⟩, ⟨.polynomial 28, [24, 48, 34, 29, 32, 0, 41], ⟨78, true, (169803/1000000)⟩⟩, ⟨.polynomial 32, [72, 3, 4], ⟨49, true, (39877/125000)⟩⟩, ⟨.polynomial 34, [1, 4, 19], ⟨89, true, (414281/1000000)⟩⟩, ⟨.polynomial 43, [53, 3, 51], ⟨148, true, (333983/1000000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (333983/1000000)⟩, ⟨89, true, (414281/1000000)⟩, ⟨49, true, (39877/125000)⟩, ⟨78, true, (169803/1000000)⟩, ⟨478, true, (147983/1000000)⟩, ⟨36, true, (116323/1000000)⟩, ⟨79, true, (2523/25000)⟩, ⟨479, true, (15637/125000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 47, [13, 46], ⟨357, true, (180641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [51, 68, 73, 21, 2, 66], ⟨689, true, (11261/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [51, 1, 76, 20, 50, 45], ⟨378, false, (59497/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 63, 75, 8, 78, 16, 7], ⟨467, true, (143609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [52, 64, 76, 9, 6, 16, 13], ⟨469, true, (105909/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [2, 40, 65, 66, 82, 24, 21], ⟨26, true, (30291/200000)⟩⟩, ⟨.polynomial 53, [0, 78, 73], ⟨28, true, (67491/200000)⟩⟩, ⟨.polynomial 62, [70, 68, 3], ⟨347, true, (329609/1000000)⟩⟩]
def state78 : List Endpoint := [⟨347, true, (329609/1000000)⟩, ⟨28, true, (67491/200000)⟩, ⟨26, true, (30291/200000)⟩, ⟨469, true, (105909/500000)⟩, ⟨467, true, (143609/1000000)⟩, ⟨378, false, (59497/125000)⟩, ⟨689, true, (11261/62500)⟩, ⟨357, true, (180641/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨347, true, (329609/1000000)⟩, ⟨28, true, (67491/200000)⟩, ⟨469, true, (105909/500000)⟩, ⟨467, true, (143609/1000000)⟩, ⟨689, true, (11261/62500)⟩, ⟨148, true, (333983/1000000)⟩, ⟨167, true, (26683/250000)⟩, ⟨259, true, (3011/10000)⟩, ⟨14, true, (37651/125000)⟩, ⟨17, true, (14401/125000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (218923/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 3, 4, 6, 8, 34, 45, 46, 47, 48, 49, 50, 53, 59, 60, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 63, [23, 19, 2], ⟨349, true, (198909/500000)⟩⟩, ⟨.polynomial 66, [21, 20, 5], ⟨389, true, (11443/31250)⟩⟩, ⟨.polynomial 19, [19, 0, 17, 1, 7, 20, 14], ⟨478, true, (36997/250000)⟩⟩, ⟨.polynomial 25, [34, 9, 31, 24, 14, 6, 16], ⟨267, true, (68433/500000)⟩⟩, ⟨.polynomial 37, [0, 30, 18], ⟨269, true, (161433/500000)⟩⟩, ⟨.polynomial 43, [22, 2, 20], ⟨148, true, (83497/250000)⟩⟩]
def state79 : List Endpoint := [⟨148, true, (83497/250000)⟩, ⟨269, true, (161433/500000)⟩, ⟨267, true, (68433/500000)⟩, ⟨478, true, (36997/250000)⟩, ⟨389, true, (11443/31250)⟩, ⟨349, true, (198909/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-67491/200000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-37651/125000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-3011/10000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-83497/250000),[])]
def factor9 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-14401/125000),[])]
def factor14 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-329609/1000000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-161433/500000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor25 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (67491/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((67491/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨14, true, (37651/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((37651/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (3011/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((3011/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (83497/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((83497/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (14401/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((14401/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (329609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((329609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (161433/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((161433/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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

def terminalBox : Box := [((9793/62500),(574267/1000000)), ((16173/125000),(469523/1000000)), ((26893/50000),(876161/1000000)), ((538073/1000000),(175093/200000)), ((538073/1000000),(876161/1000000)), ((538073/1000000),(175093/200000)), ((1809/4000),(208987/250000)), ((38249/250000),(93289/200000)), ((13899/62500),(152593/250000)), ((98637/250000),(97809/125000)), ((102923/125000),1), ((24907/200000),(541487/1000000)), ((16173/125000),(575061/1000000)), ((49821/62500),1)]

def box0 : Box := [((37551/250000),(143621/250000)), ((128189/1000000),(469703/1000000)), ((107519/200000),(219059/250000)), ((13443/25000),(218923/250000)), ((13443/25000),(219059/250000)), ((13443/25000),(218923/250000)), ((420457/1000000),(839001/1000000)), ((124313/1000000),(487843/1000000)), ((2002/15625),(306437/500000)), ((98109/250000),(782699/1000000)), ((822189/1000000),1), ((124323/1000000),(274431/500000)), ((128189/1000000),(17973/31250)), ((199011/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(37551/250000)⟩, ⟨1,1,true,(128189/1000000)⟩, ⟨2,0,false,(143621/250000)⟩, ⟨3,12,true,(128189/1000000)⟩, ⟨4,11,true,(124323/1000000)⟩, ⟨5,10,true,(822189/1000000)⟩, ⟨5,13,true,(199011/250000)⟩, ⟨6,12,false,(17973/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((37551/250000),(143621/250000)), ((128189/1000000),(469703/1000000)), ((107519/200000),(438113/500000)), ((268899/500000),(218923/250000)), ((13443/25000),(219059/250000)), ((13443/25000),(875677/1000000)), ((420457/1000000),(838979/1000000)), ((4973/40000),(487843/1000000)), ((158803/1000000),(305229/500000)), ((98109/250000),(782699/1000000)), ((822189/1000000),1), ((124323/1000000),(67713/125000)), ((128189/1000000),(17973/31250)), ((199011/250000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(438113/500000)⟩, ⟨8,11,false,(67713/125000)⟩, ⟨9,3,true,(268899/500000)⟩, ⟨10,5,false,(875677/1000000)⟩, ⟨11,7,true,(4973/40000)⟩, ⟨12,6,false,(838979/1000000)⟩, ⟨13,8,true,(158803/1000000)⟩, ⟨14,8,false,(305229/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((37551/250000),(143621/250000)), ((128189/1000000),(469703/1000000)), ((13443/25000),(438113/500000)), ((268899/500000),(875677/1000000)), ((13443/25000),(219059/250000)), ((268899/500000),(875677/1000000)), ((90211/200000),(838979/1000000)), ((31267/250000),(233851/500000)), ((221189/1000000),(305229/500000)), ((98109/250000),(782687/1000000)), ((822189/1000000),1), ((124323/1000000),(67713/125000)), ((128189/1000000),(17973/31250)), ((199011/250000),1)]
def cutGroup2 : List Cut := [⟨15,9,false,(782687/1000000)⟩, ⟨16,7,false,(233851/500000)⟩, ⟨17,7,true,(31267/250000)⟩, ⟨18,8,true,(221189/1000000)⟩, ⟨19,6,true,(90211/200000)⟩, ⟨20,3,false,(875677/1000000)⟩, ⟨20,5,true,(268899/500000)⟩, ⟨21,2,true,(13443/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((156559/1000000),(574469/1000000)), ((5173/40000),(234841/500000)), ((13443/25000),(438113/500000)), ((268899/500000),(875677/1000000)), ((268899/500000),(438113/500000)), ((268899/500000),(875677/1000000)), ((90211/200000),(838979/1000000)), ((31267/250000),(233851/500000)), ((221189/1000000),(305229/500000)), ((98587/250000),(782687/1000000)), ((822189/1000000),1), ((124323/1000000),(67713/125000)), ((5173/40000),(17973/31250)), ((199011/250000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(438113/500000)⟩, ⟨22,4,true,(268899/500000)⟩, ⟨23,1,false,(234841/500000)⟩, ⟨24,9,true,(98587/250000)⟩, ⟨0,0,true,(156559/1000000)⟩, ⟨1,1,true,(5173/40000)⟩, ⟨2,0,false,(574469/1000000)⟩, ⟨3,12,true,(5173/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((156559/1000000),(574469/1000000)), ((5173/40000),(234841/500000)), ((13443/25000),(27381/31250)), ((26893/50000),(875677/1000000)), ((268899/500000),(438113/500000)), ((268899/500000),(875677/1000000)), ((90211/200000),(838979/1000000)), ((31267/250000),(233851/500000)), ((221189/1000000),(305229/500000)), ((98587/250000),(782687/1000000)), ((32933/40000),1), ((62257/500000),(541689/1000000)), ((5173/40000),(287563/500000)), ((398541/500000),1)]
def cutGroup4 : List Cut := [⟨4,11,true,(62257/500000)⟩, ⟨5,10,true,(32933/40000)⟩, ⟨5,13,true,(398541/500000)⟩, ⟨6,12,false,(287563/500000)⟩, ⟨7,2,false,(27381/31250)⟩, ⟨25,3,true,(537811/1000000)⟩, ⟨8,11,false,(541689/1000000)⟩, ⟨9,3,true,(26893/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((156559/1000000),(574469/1000000)), ((5173/40000),(234841/500000)), ((13443/25000),(27381/31250)), ((26893/50000),(875677/1000000)), ((268899/500000),(438113/500000)), ((268899/500000),(437743/500000)), ((452191/1000000),(167223/200000)), ((152823/1000000),(116671/250000)), ((8893/40000),(38153/62500)), ((98587/250000),(782603/1000000)), ((32933/40000),1), ((62257/500000),(541689/1000000)), ((5173/40000),(287563/500000)), ((398541/500000),1)]
def cutGroup5 : List Cut := [⟨10,5,false,(437743/500000)⟩, ⟨12,6,false,(167223/200000)⟩, ⟨14,8,false,(38153/62500)⟩, ⟨15,9,false,(782603/1000000)⟩, ⟨16,7,false,(116671/250000)⟩, ⟨17,7,true,(152823/1000000)⟩, ⟨18,8,true,(8893/40000)⟩, ⟨19,6,true,(452191/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((156559/1000000),(574469/1000000)), ((5173/40000),(234841/500000)), ((268899/500000),(876161/1000000)), ((26893/50000),(35019/40000)), ((268899/500000),(876161/1000000)), ((26893/50000),(35019/40000)), ((452191/1000000),(167223/200000)), ((152823/1000000),(116671/250000)), ((8893/40000),(38153/62500)), ((98587/250000),(782603/1000000)), ((32933/40000),1), ((62257/500000),(541689/1000000)), ((5173/40000),(287563/500000)), ((398541/500000),1)]
def cutGroup6 : List Cut := [⟨20,3,false,(437743/500000)⟩, ⟨20,5,true,(26893/50000)⟩, ⟨21,2,true,(268899/500000)⟩, ⟨21,4,false,(27381/31250)⟩, ⟨26,2,false,(876161/1000000)⟩, ⟨27,4,false,(876161/1000000)⟩, ⟨28,3,false,(35019/40000)⟩, ⟨29,5,false,(35019/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((9793/62500),(574267/1000000)), ((16173/125000),(469523/1000000)), ((268899/500000),(876161/1000000)), ((26893/50000),(35019/40000)), ((26893/50000),(876161/1000000)), ((26893/50000),(35019/40000)), ((452191/1000000),(167223/200000)), ((152823/1000000),(116671/250000)), ((8893/40000),(38153/62500)), ((197221/500000),(782603/1000000)), ((32933/40000),1), ((62257/500000),(541689/1000000)), ((129361/1000000),(287563/500000)), ((398541/500000),1)]
def cutGroup7 : List Cut := [⟨30,12,true,(129361/1000000)⟩, ⟨31,1,true,(129361/1000000)⟩, ⟨22,4,true,(26893/50000)⟩, ⟨23,1,false,(469523/1000000)⟩, ⟨24,9,true,(197221/500000)⟩, ⟨0,0,true,(9793/62500)⟩, ⟨1,1,true,(16173/125000)⟩, ⟨2,0,false,(574267/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((9793/62500),(574267/1000000)), ((16173/125000),(469523/1000000)), ((268899/500000),(876161/1000000)), ((538073/1000000),(35019/40000)), ((26893/50000),(876161/1000000)), ((26893/50000),(35019/40000)), ((452191/1000000),(167223/200000)), ((152823/1000000),(116671/250000)), ((8893/40000),(38153/62500)), ((197221/500000),(782603/1000000)), ((102923/125000),1), ((24907/200000),(541487/1000000)), ((16173/125000),(575061/1000000)), ((49821/62500),1)]
def cutGroup8 : List Cut := [⟨3,12,true,(16173/125000)⟩, ⟨4,11,true,(24907/200000)⟩, ⟨5,10,true,(102923/125000)⟩, ⟨5,13,true,(49821/62500)⟩, ⟨6,12,false,(575061/1000000)⟩, ⟨25,3,true,(269017/500000)⟩, ⟨8,11,false,(541487/1000000)⟩, ⟨9,3,true,(538073/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((9793/62500),(574267/1000000)), ((16173/125000),(469523/1000000)), ((268899/500000),(876161/1000000)), ((538073/1000000),(35019/40000)), ((26893/50000),(876161/1000000)), ((26893/50000),(175093/200000)), ((1809/4000),(208987/250000)), ((38249/250000),(93289/200000)), ((13899/62500),(152593/250000)), ((197221/500000),(97809/125000)), ((102923/125000),1), ((24907/200000),(541487/1000000)), ((16173/125000),(575061/1000000)), ((49821/62500),1)]
def cutGroup9 : List Cut := [⟨10,5,false,(175093/200000)⟩, ⟨12,6,false,(208987/250000)⟩, ⟨14,8,false,(152593/250000)⟩, ⟨15,9,false,(97809/125000)⟩, ⟨16,7,false,(93289/200000)⟩, ⟨17,7,true,(38249/250000)⟩, ⟨18,8,true,(13899/62500)⟩, ⟨19,6,true,(1809/4000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,3,false,(175093/200000)⟩, ⟨20,5,true,(538073/1000000)⟩, ⟨21,2,true,(26893/50000)⟩, ⟨22,4,true,(538073/1000000)⟩, ⟨24,9,true,(98637/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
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
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,8,0) false, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((29754986231/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-111513437823/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((19397089463/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-56713233963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((31112184031/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((6650067241/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3341890711/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((18106990319/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4558583373/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1232112827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb17 := (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨148, false, (75093/100000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨378, false, (133109440723/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨349, false, (40987322067/50000000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨258, false, (163943983077/200000000000)⟩, ⟨125, false, (82552033667/100000000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨239, false, (746777/1000000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨58, false, (871483204633/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨39, false, (259056951/312500000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨29, false, (265064995323/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123839/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (357223731169/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33618335909/62500000000)⟩, ⟨34, true, (3618197361/10000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (412126433809/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((412126433809/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (461927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((461927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (75093/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((75093/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (170831110953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((170831110953/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (133109440723/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((133109440723/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (92422694809/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92422694809/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (876161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((876161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (40987322067/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((40987322067/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (175093/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((175093/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (462025390451/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((462025390451/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (108827/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((108827/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (52015849403/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((52015849403/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (163943983077/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((163943983077/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82552033667/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82552033667/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (108827/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((108827/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (175093/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((175093/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (746777/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((746777/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (130755425261/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((130755425261/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (861801936333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((861801936333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (871483204633/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((871483204633/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (19849172079/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((19849172079/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (127619805779/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((127619805779/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (259056951/312500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((259056951/312500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1391589873/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1391589873/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (876161/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((876161/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (419082470439/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((419082470439/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (265064995323/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((265064995323/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (3562661203/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((3562661203/6250000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (24907/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-24907/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (537974609549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-537974609549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (123839/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-123839/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (538073/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-538073/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (17447966333/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-17447966333/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (357223731169/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-357223731169/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (33618335909/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-33618335909/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3618197361/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3618197361/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(1,[26, 689]), (-1,[68, 269]), (-1,[69, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 6 2 5 8 9
def clause : Clause := [[(1,[258, 469]), (-1,[589, 246]), (-1,[289, 456]), (-1,[259, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (-1,[289, 47]), (1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (3,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 7 0 4 5 8
def clause : Clause := [[(-1,[45, 278]), (-1,[458, 27]), (1,[58, 247]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C81

namespace C82
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (-1,[235, 47]), (1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 55, 54], ⟨689, false, (19893/40000)⟩⟩, ⟨.polynomial 1, [98, 90, 97, 91, 24], ⟨37, true, (131129/1000000)⟩⟩, ⟨.polynomial 2, [103, 77, 101, 82, 33], ⟨123, true, (110127/1000000)⟩⟩, ⟨.polynomial 3, [102, 76, 101, 78, 16], ⟨24, true, (211557/1000000)⟩⟩, ⟨.polynomial 4, [103, 70, 102, 74, 17], ⟨29, true, (108727/1000000)⟩⟩, ⟨.polynomial 5, [69, 59, 68, 62, 14], ⟨136, true, (55193/500000)⟩⟩, ⟨.polynomial 6, [2, 51, 97, 79, 23], ⟨48, true, (78167/500000)⟩⟩, ⟨.polynomial 7, [106, 71, 98, 4, 24], ⟨13, true, (108819/1000000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (108819/1000000)⟩, ⟨48, true, (78167/500000)⟩, ⟨136, true, (55193/500000)⟩, ⟨29, true, (108727/1000000)⟩, ⟨24, true, (211557/1000000)⟩, ⟨123, true, (110127/1000000)⟩, ⟨37, true, (131129/1000000)⟩, ⟨689, false, (19893/40000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 48, 65, 58, 16], ⟨149, true, (2833/25000)⟩⟩, ⟨.polynomial 9, [73, 43, 67, 55, 12], ⟨137, true, (60251/500000)⟩⟩, ⟨.polynomial 10, [94, 78, 93, 79, 9], ⟨26, true, (52173/500000)⟩⟩, ⟨.polynomial 11, [95, 77, 92, 80, 40], ⟨689, true, (31749/200000)⟩⟩, ⟨.polynomial 12, [85, 49, 78, 60, 26], ⟨489, true, (11039/100000)⟩⟩, ⟨.polynomial 13, [80, 64, 79, 65, 31], ⟨789, true, (30293/250000)⟩⟩, ⟨.polynomial 14, [85, 1, 80, 61, 30], ⟨589, true, (109509/1000000)⟩⟩, ⟨.polynomial 15, [80, 4, 107, 94, 111, 89, 42], ⟨256, true, (13257/125000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (13257/125000)⟩, ⟨589, true, (109509/1000000)⟩, ⟨789, true, (30293/250000)⟩, ⟨489, true, (11039/100000)⟩, ⟨689, true, (31749/200000)⟩, ⟨26, true, (52173/500000)⟩, ⟨137, true, (60251/500000)⟩, ⟨149, true, (2833/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 114, 107, 94, 8, 89, 43], ⟨128, true, (298191/1000000)⟩⟩, ⟨.polynomial 17, [86, 110, 101, 94, 115, 71, 21], ⟨26, true, (22783/200000)⟩⟩, ⟨.polynomial 18, [64, 69, 52, 78, 63, 70, 24], ⟨478, true, (112813/1000000)⟩⟩, ⟨.polynomial 19, [4, 93, 85, 68, 90, 62, 33], ⟨469, true, (61407/500000)⟩⟩, ⟨.polynomial 20, [118, 62, 86, 110, 15, 1, 40], ⟨247, true, (1863/15625)⟩⟩, ⟨.polynomial 21, [119, 54, 87, 108, 16, 55, 41], ⟨127, true, (29183/250000)⟩⟩, ⟨.polynomial 22, [74, 5, 89, 80, 99, 56, 22], ⟨237, true, (115399/1000000)⟩⟩, ⟨.polynomial 23, [103, 59, 98, 79, 20, 67, 33], ⟨267, true, (19699/200000)⟩⟩]
def state2 : List Endpoint := [⟨267, true, (19699/200000)⟩, ⟨237, true, (115399/1000000)⟩, ⟨127, true, (29183/250000)⟩, ⟨247, true, (1863/15625)⟩, ⟨469, true, (61407/500000)⟩, ⟨478, true, (112813/1000000)⟩, ⟨26, true, (22783/200000)⟩, ⟨128, true, (298191/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [99, 108, 115, 93, 123, 67, 55], ⟨168, true, (61331/500000)⟩⟩, ⟨.polynomial 25, [90, 109, 117, 80, 121, 68, 52], ⟨568, true, (5219/50000)⟩⟩, ⟨.polynomial 26, [123, 60, 117, 79, 18, 7, 36], ⟨78, true, (35343/250000)⟩⟩, ⟨.polynomial 27, [92, 60, 77, 79, 91, 65, 35], ⟨479, true, (25007/250000)⟩⟩, ⟨.polynomial 28, [10, 112, 97], ⟨28, true, (59983/200000)⟩⟩, ⟨.polynomial 29, [55, 27, 118], ⟨357, false, (10188/15625)⟩⟩, ⟨.polynomial 30, [120, 112, 2], ⟨49, true, (71507/250000)⟩⟩, ⟨.polynomial 31, [4, 113, 17], ⟨89, true, (44443/125000)⟩⟩]
def state3 : List Endpoint := [⟨89, true, (44443/125000)⟩, ⟨49, true, (71507/250000)⟩, ⟨357, false, (10188/15625)⟩, ⟨28, true, (59983/200000)⟩, ⟨479, true, (25007/250000)⟩, ⟨78, true, (35343/250000)⟩, ⟨568, true, (5219/50000)⟩, ⟨168, true, (61331/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [9, 99, 84], ⟨239, true, (301399/1000000)⟩⟩, ⟨.polynomial 33, [17, 102, 7], ⟨258, true, (75859/250000)⟩⟩, ⟨.polynomial 34, [10, 101, 66], ⟨269, true, (56899/200000)⟩⟩, ⟨.polynomial 35, [104, 47, 23], ⟨269, false, (618871/1000000)⟩⟩, ⟨.polynomial 36, [103, 48, 22], ⟨278, false, (164111/250000)⟩⟩, ⟨.polynomial 37, [100, 91, 17], ⟨349, true, (154407/500000)⟩⟩, ⟨.polynomial 38, [32, 93, 13], ⟨138, true, (10189/31250)⟩⟩, ⟨.polynomial 39, [85, 20, 73], ⟨148, true, (298813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨138, true, (10189/31250)⟩, ⟨349, true, (154407/500000)⟩, ⟨278, false, (164111/250000)⟩, ⟨269, false, (618871/1000000)⟩, ⟨269, true, (56899/200000)⟩, ⟨258, true, (75859/250000)⟩, ⟨239, true, (301399/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨148, true, (298813/1000000)⟩, ⟨138, true, (10189/31250)⟩, ⟨349, true, (154407/500000)⟩, ⟨278, false, (164111/250000)⟩, ⟨269, false, (618871/1000000)⟩, ⟨269, true, (56899/200000)⟩, ⟨258, true, (75859/250000)⟩, ⟨239, true, (301399/1000000)⟩, ⟨89, true, (44443/125000)⟩, ⟨49, true, (71507/250000)⟩, ⟨357, false, (10188/15625)⟩, ⟨28, true, (59983/200000)⟩, ⟨479, true, (25007/250000)⟩, ⟨78, true, (35343/250000)⟩, ⟨127, true, (29183/250000)⟩, ⟨247, true, (1863/15625)⟩, ⟨26, true, (22783/200000)⟩, ⟨256, true, (13257/125000)⟩, ⟨589, true, (109509/1000000)⟩, ⟨489, true, (11039/100000)⟩, ⟨137, true, (60251/500000)⟩, ⟨149, true, (2833/25000)⟩, ⟨13, true, (108819/1000000)⟩, ⟨48, true, (78167/500000)⟩, ⟨29, true, (108727/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨148, false, (75093/100000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨378, false, (133109440723/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨349, false, (40987322067/50000000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨125, false, (82552033667/100000000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨58, false, (871483204633/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨39, false, (259056951/312500000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨29, false, (265064995323/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨25, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123839/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (357223731169/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (33618335909/62500000000)⟩, ⟨34, true, (3618197361/10000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 22, 24, 25, 27, 30, 31, 32, 33, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 79, 80, 81, 83, 86, 87, 88, 90, 92, 93, 94, 95, 96, 99, 101, 102, 103, 104, 105, 106, 107, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 139, 140, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [56, 4], ⟨129, true, (110217/1000000)⟩⟩, ⟨.polynomial 41, [12, 4], ⟨27, true, (107463/1000000)⟩⟩, ⟨.polynomial 42, [101, 32], ⟨37, true, (133789/1000000)⟩⟩, ⟨.polynomial 43, [69, 13], ⟨358, true, (101173/1000000)⟩⟩, ⟨.polynomial 44, [76, 40], ⟨357, true, (152993/1000000)⟩⟩, ⟨.polynomial 45, [92], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 46, [80], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [60, 87, 102, 5, 30, 88, 70], ⟨478, true, (25321/200000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (25321/200000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (152993/1000000)⟩, ⟨358, true, (101173/1000000)⟩, ⟨37, true, (133789/1000000)⟩, ⟨27, true, (107463/1000000)⟩, ⟨129, true, (110217/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 0,5, false⟩, [60, 86, 98, 24, 61, 52], ⟨56, false, (174923/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,9, false⟩, [61, 87, 99, 25, 60, 52], ⟨69, false, (667087/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [62, 88, 100, 26, 34, 47], ⟨269, false, (113759/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 89, 101, 27, 109, 95, 74], ⟨456, true, (136639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 90, 102, 28, 106, 18], ⟨568, true, (53893/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [65, 91, 103, 29, 21, 89], ⟨689, true, (171233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 82, 104, 114, 110, 86, 6], ⟨467, true, (12969/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 83, 105, 115, 24, 17, 34], ⟨469, true, (86443/500000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (86443/500000)⟩, ⟨467, true, (12969/100000)⟩, ⟨689, true, (171233/1000000)⟩, ⟨568, true, (53893/500000)⟩, ⟨456, true, (136639/1000000)⟩, ⟨269, false, (113759/200000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 84, 106, 116, 109, 36, 71], ⟨167, true, (48797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 82, 105, 14, 115, 92, 79], ⟨457, true, (58663/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 83, 106, 15, 112, 14, 36], ⟨578, true, (131243/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [65, 1, 114, 115, 69, 55], ⟨347, false, (330593/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 32, 108, 116, 36, 102, 25], ⟨267, true, (23613/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [66, 33, 109, 117, 32, 102, 97], ⟨278, true, (66049/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [67, 34, 110, 118, 112, 82, 8], ⟨678, true, (102163/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [14, 80, 114, 118, 115, 81, 79], ⟨179, true, (58861/500000)⟩⟩]
def state7 : List Endpoint := [⟨179, true, (58861/500000)⟩, ⟨678, true, (102163/1000000)⟩, ⟨278, true, (66049/200000)⟩, ⟨267, true, (23613/200000)⟩, ⟨347, false, (330593/500000)⟩, ⟨578, true, (131243/1000000)⟩, ⟨457, true, (58663/500000)⟩, ⟨167, true, (48797/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [68, 5, 37, 119, 72, 56], ⟨378, false, (240951/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [15, 79, 113, 116, 123, 13, 87], ⟨457, true, (62507/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [16, 80, 114, 117, 120, 13, 44], ⟨578, true, (357/2500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [69, 100, 109, 113, 107, 22, 1], ⟨567, true, (13261/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 89, 42, 43, 107, 90, 86], ⟨579, true, (56379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [69, 41, 106, 44, 132, 126, 121], ⟨17, true, (28217/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [69, 89, 44, 110, 111, 93, 30], ⟨478, true, (6857/50000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [20, 85, 108, 10, 107, 17], ⟨789, true, (35367/250000)⟩⟩]
def state8 : List Endpoint := [⟨789, true, (35367/250000)⟩, ⟨478, true, (6857/50000)⟩, ⟨17, true, (28217/250000)⟩, ⟨579, true, (56379/500000)⟩, ⟨567, true, (13261/125000)⟩, ⟨578, true, (357/2500)⟩, ⟨457, true, (62507/500000)⟩, ⟨378, false, (240951/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨789, true, (35367/250000)⟩, ⟨478, true, (6857/50000)⟩, ⟨17, true, (28217/250000)⟩, ⟨579, true, (56379/500000)⟩, ⟨567, true, (13261/125000)⟩, ⟨578, true, (357/2500)⟩, ⟨457, true, (62507/500000)⟩, ⟨378, false, (240951/500000)⟩, ⟨179, true, (58861/500000)⟩, ⟨678, true, (102163/1000000)⟩, ⟨278, true, (66049/200000)⟩, ⟨347, false, (330593/500000)⟩, ⟨167, true, (48797/500000)⟩, ⟨469, true, (86443/500000)⟩, ⟨467, true, (12969/100000)⟩, ⟨689, true, (171233/1000000)⟩, ⟨568, true, (53893/500000)⟩, ⟨456, true, (136639/1000000)⟩, ⟨269, false, (113759/200000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (152993/1000000)⟩, ⟨129, true, (110217/1000000)⟩, ⟨138, true, (10189/31250)⟩, ⟨239, true, (301399/1000000)⟩, ⟨28, true, (59983/200000)⟩, ⟨78, true, (35343/250000)⟩, ⟨256, true, (13257/125000)⟩, ⟨137, true, (60251/500000)⟩, ⟨149, true, (2833/25000)⟩, ⟨13, true, (108819/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨148, false, (75093/100000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨349, false, (40987322067/50000000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨125, false, (82552033667/100000000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨58, false, (871483204633/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123839/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (33618335909/62500000000)⟩, ⟨34, true, (3618197361/10000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 31, 33, 39, 43, 45, 49, 52, 53, 54, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 127, 128, 129, 131, 133, 134, 135, 136, 137] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [11, 14, 70, 73, 32, 93, 2], ⟨16, true, (5333/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 1,9, false⟩, [42, 14, 69, 74, 39, 36], ⟨169, false, (117169/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 63, 32, 25, 101, 100, 99], ⟨27, true, (118581/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 12, 72, 73, 102, 0, 30], ⟨26, true, (34467/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [40, 63, 5, 67, 46, 76], ⟨347, false, (647101/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [41, 64, 6, 68, 79, 30], ⟨137, true, (126329/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [40, 65, 11, 67, 104, 103, 33], ⟨27, true, (34333/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [41, 66, 12, 68, 102, 39, 101], ⟨37, true, (11027/62500)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (11027/62500)⟩, ⟨27, true, (34333/250000)⟩, ⟨137, true, (126329/1000000)⟩, ⟨347, false, (647101/1000000)⟩, ⟨26, true, (34467/250000)⟩, ⟨27, true, (118581/1000000)⟩, ⟨169, false, (117169/200000)⟩, ⟨16, true, (5333/40000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [41, 8, 16, 67, 7, 97, 96], ⟨67, true, (126337/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [42, 9, 17, 68, 31, 93, 35], ⟨237, true, (159223/1000000)⟩⟩, ⟨.polynomial 47, [90, 67], ⟨48, true, (38603/200000)⟩⟩, ⟨.polynomial 48, [87, 68], ⟨89, true, (96863/250000)⟩⟩, ⟨.polynomial 49, [5, 103, 91], ⟨25, true, (80833/250000)⟩⟩, ⟨.polynomial 50, [9, 102, 91], ⟨28, true, (80967/250000)⟩⟩, ⟨.polynomial 51, [6, 101, 81], ⟨39, true, (5663/15625)⟩⟩, ⟨.polynomial 52, [107, 106, 21], ⟨45, true, (155507/500000)⟩⟩]
def state10 : List Endpoint := [⟨45, true, (155507/500000)⟩, ⟨39, true, (5663/15625)⟩, ⟨28, true, (80967/250000)⟩, ⟨25, true, (80833/250000)⟩, ⟨89, true, (96863/250000)⟩, ⟨48, true, (38603/200000)⟩, ⟨237, true, (159223/1000000)⟩, ⟨67, true, (126337/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [108, 18, 79], ⟨14, true, (74717/250000)⟩⟩, ⟨.polynomial 54, [108, 45, 22], ⟨58, true, (94293/250000)⟩⟩, ⟨.polynomial 55, [9, 105, 76], ⟨69, true, (312337/1000000)⟩⟩, ⟨.polynomial 56, [9, 96, 86], ⟨239, true, (345223/1000000)⟩⟩, ⟨.polynomial 57, [49, 98, 36], ⟨258, true, (153421/500000)⟩⟩, ⟨.polynomial 58, [100, 98, 24], ⟨259, true, (149379/500000)⟩⟩, ⟨.polynomial 59, [95, 92, 36], ⟨347, true, (31569/100000)⟩⟩, ⟨.polynomial 60, [96, 91, 36], ⟨349, true, (179443/500000)⟩⟩]
def state11 : List Endpoint := [⟨349, true, (179443/500000)⟩, ⟨347, true, (31569/100000)⟩, ⟨259, true, (149379/500000)⟩, ⟨258, true, (153421/500000)⟩, ⟨239, true, (345223/1000000)⟩, ⟨69, true, (312337/1000000)⟩, ⟨58, true, (94293/250000)⟩, ⟨14, true, (74717/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [18, 91, 32], ⟨139, true, (337051/1000000)⟩⟩, ⟨.polynomial 62, [95, 94, 34], ⟨378, true, (288163/1000000)⟩⟩, ⟨.polynomial 0, [95, 94, 41], ⟨389, true, (357233/1000000)⟩⟩, ⟨.polynomial 63, [90, 28, 86], ⟨148, true, (16157/50000)⟩⟩, ⟨.polynomial 64, [89, 33, 87], ⟨158, true, (411/1250)⟩⟩, ⟨.polynomial 65, [41, 37, 87], ⟨169, true, (77079/250000)⟩⟩, ⟨.polynomial 4, [127, 106, 16, 54, 75], ⟨29, true, (120441/1000000)⟩⟩, ⟨.polynomial 66, [117, 102, 53, 106, 73], ⟨235, true, (210911/1000000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (210911/1000000)⟩, ⟨29, true, (120441/1000000)⟩, ⟨169, true, (77079/250000)⟩, ⟨158, true, (411/1250)⟩, ⟨148, true, (16157/50000)⟩, ⟨389, true, (357233/1000000)⟩, ⟨378, true, (288163/1000000)⟩, ⟨139, true, (337051/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [106, 102, 105, 26, 27], ⟨136, true, (23579/200000)⟩⟩, ⟨.polynomial 68, [98, 64, 97, 5, 54], ⟨489, true, (132649/1000000)⟩⟩, ⟨.polynomial 69, [99, 94, 98, 5, 55], ⟨589, true, (64097/500000)⟩⟩, ⟨.polynomial 7, [132, 109, 18, 57, 83], ⟨13, true, (21121/125000)⟩⟩, ⟨.polynomial 8, [110, 96, 11, 102, 76], ⟨149, true, (30393/250000)⟩⟩, ⟨.polynomial 70, [19, 115, 126, 16, 94], ⟨568, true, (111597/1000000)⟩⟩, ⟨.polynomial 11, [127, 114, 26, 116, 95], ⟨689, true, (176439/1000000)⟩⟩, ⟨.polynomial 71, [116, 0, 115, 97, 57], ⟨789, true, (142319/1000000)⟩⟩]
def state13 : List Endpoint := [⟨789, true, (142319/1000000)⟩, ⟨689, true, (176439/1000000)⟩, ⟨568, true, (111597/1000000)⟩, ⟨149, true, (30393/250000)⟩, ⟨13, true, (21121/125000)⟩, ⟨589, true, (64097/500000)⟩, ⟨489, true, (132649/1000000)⟩, ⟨136, true, (23579/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨789, true, (142319/1000000)⟩, ⟨568, true, (111597/1000000)⟩, ⟨149, true, (30393/250000)⟩, ⟨13, true, (21121/125000)⟩, ⟨589, true, (64097/500000)⟩, ⟨489, true, (132649/1000000)⟩, ⟨136, true, (23579/200000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨29, true, (120441/1000000)⟩, ⟨169, true, (77079/250000)⟩, ⟨148, true, (16157/50000)⟩, ⟨389, true, (357233/1000000)⟩, ⟨378, true, (288163/1000000)⟩, ⟨349, true, (179443/500000)⟩, ⟨347, true, (31569/100000)⟩, ⟨259, true, (149379/500000)⟩, ⟨239, true, (345223/1000000)⟩, ⟨69, true, (312337/1000000)⟩, ⟨14, true, (74717/250000)⟩, ⟨45, true, (155507/500000)⟩, ⟨39, true, (5663/15625)⟩, ⟨28, true, (80967/250000)⟩, ⟨25, true, (80833/250000)⟩, ⟨48, true, (38603/200000)⟩, ⟨67, true, (126337/1000000)⟩, ⟨37, true, (11027/62500)⟩, ⟨27, true, (34333/250000)⟩, ⟨347, false, (647101/1000000)⟩, ⟨169, false, (117169/200000)⟩, ⟨17, true, (28217/250000)⟩, ⟨579, true, (56379/500000)⟩, ⟨567, true, (13261/125000)⟩, ⟨457, true, (62507/500000)⟩, ⟨179, true, (58861/500000)⟩, ⟨278, true, (66049/200000)⟩, ⟨167, true, (48797/500000)⟩, ⟨467, true, (12969/100000)⟩, ⟨456, true, (136639/1000000)⟩, ⟨269, false, (113759/200000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨148, false, (75093/100000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨125, false, (82552033667/100000000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨58, false, (871483204633/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (123839/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (33618335909/62500000000)⟩, ⟨34, true, (3618197361/10000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 38, 42, 43, 44, 46, 48, 50, 52, 54, 57, 58, 59, 60, 61, 62, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 135, 136, 137, 139] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [69, 99, 2, 98, 73, 29, 41], ⟨79, true, (24879/250000)⟩⟩, ⟨.polynomial 73, [20, 35, 75, 27, 24, 89, 61], ⟨247, true, (15311/100000)⟩⟩, ⟨.polynomial 74, [79, 23, 19, 95, 22, 89, 55], ⟨36, true, (4267/40000)⟩⟩, ⟨.polynomial 75, [95, 9, 40, 45, 93, 83, 54], ⟨256, true, (12419/100000)⟩⟩, ⟨.polynomial 17, [91, 24, 100, 20, 25, 81, 51], ⟨26, true, (140389/1000000)⟩⟩, ⟨.polynomial 18, [77, 16, 73, 18, 15, 81, 53], ⟨478, true, (70037/500000)⟩⟩, ⟨.polynomial 76, [95, 36, 11, 94, 91, 38, 62], ⟨578, true, (149957/1000000)⟩⟩, ⟨.polynomial 21, [28, 40, 92, 36, 15, 75, 66], ⟨127, true, (4629/31250)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (4629/31250)⟩, ⟨578, true, (149957/1000000)⟩, ⟨478, true, (70037/500000)⟩, ⟨26, true, (140389/1000000)⟩, ⟨256, true, (12419/100000)⟩, ⟨36, true, (4267/40000)⟩, ⟨247, true, (15311/100000)⟩, ⟨79, true, (24879/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [103, 43, 99, 87, 50, 44, 59], ⟨267, true, (129591/1000000)⟩⟩, ⟨.polynomial 77, [92, 105, 27, 87, 12, 80, 74], ⟨168, true, (128913/1000000)⟩⟩, ⟨.polynomial 26, [111, 78, 28, 22, 13, 4, 61], ⟨78, true, (40961/250000)⟩⟩, ⟨.polynomial 27, [95, 44, 86, 87, 94, 41, 61], ⟨479, true, (29793/250000)⟩⟩, ⟨.polynomial 28, [7, 108, 99], ⟨28, true, (326389/1000000)⟩⟩, ⟨.polynomial 78, [10, 109, 91], ⟨38, true, (11707/40000)⟩⟩, ⟨.polynomial 30, [113, 13, 2], ⟨49, true, (38961/125000)⟩⟩, ⟨.polynomial 79, [113, 4, 8], ⟨58, true, (406801/1000000)⟩⟩]
def state15 : List Endpoint := [⟨58, true, (406801/1000000)⟩, ⟨49, true, (38961/125000)⟩, ⟨38, true, (11707/40000)⟩, ⟨28, true, (326389/1000000)⟩, ⟨479, true, (29793/250000)⟩, ⟨78, true, (40961/250000)⟩, ⟨168, true, (128913/1000000)⟩, ⟨267, true, (129591/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [40, 15, 83], ⟨69, true, (318853/1000000)⟩⟩, ⟨.polynomial 31, [6, 16, 17], ⟨89, true, (405679/1000000)⟩⟩, ⟨.polynomial 33, [14, 105, 19], ⟨258, true, (328787/1000000)⟩⟩, ⟨.polynomial 38, [25, 97, 9], ⟨138, true, (10619/31250)⟩⟩, ⟨.polynomial 39, [92, 14, 88], ⟨148, true, (163037/500000)⟩⟩, ⟨.polynomial 40, [30, 59], ⟨129, true, (13689/100000)⟩⟩, ⟨.polynomial 81, [40, 84], ⟨15, true, (1757/15625)⟩⟩, ⟨.polynomial 44, [37, 75], ⟨357, true, (21639/125000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (21639/125000)⟩, ⟨15, true, (1757/15625)⟩, ⟨129, true, (13689/100000)⟩, ⟨148, true, (163037/500000)⟩, ⟨138, true, (10619/31250)⟩, ⟨258, true, (328787/1000000)⟩, ⟨89, true, (405679/1000000)⟩, ⟨69, true, (318853/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [90, 111, 120, 19, 32, 77], ⟨269, false, (141721/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [91, 112, 121, 20, 44, 117, 99], ⟨456, true, (70931/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [92, 113, 122, 21, 10, 7], ⟨568, true, (120011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [93, 114, 123, 22, 56, 19, 95], ⟨167, true, (21047/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [94, 115, 124, 23, 10, 113], ⟨689, true, (179413/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [93, 5, 127, 54, 92, 78], ⟨378, false, (239259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [93, 108, 126, 27, 48, 113, 9], ⟨146, true, (185049/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [94, 109, 127, 28, 130, 45, 25], ⟨467, true, (139227/1000000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (139227/1000000)⟩, ⟨146, true, (185049/500000)⟩, ⟨378, false, (239259/500000)⟩, ⟨689, true, (179413/1000000)⟩, ⟨167, true, (21047/200000)⟩, ⟨568, true, (120011/1000000)⟩, ⟨456, true, (70931/500000)⟩, ⟨269, false, (141721/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [95, 110, 128, 29, 17, 45, 37], ⟨469, true, (5009/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [94, 21, 32, 132, 129, 104, 4], ⟨678, true, (103121/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [74, 65, 58, 132, 131, 103, 43], ⟨179, true, (60809/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [74, 102, 34, 59, 54, 9, 108], ⟨457, true, (130683/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [75, 103, 35, 60, 20, 9, 40], ⟨578, true, (80771/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [95, 119, 127, 131, 125, 13, 1], ⟨567, true, (27439/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [95, 110, 30, 36, 53, 111, 107], ⟨579, true, (114857/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [95, 27, 125, 37, 141, 57, 136], ⟨17, true, (114991/1000000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (114991/1000000)⟩, ⟨579, true, (114857/1000000)⟩, ⟨567, true, (27439/250000)⟩, ⟨578, true, (80771/500000)⟩, ⟨457, true, (130683/1000000)⟩, ⟨179, true, (60809/500000)⟩, ⟨678, true, (103121/1000000)⟩, ⟨469, true, (5009/25000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨17, true, (114991/1000000)⟩, ⟨579, true, (114857/1000000)⟩, ⟨567, true, (27439/250000)⟩, ⟨578, true, (80771/500000)⟩, ⟨457, true, (130683/1000000)⟩, ⟨179, true, (60809/500000)⟩, ⟨678, true, (103121/1000000)⟩, ⟨469, true, (5009/25000)⟩, ⟨467, true, (139227/1000000)⟩, ⟨146, true, (185049/500000)⟩, ⟨378, false, (239259/500000)⟩, ⟨689, true, (179413/1000000)⟩, ⟨167, true, (21047/200000)⟩, ⟨568, true, (120011/1000000)⟩, ⟨456, true, (70931/500000)⟩, ⟨269, false, (141721/250000)⟩, ⟨15, true, (1757/15625)⟩, ⟨129, true, (13689/100000)⟩, ⟨148, true, (163037/500000)⟩, ⟨138, true, (10619/31250)⟩, ⟨69, true, (318853/1000000)⟩, ⟨38, true, (11707/40000)⟩, ⟨28, true, (326389/1000000)⟩, ⟨78, true, (40961/250000)⟩, ⟨168, true, (128913/1000000)⟩, ⟨267, true, (129591/1000000)⟩, ⟨127, true, (4629/31250)⟩, ⟨256, true, (12419/100000)⟩, ⟨79, true, (24879/250000)⟩, ⟨149, true, (30393/250000)⟩, ⟨13, true, (21121/125000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨239, true, (345223/1000000)⟩, ⟨14, true, (74717/250000)⟩, ⟨25, true, (80833/250000)⟩, ⟨27, true, (34333/250000)⟩, ⟨347, false, (647101/1000000)⟩, ⟨169, false, (117169/200000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨148, false, (75093/100000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨125, false, (82552033667/100000000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (33618335909/62500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 26, 27, 29, 30, 31, 32, 36, 39, 42, 43, 47, 56, 58, 62, 66, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 142, 143] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [54, 68, 26, 85, 86, 72, 18], ⟨478, true, (140211/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [16, 66, 84, 26, 83, 12], ⟨789, true, (143287/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 10, 79, 82, 32, 35, 2], ⟨16, true, (15303/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [39, 11, 80, 83, 44, 91, 29], ⟨126, true, (232327/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 10, 80, 81, 103, 39, 26], ⟨26, true, (5879/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [50, 71, 4, 75, 86, 24], ⟨137, true, (128033/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [49, 72, 9, 74, 40, 104, 28], ⟨27, true, (145321/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [50, 73, 10, 75, 104, 37, 28], ⟨37, true, (224551/1000000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (224551/1000000)⟩, ⟨27, true, (145321/1000000)⟩, ⟨137, true, (128033/1000000)⟩, ⟨26, true, (5879/40000)⟩, ⟨126, true, (232327/1000000)⟩, ⟨16, true, (15303/100000)⟩, ⟨789, true, (143287/1000000)⟩, ⟨478, true, (140211/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [45, 73, 13, 20, 49, 99, 40], ⟨237, true, (167833/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [51, 7, 14, 75, 6, 102, 29], ⟨67, true, (135907/1000000)⟩⟩, ⟨.polynomial 49, [3, 105, 95], ⟨25, true, (331321/1000000)⟩⟩, ⟨.polynomial 50, [6, 104, 95], ⟨28, true, (13319/40000)⟩⟩, ⟨.polynomial 51, [4, 40, 86], ⟨39, true, (417067/1000000)⟩⟩, ⟨.polynomial 52, [109, 108, 17], ⟨45, true, (316683/1000000)⟩⟩, ⟨.polynomial 53, [110, 14, 84], ⟨14, true, (300991/1000000)⟩⟩, ⟨.polynomial 54, [110, 38, 18], ⟨58, true, (209193/500000)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (209193/500000)⟩, ⟨14, true, (300991/1000000)⟩, ⟨45, true, (316683/1000000)⟩, ⟨39, true, (417067/1000000)⟩, ⟨28, true, (13319/40000)⟩, ⟨25, true, (331321/1000000)⟩, ⟨67, true, (135907/1000000)⟩, ⟨237, true, (167833/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 55, [6, 44, 81], ⟨69, true, (328423/1000000)⟩⟩, ⟨.polynomial 82, [40, 45, 15], ⟨89, true, (406647/1000000)⟩⟩, ⟨.polynomial 56, [9, 101, 92], ⟨239, true, (353833/1000000)⟩⟩, ⟨.polynomial 57, [46, 103, 32], ⟨258, true, (337201/1000000)⟩⟩, ⟨.polynomial 58, [105, 103, 21], ⟨259, true, (300857/1000000)⟩⟩, ⟨.polynomial 83, [17, 105, 45], ⟨128, true, (2839/6250)⟩⟩, ⟨.polynomial 59, [102, 99, 30], ⟨347, true, (325227/1000000)⟩⟩, ⟨.polynomial 60, [103, 98, 30], ⟨349, true, (9659/25000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (9659/25000)⟩, ⟨347, true, (325227/1000000)⟩, ⟨128, true, (2839/6250)⟩, ⟨259, true, (300857/1000000)⟩, ⟨258, true, (337201/1000000)⟩, ⟨239, true, (353833/1000000)⟩, ⟨89, true, (406647/1000000)⟩, ⟨69, true, (328423/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 61, [18, 98, 29], ⟨139, true, (342651/1000000)⟩⟩, ⟨.polynomial 62, [102, 101, 31], ⟨378, true, (289121/1000000)⟩⟩, ⟨.polynomial 0, [102, 101, 37], ⟨389, true, (365413/1000000)⟩⟩, ⟨.polynomial 63, [97, 26, 93], ⟨148, true, (326211/1000000)⟩⟩, ⟨.polynomial 64, [96, 31, 94], ⟨158, true, (173771/500000)⟩⟩, ⟨.polynomial 65, [41, 34, 94], ⟨169, true, (319853/1000000)⟩⟩, ⟨.polynomial 4, [128, 112, 18, 47, 83], ⟨29, true, (66159/500000)⟩⟩, ⟨.polynomial 68, [103, 60, 102, 3, 71], ⟨489, true, (13609/100000)⟩⟩]
def state22 : List Endpoint := [⟨489, true, (13609/100000)⟩, ⟨29, true, (66159/500000)⟩, ⟨169, true, (319853/1000000)⟩, ⟨158, true, (173771/500000)⟩, ⟨148, true, (326211/1000000)⟩, ⟨389, true, (365413/1000000)⟩, ⟨378, true, (289121/1000000)⟩, ⟨139, true, (342651/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨489, true, (13609/100000)⟩, ⟨29, true, (66159/500000)⟩, ⟨169, true, (319853/1000000)⟩, ⟨158, true, (173771/500000)⟩, ⟨148, true, (326211/1000000)⟩, ⟨389, true, (365413/1000000)⟩, ⟨378, true, (289121/1000000)⟩, ⟨139, true, (342651/1000000)⟩, ⟨349, true, (9659/25000)⟩, ⟨347, true, (325227/1000000)⟩, ⟨128, true, (2839/6250)⟩, ⟨259, true, (300857/1000000)⟩, ⟨258, true, (337201/1000000)⟩, ⟨239, true, (353833/1000000)⟩, ⟨89, true, (406647/1000000)⟩, ⟨69, true, (328423/1000000)⟩, ⟨58, true, (209193/500000)⟩, ⟨14, true, (300991/1000000)⟩, ⟨45, true, (316683/1000000)⟩, ⟨39, true, (417067/1000000)⟩, ⟨28, true, (13319/40000)⟩, ⟨25, true, (331321/1000000)⟩, ⟨67, true, (135907/1000000)⟩, ⟨37, true, (224551/1000000)⟩, ⟨27, true, (145321/1000000)⟩, ⟨126, true, (232327/1000000)⟩, ⟨17, true, (114991/1000000)⟩, ⟨567, true, (27439/250000)⟩, ⟨578, true, (80771/500000)⟩, ⟨457, true, (130683/1000000)⟩, ⟨179, true, (60809/500000)⟩, ⟨467, true, (139227/1000000)⟩, ⟨146, true, (185049/500000)⟩, ⟨167, true, (21047/200000)⟩, ⟨456, true, (70931/500000)⟩, ⟨269, false, (141721/250000)⟩, ⟨15, true, (1757/15625)⟩, ⟨38, true, (11707/40000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨347, false, (647101/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 28, 32, 34, 35, 36, 37, 40, 41, 44, 46, 47, 48, 53, 63, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 84, [18, 67, 36, 71, 42], ⟨59, true, (65211/500000)⟩⟩, ⟨.polynomial 69, [73, 68, 72, 4, 43], ⟨589, true, (13389/100000)⟩⟩, ⟨.polynomial 7, [99, 83, 19, 45, 58], ⟨13, true, (33929/200000)⟩⟩, ⟨.polynomial 85, [100, 7, 20, 13, 59], ⟨18, true, (23853/125000)⟩⟩, ⟨.polynomial 8, [85, 71, 11, 77, 54], ⟨149, true, (122367/1000000)⟩⟩, ⟨.polynomial 70, [21, 89, 98, 17, 69], ⟨568, true, (61637/500000)⟩⟩, ⟨.polynomial 11, [99, 88, 20, 90, 70], ⟨689, true, (179571/1000000)⟩⟩, ⟨.polynomial 71, [90, 0, 89, 72, 42], ⟨789, true, (143313/1000000)⟩⟩]
def state23 : List Endpoint := [⟨789, true, (143313/1000000)⟩, ⟨689, true, (179571/1000000)⟩, ⟨568, true, (61637/500000)⟩, ⟨149, true, (122367/1000000)⟩, ⟨18, true, (23853/125000)⟩, ⟨13, true, (33929/200000)⟩, ⟨589, true, (13389/100000)⟩, ⟨59, true, (65211/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 86, [17, 7, 82, 26, 16, 103, 70], ⟨479, true, (30759/250000)⟩⟩, ⟨.polynomial 72, [76, 105, 4, 104, 80, 35, 51], ⟨79, true, (50201/500000)⟩⟩, ⟨.polynomial 16, [91, 30, 27, 100, 7, 96, 64], ⟨34, true, (184083/500000)⟩⟩, ⟨.polynomial 74, [86, 31, 26, 101, 30, 95, 64], ⟨36, true, (57601/500000)⟩⟩, ⟨.polynomial 87, [14, 102, 87, 22, 19, 96, 65], ⟨136, true, (119291/1000000)⟩⟩, ⟨.polynomial 75, [102, 0, 47, 56, 100, 91, 64], ⟨256, true, (31533/250000)⟩⟩, ⟨.polynomial 17, [98, 33, 107, 27, 34, 89, 61], ⟨26, true, (37559/250000)⟩⟩, ⟨.polynomial 18, [85, 20, 81, 23, 19, 89, 63], ⟨478, true, (145293/1000000)⟩⟩]
def state24 : List Endpoint := [⟨478, true, (145293/1000000)⟩, ⟨26, true, (37559/250000)⟩, ⟨256, true, (31533/250000)⟩, ⟨136, true, (119291/1000000)⟩, ⟨36, true, (57601/500000)⟩, ⟨34, true, (184083/500000)⟩, ⟨79, true, (50201/500000)⟩, ⟨479, true, (30759/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [113, 85, 12, 103, 36, 48, 70], ⟨46, true, (179787/1000000)⟩⟩, ⟨.polynomial 89, [115, 46, 55, 113, 38, 26, 79], ⟨247, true, (159243/1000000)⟩⟩, ⟨.polynomial 21, [38, 48, 100, 44, 19, 84, 76], ⟨127, true, (153869/1000000)⟩⟩, ⟨.polynomial 90, [56, 49, 24, 45, 38, 85, 77], ⟨137, true, (67533/500000)⟩⟩, ⟨.polynomial 23, [112, 53, 108, 97, 63, 51, 71], ⟨267, true, (67533/500000)⟩⟩, ⟨.polynomial 77, [102, 114, 38, 97, 18, 90, 84], ⟨168, true, (16153/125000)⟩⟩, ⟨.polynomial 26, [11, 88, 39, 28, 19, 6, 73], ⟨78, true, (83333/500000)⟩⟩, ⟨.polynomial 28, [8, 116, 107], ⟨28, true, (84059/250000)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (84059/250000)⟩, ⟨78, true, (83333/500000)⟩, ⟨168, true, (16153/125000)⟩, ⟨267, true, (67533/500000)⟩, ⟨137, true, (67533/500000)⟩, ⟨127, true, (153869/1000000)⟩, ⟨247, true, (159243/1000000)⟩, ⟨46, true, (179787/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 91, [12, 7, 104], ⟨34, true, (387989/1000000)⟩⟩, ⟨.polynomial 78, [13, 118, 101], ⟨38, true, (150601/500000)⟩⟩, ⟨.polynomial 92, [49, 16, 100], ⟨39, true, (417953/1000000)⟩⟩, ⟨.polynomial 30, [123, 17, 18], ⟨49, true, (158219/500000)⟩⟩, ⟨.polynomial 79, [123, 5, 56], ⟨58, true, (52651/125000)⟩⟩, ⟨.polynomial 80, [51, 19, 94], ⟨69, true, (329309/1000000)⟩⟩, ⟨.polynomial 31, [7, 20, 22], ⟨89, true, (410381/1000000)⟩⟩, ⟨.polynomial 33, [17, 115, 25], ⟨258, true, (171203/500000)⟩⟩]
def state26 : List Endpoint := [⟨258, true, (171203/500000)⟩, ⟨89, true, (410381/1000000)⟩, ⟨69, true, (329309/1000000)⟩, ⟨58, true, (52651/125000)⟩, ⟨49, true, (158219/500000)⟩, ⟨39, true, (417953/1000000)⟩, ⟨38, true, (150601/500000)⟩, ⟨34, true, (387989/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 93, [57, 116, 10], ⟨128, true, (454551/1000000)⟩⟩, ⟨.polynomial 39, [103, 17, 99], ⟨148, true, (331293/1000000)⟩⟩, ⟨.polynomial 40, [36, 69], ⟨129, true, (14261/100000)⟩⟩, ⟨.polynomial 81, [52, 95], ⟨15, true, (113247/1000000)⟩⟩, ⟨.polynomial 44, [45, 88], ⟨357, true, (89171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [101, 121, 130, 22, 38, 90], ⟨269, false, (282473/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [102, 122, 131, 23, 56, 127, 110], ⟨456, true, (142787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [103, 123, 132, 24, 10, 7], ⟨568, true, (15573/125000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (15573/125000)⟩, ⟨456, true, (142787/1000000)⟩, ⟨269, false, (282473/500000)⟩, ⟨357, true, (89171/500000)⟩, ⟨15, true, (113247/1000000)⟩, ⟨129, true, (14261/100000)⟩, ⟨148, true, (331293/1000000)⟩, ⟨128, true, (454551/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨568, true, (15573/125000)⟩, ⟨456, true, (142787/1000000)⟩, ⟨269, false, (282473/500000)⟩, ⟨357, true, (89171/500000)⟩, ⟨15, true, (113247/1000000)⟩, ⟨129, true, (14261/100000)⟩, ⟨148, true, (331293/1000000)⟩, ⟨128, true, (454551/1000000)⟩, ⟨89, true, (410381/1000000)⟩, ⟨69, true, (329309/1000000)⟩, ⟨58, true, (52651/125000)⟩, ⟨49, true, (158219/500000)⟩, ⟨39, true, (417953/1000000)⟩, ⟨38, true, (150601/500000)⟩, ⟨34, true, (387989/1000000)⟩, ⟨28, true, (84059/250000)⟩, ⟨78, true, (83333/500000)⟩, ⟨168, true, (16153/125000)⟩, ⟨267, true, (67533/500000)⟩, ⟨137, true, (67533/500000)⟩, ⟨127, true, (153869/1000000)⟩, ⟨247, true, (159243/1000000)⟩, ⟨478, true, (145293/1000000)⟩, ⟨26, true, (37559/250000)⟩, ⟨256, true, (31533/250000)⟩, ⟨136, true, (119291/1000000)⟩, ⟨36, true, (57601/500000)⟩, ⟨79, true, (50201/500000)⟩, ⟨479, true, (30759/250000)⟩, ⟨149, true, (122367/1000000)⟩, ⟨13, true, (33929/200000)⟩, ⟨589, true, (13389/100000)⟩, ⟨489, true, (13609/100000)⟩, ⟨169, true, (319853/1000000)⟩, ⟨349, true, (9659/25000)⟩, ⟨347, true, (325227/1000000)⟩, ⟨259, true, (300857/1000000)⟩, ⟨239, true, (353833/1000000)⟩, ⟨14, true, (300991/1000000)⟩, ⟨45, true, (316683/1000000)⟩, ⟨25, true, (331321/1000000)⟩, ⟨67, true, (135907/1000000)⟩, ⟨37, true, (224551/1000000)⟩, ⟨27, true, (145321/1000000)⟩, ⟨17, true, (114991/1000000)⟩, ⟨567, true, (27439/250000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨347, false, (647101/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 35, 37, 38, 40, 42, 48, 49, 51, 53, 57, 58, 61, 62, 63, 64, 66, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 92, 100, 23, 44, 20, 74], ⟨167, true, (53259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [73, 93, 101, 24, 9, 91], ⟨689, true, (9009/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 5, 104, 44, 71, 59], ⟨378, false, (473327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 87, 103, 29, 41, 92, 9], ⟨146, true, (93231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 88, 104, 30, 107, 39, 26], ⟨467, true, (142621/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [74, 89, 105, 31, 16, 39, 37], ⟨469, true, (41607/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [73, 34, 33, 109, 106, 83, 4], ⟨678, true, (103211/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [56, 52, 48, 109, 108, 82, 40], ⟨179, true, (7697/62500)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (7697/62500)⟩, ⟨678, true, (103211/1000000)⟩, ⟨469, true, (41607/200000)⟩, ⟨467, true, (142621/1000000)⟩, ⟨146, true, (93231/250000)⟩, ⟨378, false, (473327/1000000)⟩, ⟨689, true, (9009/50000)⟩, ⟨167, true, (53259/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 81, 35, 49, 47, 9, 87], ⟨457, true, (131677/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [57, 82, 36, 50, 19, 9, 40], ⟨578, true, (20979/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 98, 104, 108, 103, 13, 1], ⟨567, true, (110641/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 89, 31, 32, 47, 90, 86], ⟨579, true, (2877/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [75, 40, 103, 33, 116, 50, 113], ⟨17, true, (115217/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 86, 104, 31, 103, 11], ⟨789, true, (28781/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [73, 10, 39, 102, 70, 68], ⟨169, false, (937/1600)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [62, 10, 100, 103, 45, 53, 2], ⟨16, true, (153911/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (153911/1000000)⟩, ⟨169, false, (937/1600)⟩, ⟨789, true, (28781/200000)⟩, ⟨17, true, (115217/1000000)⟩, ⟨579, true, (2877/25000)⟩, ⟨567, true, (110641/1000000)⟩, ⟨578, true, (20979/125000)⟩, ⟨457, true, (131677/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 9, 100, 101, 121, 59, 31], ⟨26, true, (151071/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [14, 10, 101, 102, 68, 37, 24], ⟨126, true, (30029/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [71, 92, 8, 94, 58, 122, 33], ⟨27, true, (147333/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [4, 92, 11, 18, 70, 117, 56], ⟨237, true, (169979/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [72, 6, 12, 94, 50, 33, 32], ⟨37, true, (226593/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [73, 7, 13, 95, 5, 121, 30], ⟨67, true, (137553/1000000)⟩⟩, ⟨.polynomial 49, [3, 124, 115], ⟨25, true, (333333/1000000)⟩⟩, ⟨.polynomial 50, [6, 123, 115], ⟨28, true, (337071/1000000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (337071/1000000)⟩, ⟨25, true, (333333/1000000)⟩, ⟨67, true, (137553/1000000)⟩, ⟨37, true, (226593/1000000)⟩, ⟨237, true, (169979/1000000)⟩, ⟨27, true, (147333/1000000)⟩, ⟨126, true, (30029/125000)⟩, ⟨26, true, (151071/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨28, true, (337071/1000000)⟩, ⟨25, true, (333333/1000000)⟩, ⟨67, true, (137553/1000000)⟩, ⟨37, true, (226593/1000000)⟩, ⟨237, true, (169979/1000000)⟩, ⟨27, true, (147333/1000000)⟩, ⟨126, true, (30029/125000)⟩, ⟨789, true, (28781/200000)⟩, ⟨17, true, (115217/1000000)⟩, ⟨579, true, (2877/25000)⟩, ⟨567, true, (110641/1000000)⟩, ⟨578, true, (20979/125000)⟩, ⟨457, true, (131677/1000000)⟩, ⟨179, true, (7697/62500)⟩, ⟨678, true, (103211/1000000)⟩, ⟨469, true, (41607/200000)⟩, ⟨467, true, (142621/1000000)⟩, ⟨146, true, (93231/250000)⟩, ⟨689, true, (9009/50000)⟩, ⟨167, true, (53259/500000)⟩, ⟨568, true, (15573/125000)⟩, ⟨456, true, (142787/1000000)⟩, ⟨269, false, (282473/500000)⟩, ⟨15, true, (113247/1000000)⟩, ⟨129, true, (14261/100000)⟩, ⟨148, true, (331293/1000000)⟩, ⟨38, true, (150601/500000)⟩, ⟨34, true, (387989/1000000)⟩, ⟨78, true, (83333/500000)⟩, ⟨168, true, (16153/125000)⟩, ⟨137, true, (67533/500000)⟩, ⟨256, true, (31533/250000)⟩, ⟨79, true, (50201/500000)⟩, ⟨149, true, (122367/1000000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 37, 38, 40, 41, 43, 48, 51, 53, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [3, 32, 69], ⟨39, true, (83999/200000)⟩⟩, ⟨.polynomial 52, [91, 90, 13], ⟨45, true, (317677/1000000)⟩⟩, ⟨.polynomial 53, [92, 10, 67], ⟨14, true, (301217/1000000)⟩⟩, ⟨.polynomial 54, [92, 31, 14], ⟨58, true, (213749/500000)⟩⟩, ⟨.polynomial 55, [6, 36, 64], ⟨69, true, (66191/200000)⟩⟩, ⟨.polynomial 82, [33, 37, 12], ⟨89, true, (410973/1000000)⟩⟩, ⟨.polynomial 56, [10, 84, 75], ⟨239, true, (355979/1000000)⟩⟩, ⟨.polynomial 57, [38, 86, 27], ⟨258, true, (85929/250000)⟩⟩]
def state31 : List Endpoint := [⟨258, true, (85929/250000)⟩, ⟨239, true, (355979/1000000)⟩, ⟨89, true, (410973/1000000)⟩, ⟨69, true, (66191/200000)⟩, ⟨58, true, (213749/500000)⟩, ⟨14, true, (301217/1000000)⟩, ⟨45, true, (317677/1000000)⟩, ⟨39, true, (83999/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 58, [88, 86, 17], ⟨259, true, (7527/25000)⟩⟩, ⟨.polynomial 83, [15, 88, 38], ⟨128, true, (57807/125000)⟩⟩, ⟨.polynomial 59, [85, 82, 26], ⟨347, true, (328621/1000000)⟩⟩, ⟨.polynomial 60, [86, 81, 26], ⟨349, true, (78807/200000)⟩⟩, ⟨.polynomial 61, [42, 81, 25], ⟨139, true, (175609/500000)⟩⟩, ⟨.polynomial 62, [85, 84, 27], ⟨378, true, (289211/1000000)⟩⟩, ⟨.polynomial 0, [85, 84, 32], ⟨389, true, (18309/50000)⟩⟩, ⟨.polynomial 64, [78, 26, 76], ⟨158, true, (44229/125000)⟩⟩]
def state32 : List Endpoint := [⟨158, true, (44229/125000)⟩, ⟨389, true, (18309/50000)⟩, ⟨378, true, (289211/1000000)⟩, ⟨139, true, (175609/500000)⟩, ⟨349, true, (78807/200000)⟩, ⟨347, true, (328621/1000000)⟩, ⟨128, true, (57807/125000)⟩, ⟨259, true, (7527/25000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [35, 29, 76], ⟨169, true, (32267/100000)⟩⟩, ⟨.polynomial 4, [108, 94, 17, 41, 66], ⟨29, true, (135309/1000000)⟩⟩, ⟨.polynomial 68, [85, 51, 84, 43, 55], ⟨489, true, (137877/1000000)⟩⟩, ⟨.polynomial 84, [17, 81, 42, 85, 56], ⟨59, true, (130967/1000000)⟩⟩, ⟨.polynomial 69, [87, 82, 86, 4, 57], ⟨589, true, (135801/1000000)⟩⟩, ⟨.polynomial 7, [112, 97, 18, 59, 72], ⟨13, true, (169717/1000000)⟩⟩, ⟨.polynomial 85, [113, 47, 19, 12, 73], ⟨18, true, (48577/250000)⟩⟩, ⟨.polynomial 8, [99, 85, 10, 91, 68], ⟨149, true, (24717/200000)⟩⟩]
def state33 : List Endpoint := [⟨149, true, (24717/200000)⟩, ⟨18, true, (48577/250000)⟩, ⟨13, true, (169717/1000000)⟩, ⟨589, true, (135801/1000000)⟩, ⟨59, true, (130967/1000000)⟩, ⟨489, true, (137877/1000000)⟩, ⟨29, true, (135309/1000000)⟩, ⟨169, true, (32267/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 70, [20, 103, 111, 16, 83], ⟨568, true, (125823/1000000)⟩⟩, ⟨.polynomial 11, [112, 102, 19, 104, 84], ⟨689, true, (45069/250000)⟩⟩, ⟨.polynomial 71, [104, 0, 103, 86, 48], ⟨789, true, (143921/1000000)⟩⟩, ⟨.polynomial 86, [16, 7, 96, 25, 15, 116, 84], ⟨479, true, (62333/500000)⟩⟩, ⟨.polynomial 72, [90, 118, 4, 117, 94, 36, 65], ⟨79, true, (100841/1000000)⟩⟩, ⟨.polynomial 74, [99, 29, 24, 113, 28, 108, 77], ⟨36, true, (116223/1000000)⟩⟩, ⟨.polynomial 87, [13, 114, 100, 20, 17, 109, 78], ⟨136, true, (24277/200000)⟩⟩, ⟨.polynomial 75, [114, 0, 52, 69, 112, 104, 77], ⟨256, true, (25369/200000)⟩⟩]
def state34 : List Endpoint := [⟨256, true, (25369/200000)⟩, ⟨136, true, (24277/200000)⟩, ⟨36, true, (116223/1000000)⟩, ⟨79, true, (100841/1000000)⟩, ⟨479, true, (62333/500000)⟩, ⟨789, true, (143921/1000000)⟩, ⟨689, true, (45069/250000)⟩, ⟨568, true, (125823/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 17, [111, 31, 119, 25, 32, 102, 74], ⟨26, true, (37871/250000)⟩⟩, ⟨.polynomial 18, [98, 18, 94, 21, 58, 102, 76], ⟨478, true, (36779/250000)⟩⟩, ⟨.polynomial 88, [125, 98, 11, 115, 34, 51, 83], ⟨46, true, (183143/1000000)⟩⟩, ⟨.polynomial 89, [127, 47, 69, 125, 36, 24, 92], ⟨247, true, (80693/500000)⟩⟩, ⟨.polynomial 21, [36, 49, 113, 44, 18, 97, 89], ⟨127, true, (4861/31250)⟩⟩, ⟨.polynomial 90, [63, 50, 22, 45, 36, 98, 90], ⟨137, true, (3433/25000)⟩⟩, ⟨.polynomial 23, [124, 57, 120, 110, 76, 54, 84], ⟨267, true, (34139/250000)⟩⟩, ⟨.polynomial 77, [115, 126, 36, 110, 17, 103, 97], ⟨168, true, (129257/1000000)⟩⟩]
def state35 : List Endpoint := [⟨168, true, (129257/1000000)⟩, ⟨267, true, (34139/250000)⟩, ⟨137, true, (3433/25000)⟩, ⟨127, true, (4861/31250)⟩, ⟨247, true, (80693/500000)⟩, ⟨46, true, (183143/1000000)⟩, ⟨478, true, (36779/250000)⟩, ⟨26, true, (37871/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨168, true, (129257/1000000)⟩, ⟨267, true, (34139/250000)⟩, ⟨137, true, (3433/25000)⟩, ⟨127, true, (4861/31250)⟩, ⟨247, true, (80693/500000)⟩, ⟨46, true, (183143/1000000)⟩, ⟨478, true, (36779/250000)⟩, ⟨26, true, (37871/250000)⟩, ⟨256, true, (25369/200000)⟩, ⟨136, true, (24277/200000)⟩, ⟨36, true, (116223/1000000)⟩, ⟨79, true, (100841/1000000)⟩, ⟨479, true, (62333/500000)⟩, ⟨789, true, (143921/1000000)⟩, ⟨568, true, (125823/1000000)⟩, ⟨149, true, (24717/200000)⟩, ⟨13, true, (169717/1000000)⟩, ⟨589, true, (135801/1000000)⟩, ⟨489, true, (137877/1000000)⟩, ⟨29, true, (135309/1000000)⟩, ⟨169, true, (32267/100000)⟩, ⟨378, true, (289211/1000000)⟩, ⟨349, true, (78807/200000)⟩, ⟨347, true, (328621/1000000)⟩, ⟨259, true, (7527/25000)⟩, ⟨239, true, (355979/1000000)⟩, ⟨14, true, (301217/1000000)⟩, ⟨45, true, (317677/1000000)⟩, ⟨25, true, (333333/1000000)⟩, ⟨67, true, (137553/1000000)⟩, ⟨37, true, (226593/1000000)⟩, ⟨27, true, (147333/1000000)⟩, ⟨126, true, (30029/125000)⟩, ⟨17, true, (115217/1000000)⟩, ⟨567, true, (110641/1000000)⟩, ⟨578, true, (20979/125000)⟩, ⟨269, false, (282473/500000)⟩, ⟨34, true, (387989/1000000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23, 26, 28, 29, 31, 33, 37, 38, 41, 42, 43, 45, 46, 48, 50, 51, 62, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 26, [37, 65, 26, 21, 16, 6, 50], ⟨78, true, (169243/1000000)⟩⟩, ⟨.polynomial 28, [8, 92, 84], ⟨28, true, (84371/250000)⟩⟩, ⟨.polynomial 91, [12, 7, 81], ⟨34, true, (196183/500000)⟩⟩, ⟨.polynomial 78, [13, 94, 78], ⟨38, true, (302223/1000000)⟩⟩, ⟨.polynomial 92, [34, 15, 77], ⟨39, true, (210217/500000)⟩⟩, ⟨.polynomial 30, [99, 16, 17], ⟨49, true, (318507/1000000)⟩⟩, ⟨.polynomial 79, [99, 5, 41], ⟨58, true, (17203/40000)⟩⟩, ⟨.polynomial 80, [36, 18, 71], ⟨69, true, (165697/500000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (165697/500000)⟩, ⟨58, true, (17203/40000)⟩, ⟨49, true, (318507/1000000)⟩, ⟨39, true, (210217/500000)⟩, ⟨38, true, (302223/1000000)⟩, ⟨34, true, (196183/500000)⟩, ⟨28, true, (84371/250000)⟩, ⟨78, true, (169243/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 31, [7, 19, 21], ⟨89, true, (82801/200000)⟩⟩, ⟨.polynomial 33, [17, 92, 23], ⟨258, true, (86417/250000)⟩⟩, ⟨.polynomial 93, [42, 93, 10], ⟨128, true, (462489/1000000)⟩⟩, ⟨.polynomial 94, [61, 13, 80], ⟨347, false, (129029/200000)⟩⟩, ⟨.polynomial 39, [81, 18, 77], ⟨148, true, (83279/250000)⟩⟩, ⟨.polynomial 40, [33, 49], ⟨129, true, (144477/1000000)⟩⟩, ⟨.polynomial 81, [40, 73], ⟨15, true, (28333/250000)⟩⟩, ⟨.polynomial 44, [38, 66], ⟨357, true, (180203/1000000)⟩⟩]
def state37 : List Endpoint := [⟨357, true, (180203/1000000)⟩, ⟨15, true, (28333/250000)⟩, ⟨129, true, (144477/1000000)⟩, ⟨148, true, (83279/250000)⟩, ⟨347, false, (129029/200000)⟩, ⟨128, true, (462489/1000000)⟩, ⟨258, true, (86417/250000)⟩, ⟨89, true, (82801/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [79, 99, 107, 23, 35, 68], ⟨269, false, (282229/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [80, 100, 108, 24, 44, 104, 88], ⟨456, true, (142949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [81, 101, 109, 25, 11, 8], ⟨568, true, (63281/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [82, 102, 110, 26, 52, 22, 84], ⟨167, true, (10683/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [83, 103, 111, 27, 11, 101], ⟨689, true, (180771/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [82, 5, 114, 51, 81, 69], ⟨378, false, (473107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [82, 97, 113, 32, 48, 102, 9], ⟨146, true, (373501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [83, 98, 114, 33, 117, 46, 29], ⟨467, true, (28733/200000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (28733/200000)⟩, ⟨146, true, (373501/1000000)⟩, ⟨378, false, (473107/1000000)⟩, ⟨689, true, (180771/1000000)⟩, ⟨167, true, (10683/100000)⟩, ⟨568, true, (63281/500000)⟩, ⟨456, true, (142949/1000000)⟩, ⟨269, false, (282229/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [84, 99, 115, 34, 18, 46, 42], ⟨469, true, (210853/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [83, 37, 36, 119, 116, 93, 4], ⟨678, true, (1291/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [66, 60, 55, 119, 118, 92, 46], ⟨179, true, (61763/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [66, 91, 38, 56, 54, 9, 97], ⟨457, true, (131873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [67, 92, 39, 57, 21, 9, 45], ⟨578, true, (8539/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [85, 108, 114, 118, 113, 13, 1], ⟨567, true, (55467/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [85, 99, 33, 34, 54, 100, 96], ⟨579, true, (3597/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [85, 43, 113, 35, 126, 57, 123], ⟨17, true, (115241/1000000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (115241/1000000)⟩, ⟨579, true, (3597/31250)⟩, ⟨567, true, (55467/500000)⟩, ⟨578, true, (8539/50000)⟩, ⟨457, true, (131873/1000000)⟩, ⟨179, true, (61763/500000)⟩, ⟨678, true, (1291/12500)⟩, ⟨469, true, (210853/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 96, 114, 33, 113, 11], ⟨789, true, (144127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [83, 10, 42, 112, 80, 78], ⟨169, false, (14627/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [22, 10, 110, 113, 50, 60, 2], ⟨16, true, (154181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 9, 110, 111, 131, 66, 33], ⟨26, true, (151739/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [14, 10, 111, 112, 78, 39, 25], ⟨126, true, (60709/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [81, 102, 8, 104, 65, 132, 35], ⟨27, true, (147701/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [4, 102, 11, 18, 80, 127, 63], ⟨237, true, (85291/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [82, 6, 12, 104, 55, 35, 34], ⟨37, true, (22723/100000)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (22723/100000)⟩, ⟨237, true, (85291/500000)⟩, ⟨27, true, (147701/1000000)⟩, ⟨126, true, (60709/250000)⟩, ⟨26, true, (151739/1000000)⟩, ⟨16, true, (154181/1000000)⟩, ⟨169, false, (14627/25000)⟩, ⟨789, true, (144127/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨37, true, (22723/100000)⟩, ⟨237, true, (85291/500000)⟩, ⟨27, true, (147701/1000000)⟩, ⟨126, true, (60709/250000)⟩, ⟨26, true, (151739/1000000)⟩, ⟨16, true, (154181/1000000)⟩, ⟨789, true, (144127/1000000)⟩, ⟨17, true, (115241/1000000)⟩, ⟨579, true, (3597/31250)⟩, ⟨567, true, (55467/500000)⟩, ⟨578, true, (8539/50000)⟩, ⟨457, true, (131873/1000000)⟩, ⟨179, true, (61763/500000)⟩, ⟨678, true, (1291/12500)⟩, ⟨469, true, (210853/1000000)⟩, ⟨467, true, (28733/200000)⟩, ⟨146, true, (373501/1000000)⟩, ⟨689, true, (180771/1000000)⟩, ⟨167, true, (10683/100000)⟩, ⟨568, true, (63281/500000)⟩, ⟨456, true, (142949/1000000)⟩, ⟨269, false, (282229/500000)⟩, ⟨15, true, (28333/250000)⟩, ⟨129, true, (144477/1000000)⟩, ⟨148, true, (83279/250000)⟩, ⟨69, true, (165697/500000)⟩, ⟨38, true, (302223/1000000)⟩, ⟨34, true, (196183/500000)⟩, ⟨78, true, (169243/1000000)⟩, ⟨168, true, (129257/1000000)⟩, ⟨137, true, (3433/25000)⟩, ⟨256, true, (25369/200000)⟩, ⟨79, true, (100841/1000000)⟩, ⟨149, true, (24717/200000)⟩, ⟨235, true, (210911/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 32, 36, 37, 39, 40, 42, 48, 51, 55, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [39, 6, 12, 61, 5, 87, 25], ⟨67, true, (13791/100000)⟩⟩, ⟨.polynomial 49, [3, 90, 81], ⟨25, true, (333701/1000000)⟩⟩, ⟨.polynomial 50, [6, 89, 81], ⟨28, true, (337739/1000000)⟩⟩, ⟨.polynomial 51, [3, 35, 72], ⟨39, true, (421071/1000000)⟩⟩, ⟨.polynomial 52, [94, 93, 15], ⟨45, true, (317873/1000000)⟩⟩, ⟨.polynomial 53, [95, 12, 70], ⟨14, true, (301241/1000000)⟩⟩, ⟨.polynomial 54, [95, 34, 16], ⟨58, true, (433023/1000000)⟩⟩, ⟨.polynomial 55, [6, 39, 67], ⟨69, true, (331751/1000000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (331751/1000000)⟩, ⟨58, true, (433023/1000000)⟩, ⟨14, true, (301241/1000000)⟩, ⟨45, true, (317873/1000000)⟩, ⟨39, true, (421071/1000000)⟩, ⟨28, true, (337739/1000000)⟩, ⟨25, true, (333701/1000000)⟩, ⟨67, true, (13791/100000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 82, [36, 40, 14], ⟨89, true, (414211/1000000)⟩⟩, ⟨.polynomial 56, [10, 87, 78], ⟨239, true, (178291/500000)⟩⟩, ⟨.polynomial 57, [41, 89, 29], ⟨258, true, (346407/1000000)⟩⟩, ⟨.polynomial 58, [91, 89, 19], ⟨259, true, (18819/62500)⟩⟩, ⟨.polynomial 83, [15, 91, 41], ⟨128, true, (465093/1000000)⟩⟩, ⟨.polynomial 59, [88, 85, 28], ⟨347, true, (65933/200000)⟩⟩, ⟨.polynomial 60, [89, 84, 28], ⟨349, true, (396853/1000000)⟩⟩, ⟨.polynomial 61, [45, 84, 27], ⟨139, true, (176923/500000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (176923/500000)⟩, ⟨349, true, (396853/1000000)⟩, ⟨347, true, (65933/200000)⟩, ⟨128, true, (465093/1000000)⟩, ⟨259, true, (18819/62500)⟩, ⟨258, true, (346407/1000000)⟩, ⟨239, true, (178291/500000)⟩, ⟨89, true, (414211/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 62, [88, 87, 29], ⟨378, true, (904/3125)⟩⟩, ⟨.polynomial 0, [88, 87, 34], ⟨389, true, (366771/1000000)⟩⟩, ⟨.polynomial 64, [81, 28, 79], ⟨158, true, (17839/50000)⟩⟩, ⟨.polynomial 65, [37, 31, 79], ⟨169, true, (80839/250000)⟩⟩, ⟨.polynomial 4, [111, 97, 17, 43, 69], ⟨29, true, (136181/1000000)⟩⟩, ⟨.polynomial 68, [88, 54, 87, 45, 58], ⟨489, true, (138801/1000000)⟩⟩, ⟨.polynomial 84, [17, 84, 44, 88, 59], ⟨59, true, (32763/250000)⟩⟩, ⟨.polynomial 69, [90, 85, 89, 4, 60], ⟨589, true, (136697/1000000)⟩⟩]
def state43 : List Endpoint := [⟨589, true, (136697/1000000)⟩, ⟨59, true, (32763/250000)⟩, ⟨489, true, (138801/1000000)⟩, ⟨29, true, (136181/1000000)⟩, ⟨169, true, (80839/250000)⟩, ⟨158, true, (17839/50000)⟩, ⟨389, true, (366771/1000000)⟩, ⟨378, true, (904/3125)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 7, [115, 100, 18, 62, 75], ⟨13, true, (42431/250000)⟩⟩, ⟨.polynomial 85, [116, 49, 19, 12, 76], ⟨18, true, (195421/1000000)⟩⟩, ⟨.polynomial 8, [102, 88, 10, 94, 71], ⟨149, true, (123959/1000000)⟩⟩, ⟨.polynomial 70, [20, 106, 114, 16, 86], ⟨568, true, (31791/250000)⟩⟩, ⟨.polynomial 11, [115, 105, 19, 107, 87], ⟨689, true, (36161/200000)⟩⟩, ⟨.polynomial 71, [107, 0, 106, 89, 50], ⟨789, true, (36033/250000)⟩⟩, ⟨.polynomial 86, [16, 7, 99, 25, 15, 119, 87], ⟨479, true, (62587/500000)⟩⟩, ⟨.polynomial 72, [93, 121, 4, 120, 97, 38, 68], ⟨79, true, (50481/500000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (50481/500000)⟩, ⟨479, true, (62587/500000)⟩, ⟨789, true, (36033/250000)⟩, ⟨689, true, (36161/200000)⟩, ⟨568, true, (31791/250000)⟩, ⟨149, true, (123959/1000000)⟩, ⟨18, true, (195421/1000000)⟩, ⟨13, true, (42431/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [102, 29, 24, 116, 28, 111, 80], ⟨36, true, (58247/500000)⟩⟩, ⟨.polynomial 87, [13, 117, 103, 20, 17, 112, 81], ⟨136, true, (122021/1000000)⟩⟩, ⟨.polynomial 75, [117, 0, 54, 72, 115, 107, 80], ⟨256, true, (127023/1000000)⟩⟩, ⟨.polynomial 17, [114, 31, 122, 25, 32, 105, 77], ⟨26, true, (37951/250000)⟩⟩, ⟨.polynomial 18, [101, 18, 97, 21, 60, 105, 79], ⟨478, true, (147821/1000000)⟩⟩, ⟨.polynomial 88, [128, 101, 11, 118, 34, 53, 86], ⟨46, true, (919/5000)⟩⟩, ⟨.polynomial 89, [130, 49, 72, 128, 36, 24, 95], ⟨247, true, (161943/1000000)⟩⟩, ⟨.polynomial 21, [36, 51, 116, 46, 18, 100, 92], ⟨127, true, (155907/1000000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (155907/1000000)⟩, ⟨247, true, (161943/1000000)⟩, ⟨46, true, (919/5000)⟩, ⟨478, true, (147821/1000000)⟩, ⟨26, true, (37951/250000)⟩, ⟨256, true, (127023/1000000)⟩, ⟨136, true, (122021/1000000)⟩, ⟨36, true, (58247/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨127, true, (155907/1000000)⟩, ⟨247, true, (161943/1000000)⟩, ⟨46, true, (919/5000)⟩, ⟨478, true, (147821/1000000)⟩, ⟨26, true, (37951/250000)⟩, ⟨256, true, (127023/1000000)⟩, ⟨136, true, (122021/1000000)⟩, ⟨36, true, (58247/500000)⟩, ⟨79, true, (50481/500000)⟩, ⟨479, true, (62587/500000)⟩, ⟨789, true, (36033/250000)⟩, ⟨568, true, (31791/250000)⟩, ⟨149, true, (123959/1000000)⟩, ⟨13, true, (42431/250000)⟩, ⟨589, true, (136697/1000000)⟩, ⟨489, true, (138801/1000000)⟩, ⟨29, true, (136181/1000000)⟩, ⟨169, true, (80839/250000)⟩, ⟨389, true, (366771/1000000)⟩, ⟨378, true, (904/3125)⟩, ⟨349, true, (396853/1000000)⟩, ⟨347, true, (65933/200000)⟩, ⟨259, true, (18819/62500)⟩, ⟨239, true, (178291/500000)⟩, ⟨14, true, (301241/1000000)⟩, ⟨45, true, (317873/1000000)⟩, ⟨39, true, (421071/1000000)⟩, ⟨25, true, (333701/1000000)⟩, ⟨67, true, (13791/100000)⟩, ⟨37, true, (22723/100000)⟩, ⟨27, true, (147701/1000000)⟩, ⟨126, true, (60709/250000)⟩, ⟨17, true, (115241/1000000)⟩, ⟨567, true, (55467/500000)⟩, ⟨578, true, (8539/50000)⟩, ⟨179, true, (61763/500000)⟩, ⟨467, true, (28733/200000)⟩, ⟨167, true, (10683/100000)⟩, ⟨269, false, (282229/500000)⟩, ⟨38, true, (302223/1000000)⟩, ⟨34, true, (196183/500000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 22, 23, 25, 26, 28, 30, 34, 35, 36, 38, 39, 40, 42, 43, 47, 49, 50, 52, 55, 58, 61, 66, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 90, [39, 35, 18, 32, 26, 67, 59], ⟨137, true, (137803/1000000)⟩⟩, ⟨.polynomial 23, [93, 38, 89, 79, 45, 37, 53], ⟨267, true, (34247/250000)⟩⟩, ⟨.polynomial 77, [84, 95, 26, 79, 15, 72, 66], ⟨168, true, (6463/50000)⟩⟩, ⟨.polynomial 26, [43, 70, 27, 22, 16, 6, 55], ⟨78, true, (169877/1000000)⟩⟩, ⟨.polynomial 28, [8, 97, 89], ⟨28, true, (84451/250000)⟩⟩, ⟨.polynomial 91, [12, 7, 86], ⟨34, true, (196647/500000)⟩⟩, ⟨.polynomial 78, [13, 99, 83], ⟨38, true, (151247/500000)⟩⟩, ⟨.polynomial 92, [36, 15, 82], ⟨39, true, (52649/125000)⟩⟩]
def state46 : List Endpoint := [⟨39, true, (52649/125000)⟩, ⟨38, true, (151247/500000)⟩, ⟨34, true, (196647/500000)⟩, ⟨28, true, (84451/250000)⟩, ⟨78, true, (169877/1000000)⟩, ⟨168, true, (6463/50000)⟩, ⟨267, true, (34247/250000)⟩, ⟨137, true, (137803/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 30, [104, 16, 17], ⟨49, true, (9973/31250)⟩⟩, ⟨.polynomial 79, [104, 5, 43], ⟨58, true, (433657/1000000)⟩⟩, ⟨.polynomial 80, [38, 18, 76], ⟨69, true, (10371/31250)⟩⟩, ⟨.polynomial 31, [7, 19, 21], ⟨89, true, (414971/1000000)⟩⟩, ⟨.polynomial 33, [17, 97, 23], ⟨258, true, (347187/1000000)⟩⟩, ⟨.polynomial 93, [44, 98, 10], ⟨128, true, (58137/125000)⟩⟩, ⟨.polynomial 94, [66, 13, 85], ⟨347, false, (322331/500000)⟩⟩, ⟨.polynomial 39, [86, 18, 82], ⟨148, true, (333821/1000000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (333821/1000000)⟩, ⟨347, false, (322331/500000)⟩, ⟨128, true, (58137/125000)⟩, ⟨258, true, (347187/1000000)⟩, ⟨89, true, (414971/1000000)⟩, ⟨69, true, (10371/31250)⟩, ⟨58, true, (433657/1000000)⟩, ⟨49, true, (9973/31250)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [33, 54], ⟨129, true, (72469/500000)⟩⟩, ⟨.polynomial 81, [41, 78], ⟨15, true, (113341/1000000)⟩⟩, ⟨.polynomial 44, [39, 71], ⟨357, true, (7231/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [84, 104, 112, 23, 35, 73], ⟨269, false, (141079/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 105, 113, 24, 45, 109, 93], ⟨456, true, (142981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [86, 106, 114, 25, 11, 8], ⟨568, true, (25479/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 107, 115, 26, 54, 22, 89], ⟨167, true, (106891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [88, 108, 116, 27, 11, 106], ⟨689, true, (180929/1000000)⟩⟩]
def state48 : List Endpoint := [⟨689, true, (180929/1000000)⟩, ⟨167, true, (106891/1000000)⟩, ⟨568, true, (25479/200000)⟩, ⟨456, true, (142981/1000000)⟩, ⟨269, false, (141079/250000)⟩, ⟨357, true, (7231/40000)⟩, ⟨15, true, (113341/1000000)⟩, ⟨129, true, (72469/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [87, 5, 119, 53, 86, 74], ⟨378, false, (236519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [87, 102, 118, 32, 49, 107, 9], ⟨146, true, (373679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [88, 103, 119, 33, 122, 47, 29], ⟨467, true, (144013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 104, 120, 34, 18, 47, 42], ⟨469, true, (53011/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [88, 37, 36, 124, 121, 98, 4], ⟨678, true, (103299/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [71, 62, 57, 124, 123, 97, 46], ⟨179, true, (123617/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [71, 96, 38, 58, 55, 9, 102], ⟨457, true, (65957/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [72, 97, 39, 59, 21, 9, 45], ⟨578, true, (86007/500000)⟩⟩]
def state49 : List Endpoint := [⟨578, true, (86007/500000)⟩, ⟨457, true, (65957/500000)⟩, ⟨179, true, (123617/1000000)⟩, ⟨678, true, (103299/1000000)⟩, ⟨469, true, (53011/250000)⟩, ⟨467, true, (144013/1000000)⟩, ⟨146, true, (373679/1000000)⟩, ⟨378, false, (236519/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨578, true, (86007/500000)⟩, ⟨457, true, (65957/500000)⟩, ⟨179, true, (123617/1000000)⟩, ⟨678, true, (103299/1000000)⟩, ⟨469, true, (53011/250000)⟩, ⟨467, true, (144013/1000000)⟩, ⟨146, true, (373679/1000000)⟩, ⟨378, false, (236519/500000)⟩, ⟨689, true, (180929/1000000)⟩, ⟨167, true, (106891/1000000)⟩, ⟨568, true, (25479/200000)⟩, ⟨456, true, (142981/1000000)⟩, ⟨269, false, (141079/250000)⟩, ⟨357, true, (7231/40000)⟩, ⟨15, true, (113341/1000000)⟩, ⟨129, true, (72469/500000)⟩, ⟨148, true, (333821/1000000)⟩, ⟨347, false, (322331/500000)⟩, ⟨128, true, (58137/125000)⟩, ⟨69, true, (10371/31250)⟩, ⟨39, true, (52649/125000)⟩, ⟨38, true, (151247/500000)⟩, ⟨34, true, (196647/500000)⟩, ⟨28, true, (84451/250000)⟩, ⟨78, true, (169877/1000000)⟩, ⟨168, true, (6463/50000)⟩, ⟨267, true, (34247/250000)⟩, ⟨137, true, (137803/1000000)⟩, ⟨127, true, (155907/1000000)⟩, ⟨247, true, (161943/1000000)⟩, ⟨256, true, (127023/1000000)⟩, ⟨136, true, (122021/1000000)⟩, ⟨79, true, (50481/500000)⟩, ⟨479, true, (62587/500000)⟩, ⟨149, true, (123959/1000000)⟩, ⟨13, true, (42431/250000)⟩, ⟨259, true, (18819/62500)⟩, ⟨239, true, (178291/500000)⟩, ⟨14, true, (301241/1000000)⟩, ⟨25, true, (333701/1000000)⟩, ⟨27, true, (147701/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨149, false, (461927/1000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨249, false, (108827/125000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 40, 41, 44, 45, 54, 55, 56, 59, 62, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 81, 87, 91, 86, 13, 1], ⟨567, true, (111021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 72, 29, 30, 37, 73, 69], ⟨579, true, (57553/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 35, 86, 31, 99, 40, 96], ⟨17, true, (28811/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [15, 69, 87, 29, 86, 11], ⟨789, true, (144189/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [56, 10, 35, 85, 53, 51], ⟨169, false, (292457/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [22, 10, 83, 86, 40, 43, 2], ⟨16, true, (77123/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [13, 9, 83, 84, 104, 46, 29], ⟨26, true, (151883/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [14, 10, 84, 85, 51, 35, 25], ⟨126, true, (121787/500000)⟩⟩]
def state50 : List Endpoint := [⟨126, true, (121787/500000)⟩, ⟨26, true, (151883/1000000)⟩, ⟨16, true, (77123/500000)⟩, ⟨169, false, (292457/500000)⟩, ⟨789, true, (144189/1000000)⟩, ⟨17, true, (28811/250000)⟩, ⟨579, true, (57553/500000)⟩, ⟨567, true, (111021/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [54, 75, 8, 77, 47, 105, 31], ⟨27, true, (147779/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [4, 75, 11, 18, 53, 100, 46], ⟨237, true, (85371/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [55, 6, 12, 77, 45, 31, 30], ⟨37, true, (227403/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [56, 7, 13, 78, 5, 104, 30], ⟨67, true, (68997/500000)⟩⟩, ⟨.polynomial 49, [3, 107, 98], ⟨25, true, (333779/1000000)⟩⟩, ⟨.polynomial 50, [6, 106, 98], ⟨28, true, (337883/1000000)⟩⟩, ⟨.polynomial 51, [3, 46, 89], ⟨39, true, (84273/200000)⟩⟩, ⟨.polynomial 52, [111, 110, 16], ⟨45, true, (158957/500000)⟩⟩]
def state51 : List Endpoint := [⟨45, true, (158957/500000)⟩, ⟨39, true, (84273/200000)⟩, ⟨28, true, (337883/1000000)⟩, ⟨25, true, (333779/1000000)⟩, ⟨67, true, (68997/500000)⟩, ⟨37, true, (227403/1000000)⟩, ⟨237, true, (85371/500000)⟩, ⟨27, true, (147779/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 53, [112, 13, 87], ⟨14, true, (75311/250000)⟩⟩, ⟨.polynomial 54, [112, 41, 17], ⟨58, true, (434891/1000000)⟩⟩, ⟨.polynomial 55, [6, 50, 84], ⟨69, true, (82989/250000)⟩⟩, ⟨.polynomial 82, [43, 51, 15], ⟨89, true, (103757/250000)⟩⟩, ⟨.polynomial 56, [10, 104, 95], ⟨239, true, (178371/500000)⟩⟩, ⟨.polynomial 57, [51, 106, 31], ⟨258, true, (173709/500000)⟩⟩, ⟨.polynomial 58, [108, 106, 20], ⟨259, true, (150553/500000)⟩⟩, ⟨.polynomial 83, [15, 108, 48], ⟨128, true, (232917/500000)⟩⟩]
def state52 : List Endpoint := [⟨128, true, (232917/500000)⟩, ⟨259, true, (150553/500000)⟩, ⟨258, true, (173709/500000)⟩, ⟨239, true, (178371/500000)⟩, ⟨89, true, (103757/250000)⟩, ⟨69, true, (82989/250000)⟩, ⟨58, true, (434891/1000000)⟩, ⟨14, true, (75311/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨128, true, (232917/500000)⟩, ⟨259, true, (150553/500000)⟩, ⟨258, true, (173709/500000)⟩, ⟨239, true, (178371/500000)⟩, ⟨89, true, (103757/250000)⟩, ⟨69, true, (82989/250000)⟩, ⟨58, true, (434891/1000000)⟩, ⟨14, true, (75311/250000)⟩, ⟨45, true, (158957/500000)⟩, ⟨39, true, (84273/200000)⟩, ⟨28, true, (337883/1000000)⟩, ⟨25, true, (333779/1000000)⟩, ⟨67, true, (68997/500000)⟩, ⟨37, true, (227403/1000000)⟩, ⟨27, true, (147779/1000000)⟩, ⟨126, true, (121787/500000)⟩, ⟨17, true, (28811/250000)⟩, ⟨567, true, (111021/1000000)⟩, ⟨578, true, (86007/500000)⟩, ⟨179, true, (123617/1000000)⟩, ⟨678, true, (103299/1000000)⟩, ⟨469, true, (53011/250000)⟩, ⟨467, true, (144013/1000000)⟩, ⟨146, true, (373679/1000000)⟩, ⟨689, true, (180929/1000000)⟩, ⟨167, true, (106891/1000000)⟩, ⟨456, true, (142981/1000000)⟩, ⟨269, false, (141079/250000)⟩, ⟨15, true, (113341/1000000)⟩, ⟨129, true, (72469/500000)⟩, ⟨148, true, (333821/1000000)⟩, ⟨38, true, (151247/500000)⟩, ⟨34, true, (196647/500000)⟩, ⟨137, true, (137803/1000000)⟩, ⟨149, true, (123959/1000000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨389, false, (170831110953/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨34, false, (419082470439/500000000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 21, 23, 24, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 39, 40, 45, 46, 51, 58, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 59, [73, 70, 22], ⟨347, true, (330013/1000000)⟩⟩, ⟨.polynomial 60, [74, 69, 22], ⟨349, true, (99511/250000)⟩⟩, ⟨.polynomial 61, [35, 69, 21], ⟨139, true, (17721/50000)⟩⟩, ⟨.polynomial 62, [73, 72, 23], ⟨378, true, (289299/1000000)⟩⟩, ⟨.polynomial 0, [73, 72, 28], ⟨389, true, (366929/1000000)⟩⟩, ⟨.polynomial 64, [66, 23, 64], ⟨158, true, (179007/500000)⟩⟩, ⟨.polynomial 65, [31, 25, 64], ⟨169, true, (80877/250000)⟩⟩, ⟨.polynomial 4, [96, 82, 17, 36, 55], ⟨29, true, (136393/1000000)⟩⟩]
def state53 : List Endpoint := [⟨29, true, (136393/1000000)⟩, ⟨169, true, (80877/250000)⟩, ⟨158, true, (179007/500000)⟩, ⟨389, true, (366929/1000000)⟩, ⟨378, true, (289299/1000000)⟩, ⟨139, true, (17721/50000)⟩, ⟨349, true, (99511/250000)⟩, ⟨347, true, (330013/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 68, [73, 42, 72, 38, 45], ⟨489, true, (139129/1000000)⟩⟩, ⟨.polynomial 84, [17, 69, 37, 73, 46], ⟨59, true, (131067/1000000)⟩⟩, ⟨.polynomial 69, [75, 70, 74, 4, 47], ⟨589, true, (8567/62500)⟩⟩, ⟨.polynomial 7, [100, 85, 18, 49, 60], ⟨13, true, (6789/40000)⟩⟩, ⟨.polynomial 85, [101, 42, 19, 12, 61], ⟨18, true, (195753/1000000)⟩⟩, ⟨.polynomial 8, [87, 73, 10, 79, 57], ⟨149, true, (3101/25000)⟩⟩, ⟨.polynomial 70, [20, 91, 99, 16, 71], ⟨568, true, (63817/500000)⟩⟩, ⟨.polynomial 11, [100, 90, 19, 92, 72], ⟨689, true, (90469/500000)⟩⟩]
def state54 : List Endpoint := [⟨689, true, (90469/500000)⟩, ⟨568, true, (63817/500000)⟩, ⟨149, true, (3101/25000)⟩, ⟨18, true, (195753/1000000)⟩, ⟨13, true, (6789/40000)⟩, ⟨589, true, (8567/62500)⟩, ⟨59, true, (131067/1000000)⟩, ⟨489, true, (139129/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 71, [92, 0, 91, 74, 43], ⟨789, true, (14419/100000)⟩⟩, ⟨.polynomial 86, [16, 7, 84, 25, 15, 104, 72], ⟨479, true, (62681/500000)⟩⟩, ⟨.polynomial 72, [78, 106, 4, 105, 82, 34, 55], ⟨79, true, (25247/250000)⟩⟩, ⟨.polynomial 74, [87, 29, 24, 101, 28, 96, 66], ⟨36, true, (116563/1000000)⟩⟩, ⟨.polynomial 87, [13, 102, 88, 20, 17, 97, 67], ⟨136, true, (122177/1000000)⟩⟩, ⟨.polynomial 75, [102, 0, 47, 59, 100, 92, 66], ⟨256, true, (15883/125000)⟩⟩, ⟨.polynomial 17, [99, 31, 107, 25, 32, 90, 63], ⟨26, true, (30377/200000)⟩⟩, ⟨.polynomial 18, [86, 18, 82, 21, 53, 90, 65], ⟨478, true, (74049/500000)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (74049/500000)⟩, ⟨26, true, (30377/200000)⟩, ⟨256, true, (15883/125000)⟩, ⟨136, true, (122177/1000000)⟩, ⟨36, true, (116563/1000000)⟩, ⟨79, true, (25247/250000)⟩, ⟨479, true, (62681/500000)⟩, ⟨789, true, (14419/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 88, [113, 86, 11, 103, 34, 47, 72], ⟨46, true, (91987/500000)⟩⟩, ⟨.polynomial 21, [35, 44, 100, 41, 17, 84, 76], ⟨127, true, (155989/1000000)⟩⟩, ⟨.polynomial 90, [57, 45, 21, 42, 35, 85, 77], ⟨137, true, (17241/125000)⟩⟩, ⟨.polynomial 23, [111, 52, 107, 97, 65, 49, 72], ⟨267, true, (137119/1000000)⟩⟩, ⟨.polynomial 77, [102, 113, 35, 97, 16, 90, 84], ⟨168, true, (129261/1000000)⟩⟩, ⟨.polynomial 26, [61, 88, 36, 25, 17, 5, 74], ⟨78, true, (170037/1000000)⟩⟩, ⟨.polynomial 28, [7, 115, 107], ⟨28, true, (67577/200000)⟩⟩, ⟨.polynomial 91, [11, 6, 104], ⟨34, true, (393537/1000000)⟩⟩]
def state56 : List Endpoint := [⟨34, true, (393537/1000000)⟩, ⟨28, true, (67577/200000)⟩, ⟨78, true, (170037/1000000)⟩, ⟨168, true, (129261/1000000)⟩, ⟨267, true, (137119/1000000)⟩, ⟨137, true, (17241/125000)⟩, ⟨127, true, (155989/1000000)⟩, ⟨46, true, (91987/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨34, true, (393537/1000000)⟩, ⟨28, true, (67577/200000)⟩, ⟨78, true, (170037/1000000)⟩, ⟨168, true, (129261/1000000)⟩, ⟨267, true, (137119/1000000)⟩, ⟨137, true, (17241/125000)⟩, ⟨127, true, (155989/1000000)⟩, ⟨478, true, (74049/500000)⟩, ⟨26, true, (30377/200000)⟩, ⟨256, true, (15883/125000)⟩, ⟨36, true, (116563/1000000)⟩, ⟨79, true, (25247/250000)⟩, ⟨479, true, (62681/500000)⟩, ⟨789, true, (14419/100000)⟩, ⟨568, true, (63817/500000)⟩, ⟨149, true, (3101/25000)⟩, ⟨13, true, (6789/40000)⟩, ⟨589, true, (8567/62500)⟩, ⟨489, true, (139129/1000000)⟩, ⟨29, true, (136393/1000000)⟩, ⟨169, true, (80877/250000)⟩, ⟨349, true, (99511/250000)⟩, ⟨347, true, (330013/1000000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨45, true, (158957/500000)⟩, ⟨25, true, (333779/1000000)⟩, ⟨67, true, (68997/500000)⟩, ⟨37, true, (227403/1000000)⟩, ⟨27, true, (147779/1000000)⟩, ⟨126, true, (121787/500000)⟩, ⟨17, true, (28811/250000)⟩, ⟨567, true, (111021/1000000)⟩, ⟨578, true, (86007/500000)⟩, ⟨269, false, (141079/250000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨45, false, (127619805779/200000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 30, 31, 33, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 59, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 78, [10, 83, 67], ⟨38, true, (302563/1000000)⟩⟩, ⟨.polynomial 92, [29, 12, 66], ⟨39, true, (421391/1000000)⟩⟩, ⟨.polynomial 30, [88, 13, 14], ⟨49, true, (6387/20000)⟩⟩, ⟨.polynomial 79, [88, 5, 36], ⟨58, true, (435051/1000000)⟩⟩, ⟨.polynomial 80, [31, 15, 60], ⟨69, true, (165991/500000)⟩⟩, ⟨.polynomial 31, [7, 16, 18], ⟨89, true, (83043/200000)⟩⟩, ⟨.polynomial 33, [15, 81, 20], ⟨258, true, (173849/500000)⟩⟩, ⟨.polynomial 93, [37, 82, 10], ⟨128, true, (93167/200000)⟩⟩]
def state57 : List Endpoint := [⟨128, true, (93167/200000)⟩, ⟨258, true, (173849/500000)⟩, ⟨89, true, (83043/200000)⟩, ⟨69, true, (165991/500000)⟩, ⟨58, true, (435051/1000000)⟩, ⟨49, true, (6387/20000)⟩, ⟨39, true, (421391/1000000)⟩, ⟨38, true, (302563/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 94, [52, 13, 69], ⟨347, false, (644537/1000000)⟩⟩, ⟨.polynomial 39, [70, 16, 66], ⟨148, true, (167049/500000)⟩⟩, ⟨.polynomial 40, [30, 44], ⟨129, true, (145051/1000000)⟩⟩, ⟨.polynomial 81, [35, 63], ⟨15, true, (56671/500000)⟩⟩, ⟨.polynomial 44, [34, 57], ⟨357, true, (90483/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [68, 88, 96, 21, 32, 59], ⟨269, false, (564281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 89, 97, 22, 39, 93, 77], ⟨456, true, (35747/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [70, 90, 98, 23, 11, 8], ⟨568, true, (25541/200000)⟩⟩]
def state58 : List Endpoint := [⟨568, true, (25541/200000)⟩, ⟨456, true, (35747/250000)⟩, ⟨269, false, (564281/1000000)⟩, ⟨357, true, (90483/500000)⟩, ⟨15, true, (56671/500000)⟩, ⟨129, true, (145051/1000000)⟩, ⟨148, true, (167049/500000)⟩, ⟨347, false, (644537/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [71, 91, 99, 24, 47, 22, 73], ⟨167, true, (21381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [72, 92, 100, 25, 11, 90], ⟨689, true, (22621/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [72, 5, 103, 46, 71, 60], ⟨378, false, (23651/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 86, 102, 29, 43, 91, 9], ⟨146, true, (373743/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [73, 87, 103, 30, 106, 42, 27], ⟨467, true, (18017/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [74, 88, 104, 31, 18, 42, 39], ⟨469, true, (212497/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [73, 34, 33, 108, 105, 82, 4], ⟨678, true, (103303/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [59, 55, 50, 108, 107, 81, 43], ⟨179, true, (61819/500000)⟩⟩]
def state59 : List Endpoint := [⟨179, true, (61819/500000)⟩, ⟨678, true, (103303/1000000)⟩, ⟨469, true, (212497/1000000)⟩, ⟨467, true, (18017/125000)⟩, ⟨146, true, (373743/1000000)⟩, ⟨378, false, (23651/50000)⟩, ⟨689, true, (22621/125000)⟩, ⟨167, true, (21381/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [59, 80, 35, 51, 49, 9, 86], ⟨457, true, (131923/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [60, 81, 36, 52, 21, 9, 42], ⟨578, true, (17249/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [75, 97, 103, 107, 102, 13, 1], ⟨567, true, (111049/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [13, 83, 101, 31, 100, 9], ⟨789, true, (36051/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [19, 7, 96, 99, 44, 52, 59], ⟨16, true, (30853/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 6, 96, 97, 117, 58, 30], ⟨26, true, (37979/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [11, 7, 97, 98, 68, 36, 22], ⟨126, true, (243771/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [71, 88, 5, 90, 57, 118, 32], ⟨27, true, (147797/1000000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (147797/1000000)⟩, ⟨126, true, (243771/1000000)⟩, ⟨26, true, (37979/250000)⟩, ⟨16, true, (30853/200000)⟩, ⟨789, true, (36051/250000)⟩, ⟨567, true, (111049/1000000)⟩, ⟨578, true, (17249/100000)⟩, ⟨457, true, (131923/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨27, true, (147797/1000000)⟩, ⟨126, true, (243771/1000000)⟩, ⟨26, true, (37979/250000)⟩, ⟨16, true, (30853/200000)⟩, ⟨789, true, (36051/250000)⟩, ⟨567, true, (111049/1000000)⟩, ⟨578, true, (17249/100000)⟩, ⟨457, true, (131923/1000000)⟩, ⟨179, true, (61819/500000)⟩, ⟨678, true, (103303/1000000)⟩, ⟨469, true, (212497/1000000)⟩, ⟨467, true, (18017/125000)⟩, ⟨146, true, (373743/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨167, true, (21381/200000)⟩, ⟨568, true, (25541/200000)⟩, ⟨456, true, (35747/250000)⟩, ⟨269, false, (564281/1000000)⟩, ⟨15, true, (56671/500000)⟩, ⟨129, true, (145051/1000000)⟩, ⟨148, true, (167049/500000)⟩, ⟨69, true, (165991/500000)⟩, ⟨39, true, (421391/1000000)⟩, ⟨38, true, (302563/1000000)⟩, ⟨34, true, (393537/1000000)⟩, ⟨78, true, (170037/1000000)⟩, ⟨168, true, (129261/1000000)⟩, ⟨137, true, (17241/125000)⟩, ⟨256, true, (15883/125000)⟩, ⟨79, true, (25247/250000)⟩, ⟨149, true, (3101/25000)⟩, ⟨13, true, (6789/40000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨17, true, (28811/250000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 27, 30, 31, 32, 34, 35, 37, 41, 43, 47, 48, 55, 56, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [39, 4, 8, 56, 31, 23, 22], ⟨37, true, (227447/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [40, 5, 9, 57, 4, 83, 22], ⟨67, true, (69007/500000)⟩⟩, ⟨.polynomial 49, [2, 86, 77], ⟨25, true, (333797/1000000)⟩⟩, ⟨.polynomial 50, [5, 85, 77], ⟨28, true, (84479/250000)⟩⟩, ⟨.polynomial 51, [3, 33, 68], ⟨39, true, (84287/200000)⟩⟩, ⟨.polynomial 52, [90, 89, 12], ⟨45, true, (317923/1000000)⟩⟩, ⟨.polynomial 54, [90, 31, 12], ⟨58, true, (435527/1000000)⟩⟩, ⟨.polynomial 55, [5, 36, 62], ⟨69, true, (166001/500000)⟩⟩]
def state61 : List Endpoint := [⟨69, true, (166001/500000)⟩, ⟨58, true, (435527/1000000)⟩, ⟨45, true, (317923/1000000)⟩, ⟨39, true, (84287/200000)⟩, ⟨28, true, (84479/250000)⟩, ⟨25, true, (333797/1000000)⟩, ⟨67, true, (69007/500000)⟩, ⟨37, true, (227447/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 82, [33, 37, 12], ⟨89, true, (415229/1000000)⟩⟩, ⟨.polynomial 57, [37, 83, 24], ⟨258, true, (347769/1000000)⟩⟩, ⟨.polynomial 83, [11, 84, 36], ⟨128, true, (29127/62500)⟩⟩, ⟨.polynomial 59, [81, 78, 22], ⟨347, true, (41267/125000)⟩⟩, ⟨.polynomial 60, [82, 77, 22], ⟨349, true, (398497/1000000)⟩⟩, ⟨.polynomial 61, [40, 77, 21], ⟨139, true, (177283/500000)⟩⟩, ⟨.polynomial 62, [81, 80, 23], ⟨378, true, (289303/1000000)⟩⟩, ⟨.polynomial 0, [81, 80, 28], ⟨389, true, (45871/125000)⟩⟩]
def state62 : List Endpoint := [⟨389, true, (45871/125000)⟩, ⟨378, true, (289303/1000000)⟩, ⟨139, true, (177283/500000)⟩, ⟨349, true, (398497/1000000)⟩, ⟨347, true, (41267/125000)⟩, ⟨128, true, (29127/62500)⟩, ⟨258, true, (347769/1000000)⟩, ⟨89, true, (415229/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 64, [74, 22, 72], ⟨158, true, (35849/100000)⟩⟩, ⟨.polynomial 65, [31, 25, 72], ⟨169, true, (323543/1000000)⟩⟩, ⟨.polynomial 4, [104, 90, 14, 37, 65], ⟨29, true, (27289/200000)⟩⟩, ⟨.polynomial 68, [81, 49, 80, 39, 56], ⟨489, true, (69619/500000)⟩⟩, ⟨.polynomial 84, [14, 77, 38, 81, 57], ⟨59, true, (13107/100000)⟩⟩, ⟨.polynomial 69, [83, 78, 82, 4, 58], ⟨589, true, (137217/1000000)⟩⟩, ⟨.polynomial 85, [108, 42, 55, 11, 70], ⟨18, true, (3917/20000)⟩⟩, ⟨.polynomial 8, [94, 80, 9, 86, 66], ⟨149, true, (124061/1000000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (124061/1000000)⟩, ⟨18, true, (3917/20000)⟩, ⟨589, true, (137217/1000000)⟩, ⟨59, true, (13107/100000)⟩, ⟨489, true, (69619/500000)⟩, ⟨29, true, (27289/200000)⟩, ⟨169, true, (323543/1000000)⟩, ⟨158, true, (35849/100000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 70, [17, 98, 106, 14, 78], ⟨568, true, (25559/200000)⟩⟩, ⟨.polynomial 11, [107, 97, 16, 99, 79], ⟨689, true, (180971/1000000)⟩⟩, ⟨.polynomial 71, [99, 0, 98, 81, 43], ⟨789, true, (28841/200000)⟩⟩, ⟨.polynomial 86, [15, 6, 91, 21, 14, 111, 80], ⟨479, true, (125431/1000000)⟩⟩, ⟨.polynomial 72, [85, 113, 4, 112, 89, 62, 65], ⟨79, true, (50497/500000)⟩⟩, ⟨.polynomial 74, [94, 25, 21, 108, 24, 103, 75], ⟨36, true, (116579/1000000)⟩⟩, ⟨.polynomial 87, [12, 109, 95, 19, 16, 104, 76], ⟨136, true, (61109/500000)⟩⟩, ⟨.polynomial 75, [109, 0, 47, 69, 107, 99, 75], ⟨256, true, (5083/40000)⟩⟩]
def state64 : List Endpoint := [⟨256, true, (5083/40000)⟩, ⟨136, true, (61109/500000)⟩, ⟨36, true, (116579/1000000)⟩, ⟨79, true, (50497/500000)⟩, ⟨479, true, (125431/1000000)⟩, ⟨789, true, (28841/200000)⟩, ⟨689, true, (180971/1000000)⟩, ⟨568, true, (25559/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 18, [92, 16, 88, 19, 52, 96, 73], ⟨478, true, (148201/1000000)⟩⟩, ⟨.polynomial 88, [119, 92, 10, 109, 29, 45, 80], ⟨46, true, (92013/500000)⟩⟩, ⟨.polynomial 21, [30, 42, 106, 68, 15, 90, 84], ⟨127, true, (156007/1000000)⟩⟩, ⟨.polynomial 90, [58, 43, 19, 69, 30, 91, 85], ⟨137, true, (68979/500000)⟩⟩, ⟨.polynomial 23, [117, 50, 113, 103, 74, 47, 80], ⟨267, true, (68581/500000)⟩⟩, ⟨.polynomial 26, [61, 93, 70, 22, 68, 4, 81], ⟨78, true, (42521/250000)⟩⟩, ⟨.polynomial 91, [8, 4, 108], ⟨34, true, (78721/200000)⟩⟩, ⟨.polynomial 78, [9, 121, 105], ⟨38, true, (302579/1000000)⟩⟩]
def state65 : List Endpoint := [⟨38, true, (302579/1000000)⟩, ⟨34, true, (78721/200000)⟩, ⟨78, true, (42521/250000)⟩, ⟨267, true, (68581/500000)⟩, ⟨137, true, (68979/500000)⟩, ⟨127, true, (156007/1000000)⟩, ⟨46, true, (92013/500000)⟩, ⟨478, true, (148201/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨38, true, (302579/1000000)⟩, ⟨34, true, (78721/200000)⟩, ⟨78, true, (42521/250000)⟩, ⟨267, true, (68581/500000)⟩, ⟨137, true, (68979/500000)⟩, ⟨127, true, (156007/1000000)⟩, ⟨478, true, (148201/1000000)⟩, ⟨256, true, (5083/40000)⟩, ⟨36, true, (116579/1000000)⟩, ⟨79, true, (50497/500000)⟩, ⟨479, true, (125431/1000000)⟩, ⟨789, true, (28841/200000)⟩, ⟨568, true, (25559/200000)⟩, ⟨149, true, (124061/1000000)⟩, ⟨589, true, (137217/1000000)⟩, ⟨489, true, (69619/500000)⟩, ⟨29, true, (27289/200000)⟩, ⟨169, true, (323543/1000000)⟩, ⟨349, true, (398497/1000000)⟩, ⟨347, true, (41267/125000)⟩, ⟨128, true, (29127/62500)⟩, ⟨45, true, (317923/1000000)⟩, ⟨28, true, (84479/250000)⟩, ⟨25, true, (333797/1000000)⟩, ⟨67, true, (69007/500000)⟩, ⟨37, true, (227447/1000000)⟩, ⟨27, true, (147797/1000000)⟩, ⟨26, true, (37979/250000)⟩, ⟨567, true, (111049/1000000)⟩, ⟨578, true, (17249/100000)⟩, ⟨269, false, (564281/1000000)⟩, ⟨15, true, (56671/500000)⟩, ⟨168, true, (129261/1000000)⟩, ⟨13, true, (6789/40000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨17, true, (28811/250000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨124, false, (175093/200000)⟩, ⟨234, false, (130755425261/200000000000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨49, false, (19849172079/25000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 16, 18, 20, 21, 22, 27, 28, 29, 34, 36, 37, 38, 39, 40, 42, 45, 46, 57, 58, 66, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 92, [25, 9, 66], ⟨39, true, (421441/1000000)⟩⟩, ⟨.polynomial 30, [88, 10, 11], ⟨49, true, (12777/40000)⟩⟩, ⟨.polynomial 79, [88, 4, 31], ⟨58, true, (217787/500000)⟩⟩, ⟨.polynomial 80, [27, 12, 60], ⟨69, true, (41501/125000)⟩⟩, ⟨.polynomial 31, [6, 13, 15], ⟨89, true, (415283/1000000)⟩⟩, ⟨.polynomial 33, [12, 81, 17], ⟨258, true, (34787/100000)⟩⟩, ⟨.polynomial 94, [52, 10, 68], ⟨347, false, (644507/1000000)⟩⟩, ⟨.polynomial 39, [69, 13, 65], ⟨148, true, (334201/1000000)⟩⟩]
def state66 : List Endpoint := [⟨148, true, (334201/1000000)⟩, ⟨347, false, (644507/1000000)⟩, ⟨258, true, (34787/100000)⟩, ⟨89, true, (415283/1000000)⟩, ⟨69, true, (41501/125000)⟩, ⟨58, true, (217787/500000)⟩, ⟨49, true, (12777/40000)⟩, ⟨39, true, (421441/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 40, [25, 38], ⟨129, true, (72539/500000)⟩⟩, ⟨.polynomial 44, [28, 56], ⟨357, true, (90517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [66, 86, 94, 37, 26, 58], ⟨269, false, (564273/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 87, 95, 38, 32, 91, 75], ⟨456, true, (142989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [68, 88, 96, 39, 9, 6], ⟨568, true, (127819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [69, 89, 97, 40, 49, 18, 71], ⟨167, true, (26727/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [70, 90, 98, 41, 9, 88], ⟨689, true, (9049/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [70, 5, 101, 40, 69, 59], ⟨378, false, (94603/200000)⟩⟩]
def state67 : List Endpoint := [⟨378, false, (94603/200000)⟩, ⟨689, true, (9049/50000)⟩, ⟨167, true, (26727/250000)⟩, ⟨568, true, (127819/1000000)⟩, ⟨456, true, (142989/1000000)⟩, ⟨269, false, (564273/1000000)⟩, ⟨357, true, (90517/500000)⟩, ⟨129, true, (72539/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [70, 84, 100, 24, 51, 89, 8], ⟨146, true, (186883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [71, 85, 101, 25, 104, 36, 23], ⟨467, true, (7209/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [72, 86, 102, 26, 16, 36, 33], ⟨469, true, (106329/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [72, 29, 28, 106, 103, 80, 4], ⟨678, true, (20661/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [58, 48, 44, 106, 105, 79, 37], ⟨179, true, (61821/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [58, 78, 30, 45, 42, 9, 84], ⟨457, true, (5277/40000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [59, 79, 31, 46, 19, 9, 36], ⟨578, true, (43167/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 95, 101, 105, 100, 13, 1], ⟨567, true, (111059/1000000)⟩⟩]
def state68 : List Endpoint := [⟨567, true, (111059/1000000)⟩, ⟨578, true, (43167/250000)⟩, ⟨457, true, (5277/40000)⟩, ⟨179, true, (61821/500000)⟩, ⟨678, true, (20661/200000)⟩, ⟨469, true, (106329/500000)⟩, ⟨467, true, (7209/50000)⟩, ⟨146, true, (186883/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [13, 81, 99, 27, 98, 9], ⟨789, true, (9013/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [18, 7, 94, 97, 58, 60, 61], ⟨16, true, (15427/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [10, 6, 94, 95, 115, 52, 48], ⟨26, true, (75963/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [11, 7, 95, 96, 67, 32, 47], ⟨126, true, (121911/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [70, 86, 5, 88, 51, 116, 50], ⟨27, true, (73901/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [70, 4, 8, 87, 62, 29, 28], ⟨37, true, (113729/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [71, 5, 9, 88, 4, 114, 26], ⟨67, true, (138019/1000000)⟩⟩, ⟨.polynomial 49, [2, 117, 108], ⟨25, true, (166901/500000)⟩⟩]
def state69 : List Endpoint := [⟨25, true, (166901/500000)⟩, ⟨67, true, (138019/1000000)⟩, ⟨37, true, (113729/500000)⟩, ⟨27, true, (73901/500000)⟩, ⟨126, true, (121911/500000)⟩, ⟨26, true, (75963/500000)⟩, ⟨16, true, (15427/100000)⟩, ⟨789, true, (9013/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨25, true, (166901/500000)⟩, ⟨67, true, (138019/1000000)⟩, ⟨37, true, (113729/500000)⟩, ⟨27, true, (73901/500000)⟩, ⟨126, true, (121911/500000)⟩, ⟨26, true, (75963/500000)⟩, ⟨789, true, (9013/62500)⟩, ⟨567, true, (111059/1000000)⟩, ⟨578, true, (43167/250000)⟩, ⟨457, true, (5277/40000)⟩, ⟨179, true, (61821/500000)⟩, ⟨678, true, (20661/200000)⟩, ⟨469, true, (106329/500000)⟩, ⟨467, true, (7209/50000)⟩, ⟨146, true, (186883/500000)⟩, ⟨689, true, (9049/50000)⟩, ⟨167, true, (26727/250000)⟩, ⟨568, true, (127819/1000000)⟩, ⟨456, true, (142989/1000000)⟩, ⟨129, true, (72539/500000)⟩, ⟨148, true, (334201/1000000)⟩, ⟨38, true, (302579/1000000)⟩, ⟨34, true, (78721/200000)⟩, ⟨78, true, (42521/250000)⟩, ⟨137, true, (68979/500000)⟩, ⟨256, true, (5083/40000)⟩, ⟨79, true, (50497/500000)⟩, ⟨149, true, (124061/1000000)⟩, ⟨15, true, (56671/500000)⟩, ⟨168, true, (129261/1000000)⟩, ⟨13, true, (6789/40000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨17, true, (28811/250000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨135, false, (876161/1000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨128, false, (52015849403/62500000000)⟩, ⟨124, false, (175093/200000)⟩, ⟨89, false, (861801936333/1000000000000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (24907/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (537974609549/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨245, true, (17447966333/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 32, 33, 34, 36, 39, 41, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 50, [5, 77, 71], ⟨28, true, (168963/500000)⟩⟩, ⟨.polynomial 51, [3, 27, 62], ⟨39, true, (105363/250000)⟩⟩, ⟨.polynomial 52, [82, 81, 11], ⟨45, true, (12717/40000)⟩⟩, ⟨.polynomial 54, [82, 26, 11], ⟨58, true, (54469/125000)⟩⟩, ⟨.polynomial 55, [5, 30, 56], ⟨69, true, (332013/1000000)⟩⟩, ⟨.polynomial 57, [30, 76, 22], ⟨258, true, (173947/500000)⟩⟩, ⟨.polynomial 83, [10, 77, 35], ⟨128, true, (466083/1000000)⟩⟩, ⟨.polynomial 59, [74, 71, 20], ⟨347, true, (16509/50000)⟩⟩]
def state70 : List Endpoint := [⟨347, true, (16509/50000)⟩, ⟨128, true, (466083/1000000)⟩, ⟨258, true, (173947/500000)⟩, ⟨69, true, (332013/1000000)⟩, ⟨58, true, (54469/125000)⟩, ⟨45, true, (12717/40000)⟩, ⟨39, true, (105363/250000)⟩, ⟨28, true, (168963/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 60, [75, 70, 20], ⟨349, true, (199329/500000)⟩⟩, ⟨.polynomial 61, [33, 70, 19], ⟨139, true, (1773/5000)⟩⟩, ⟨.polynomial 62, [74, 73, 21], ⟨378, true, (57861/200000)⟩⟩, ⟨.polynomial 0, [74, 73, 26], ⟨389, true, (18349/50000)⟩⟩, ⟨.polynomial 64, [67, 20, 65], ⟨158, true, (89667/250000)⟩⟩, ⟨.polynomial 65, [29, 23, 65], ⟨169, true, (6471/20000)⟩⟩, ⟨.polynomial 4, [95, 83, 13, 33, 60], ⟨29, true, (136457/1000000)⟩⟩, ⟨.polynomial 68, [74, 42, 73, 35, 51], ⟨489, true, (5571/40000)⟩⟩]
def state71 : List Endpoint := [⟨489, true, (5571/40000)⟩, ⟨29, true, (136457/1000000)⟩, ⟨169, true, (6471/20000)⟩, ⟨158, true, (89667/250000)⟩, ⟨389, true, (18349/50000)⟩, ⟨378, true, (57861/200000)⟩, ⟨139, true, (1773/5000)⟩, ⟨349, true, (199329/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 84, [13, 70, 44, 74, 52], ⟨59, true, (131071/1000000)⟩⟩, ⟨.polynomial 69, [76, 71, 75, 4, 53], ⟨589, true, (137271/1000000)⟩⟩, ⟨.polynomial 85, [99, 38, 50, 11, 65], ⟨18, true, (195879/1000000)⟩⟩, ⟨.polynomial 8, [87, 73, 9, 79, 61], ⟨149, true, (62033/500000)⟩⟩, ⟨.polynomial 70, [16, 91, 97, 14, 71], ⟨568, true, (31963/250000)⟩⟩, ⟨.polynomial 86, [13, 4, 82, 18, 12, 100, 71], ⟨479, true, (25091/200000)⟩⟩, ⟨.polynomial 72, [76, 102, 2, 101, 80, 55, 58], ⟨79, true, (25249/250000)⟩⟩, ⟨.polynomial 74, [85, 22, 18, 98, 21, 94, 68], ⟨36, true, (116583/1000000)⟩⟩]
def state72 : List Endpoint := [⟨36, true, (116583/1000000)⟩, ⟨79, true, (25249/250000)⟩, ⟨479, true, (25091/200000)⟩, ⟨568, true, (31963/250000)⟩, ⟨149, true, (62033/500000)⟩, ⟨18, true, (195879/1000000)⟩, ⟨589, true, (137271/1000000)⟩, ⟨59, true, (131071/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 87, [10, 99, 86, 17, 14, 95, 69], ⟨136, true, (30557/250000)⟩⟩, ⟨.polynomial 75, [99, 0, 43, 62, 97, 90, 68], ⟨256, true, (127077/1000000)⟩⟩, ⟨.polynomial 18, [83, 14, 79, 17, 46, 87, 66], ⟨478, true, (148239/1000000)⟩⟩, ⟨.polynomial 88, [108, 83, 8, 99, 26, 41, 73], ⟨46, true, (184043/1000000)⟩⟩, ⟨.polynomial 21, [27, 38, 97, 61, 13, 81, 76], ⟨127, true, (39003/250000)⟩⟩, ⟨.polynomial 90, [50, 39, 17, 62, 27, 82, 77], ⟨137, true, (27593/200000)⟩⟩, ⟨.polynomial 23, [106, 46, 103, 94, 67, 43, 73], ⟨267, true, (137177/1000000)⟩⟩, ⟨.polynomial 26, [53, 84, 63, 20, 61, 4, 74], ⟨78, true, (170099/1000000)⟩⟩]
def state73 : List Endpoint := [⟨78, true, (170099/1000000)⟩, ⟨267, true, (137177/1000000)⟩, ⟨137, true, (27593/200000)⟩, ⟨127, true, (39003/250000)⟩, ⟨46, true, (184043/1000000)⟩, ⟨478, true, (148239/1000000)⟩, ⟨256, true, (127077/1000000)⟩, ⟨136, true, (30557/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨78, true, (170099/1000000)⟩, ⟨267, true, (137177/1000000)⟩, ⟨137, true, (27593/200000)⟩, ⟨127, true, (39003/250000)⟩, ⟨46, true, (184043/1000000)⟩, ⟨478, true, (148239/1000000)⟩, ⟨256, true, (127077/1000000)⟩, ⟨36, true, (116583/1000000)⟩, ⟨79, true, (25249/250000)⟩, ⟨479, true, (25091/200000)⟩, ⟨568, true, (31963/250000)⟩, ⟨149, true, (62033/500000)⟩, ⟨589, true, (137271/1000000)⟩, ⟨59, true, (131071/1000000)⟩, ⟨489, true, (5571/40000)⟩, ⟨29, true, (136457/1000000)⟩, ⟨169, true, (6471/20000)⟩, ⟨378, true, (57861/200000)⟩, ⟨349, true, (199329/500000)⟩, ⟨347, true, (16509/50000)⟩, ⟨45, true, (12717/40000)⟩, ⟨28, true, (168963/500000)⟩, ⟨25, true, (166901/500000)⟩, ⟨67, true, (138019/1000000)⟩, ⟨37, true, (113729/500000)⟩, ⟨27, true, (73901/500000)⟩, ⟨26, true, (75963/500000)⟩, ⟨789, true, (9013/62500)⟩, ⟨567, true, (111059/1000000)⟩, ⟨578, true, (43167/250000)⟩, ⟨678, true, (20661/200000)⟩, ⟨13, true, (6789/40000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨17, true, (28811/250000)⟩, ⟨69, false, (667087/1000000)⟩, ⟨56, false, (174923/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (412126433809/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 24, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 43, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 91, [7, 4, 61], ⟨34, true, (196813/500000)⟩⟩, ⟨.polynomial 78, [8, 70, 59], ⟨38, true, (302583/1000000)⟩⟩, ⟨.polynomial 92, [26, 10, 58], ⟨39, true, (210727/500000)⟩⟩, ⟨.polynomial 30, [75, 11, 12], ⟨49, true, (319451/1000000)⟩⟩, ⟨.polynomial 79, [75, 4, 33], ⟨58, true, (435767/1000000)⟩⟩, ⟨.polynomial 80, [28, 13, 54], ⟨69, true, (66403/200000)⟩⟩, ⟨.polynomial 31, [6, 14, 33], ⟨89, true, (415303/1000000)⟩⟩, ⟨.polynomial 33, [13, 72, 17], ⟨258, true, (347929/1000000)⟩⟩]
def state74 : List Endpoint := [⟨258, true, (347929/1000000)⟩, ⟨89, true, (415303/1000000)⟩, ⟨69, true, (66403/200000)⟩, ⟨58, true, (435767/1000000)⟩, ⟨49, true, (319451/1000000)⟩, ⟨39, true, (210727/500000)⟩, ⟨38, true, (302583/1000000)⟩, ⟨34, true, (196813/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 94, [51, 10, 61], ⟨347, false, (1289/2000)⟩⟩, ⟨.polynomial 39, [62, 14, 59], ⟨148, true, (334239/1000000)⟩⟩, ⟨.polynomial 44, [29, 54], ⟨357, true, (90529/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [59, 76, 80, 37, 26, 56], ⟨269, false, (564271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [60, 77, 81, 38, 7, 4], ⟨568, true, (6393/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [61, 78, 82, 39, 47, 16, 63], ⟨167, true, (106909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [62, 79, 83, 40, 7, 77], ⟨689, true, (180983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [62, 4, 86, 39, 61, 57], ⟨378, false, (236507/500000)⟩⟩]
def state75 : List Endpoint := [⟨378, false, (236507/500000)⟩, ⟨689, true, (180983/1000000)⟩, ⟨167, true, (106909/1000000)⟩, ⟨568, true, (6393/50000)⟩, ⟨269, false, (564271/1000000)⟩, ⟨357, true, (90529/500000)⟩, ⟨148, true, (334239/1000000)⟩, ⟨347, false, (1289/2000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [62, 74, 85, 23, 88, 35, 21], ⟨467, true, (36049/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [63, 75, 86, 24, 13, 35, 31], ⟨469, true, (106357/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [54, 46, 41, 89, 88, 69, 34], ⟨179, true, (123643/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [54, 68, 27, 42, 14, 6, 31], ⟨578, true, (172733/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 69, 84, 21, 83, 5], ⟨789, true, (144209/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [12, 4, 80, 82, 52, 54, 55], ⟨16, true, (4821/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [6, 52, 80, 81, 96, 47, 43], ⟨26, true, (151929/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [63, 73, 3, 75, 45, 96, 44], ⟨27, true, (36951/250000)⟩⟩]
def state76 : List Endpoint := [⟨27, true, (36951/250000)⟩, ⟨26, true, (151929/1000000)⟩, ⟨16, true, (4821/31250)⟩, ⟨789, true, (144209/1000000)⟩, ⟨578, true, (172733/1000000)⟩, ⟨179, true, (123643/1000000)⟩, ⟨469, true, (106357/500000)⟩, ⟨467, true, (36049/250000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨27, true, (36951/250000)⟩, ⟨26, true, (151929/1000000)⟩, ⟨16, true, (4821/31250)⟩, ⟨789, true, (144209/1000000)⟩, ⟨179, true, (123643/1000000)⟩, ⟨469, true, (106357/500000)⟩, ⟨467, true, (36049/250000)⟩, ⟨689, true, (180983/1000000)⟩, ⟨167, true, (106909/1000000)⟩, ⟨148, true, (334239/1000000)⟩, ⟨69, true, (66403/200000)⟩, ⟨39, true, (210727/500000)⟩, ⟨38, true, (302583/1000000)⟩, ⟨34, true, (196813/500000)⟩, ⟨79, true, (25249/250000)⟩, ⟨149, true, (62033/500000)⟩, ⟨59, true, (131071/1000000)⟩, ⟨378, true, (57861/200000)⟩, ⟨45, true, (12717/40000)⟩, ⟨678, true, (20661/200000)⟩, ⟨13, true, (6789/40000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (92422694809/200000000000)⟩, ⟨134, false, (175093/200000)⟩, ⟨345, false, (462025390451/1000000000000)⟩, ⟨289, false, (108827/125000)⟩, ⟨38, false, (1391589873/2500000000)⟩, ⟨35, false, (876161/1000000)⟩, ⟨28, false, (3562661203/6250000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 5, 6, 7, 9, 10, 14, 18, 21, 22, 23, 32, 35, 37, 41, 44, 54, 55, 56, 57, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [25, 3, 4, 35, 20, 12, 11], ⟨37, true, (11373/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [26, 4, 5, 36, 3, 54, 11], ⟨67, true, (6901/50000)⟩⟩, ⟨.polynomial 50, [3, 55, 51], ⟨28, true, (337929/1000000)⟩⟩, ⟨.polynomial 51, [2, 17, 43], ⟨39, true, (26341/62500)⟩⟩, ⟨.polynomial 55, [2, 18, 38], ⟨69, true, (20751/62500)⟩⟩, ⟨.polynomial 59, [50, 48, 11], ⟨347, true, (82549/250000)⟩⟩, ⟨.polynomial 60, [51, 47, 11], ⟨349, true, (199357/500000)⟩⟩, ⟨.polynomial 0, [49, 48, 14], ⟨389, true, (366983/1000000)⟩⟩]
def state77 : List Endpoint := [⟨389, true, (366983/1000000)⟩, ⟨349, true, (199357/500000)⟩, ⟨347, true, (82549/250000)⟩, ⟨69, true, (20751/62500)⟩, ⟨39, true, (26341/62500)⟩, ⟨28, true, (337929/1000000)⟩, ⟨67, true, (6901/50000)⟩, ⟨37, true, (11373/50000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 68, [47, 23, 46, 17, 31], ⟨489, true, (17411/125000)⟩⟩, ⟨.polynomial 86, [3, 25, 49, 27, 2, 64, 41], ⟨479, true, (125463/1000000)⟩⟩, ⟨.polynomial 74, [51, 7, 5, 61, 6, 59, 40], ⟨36, true, (14573/125000)⟩⟩, ⟨.polynomial 18, [48, 3, 46, 4, 20, 51, 37], ⟨478, true, (37063/250000)⟩⟩, ⟨.polynomial 26, [25, 47, 34, 29, 32, 0, 40], ⟨78, true, (21263/125000)⟩⟩, ⟨.polynomial 30, [69, 27, 3], ⟨49, true, (319459/1000000)⟩⟩, ⟨.polynomial 31, [1, 28, 17], ⟨89, true, (415309/1000000)⟩⟩, ⟨.polynomial 39, [52, 3, 50], ⟨148, true, (83563/250000)⟩⟩]
def state78 : List Endpoint := [⟨148, true, (83563/250000)⟩, ⟨89, true, (415309/1000000)⟩, ⟨49, true, (319459/1000000)⟩, ⟨78, true, (21263/125000)⟩, ⟨478, true, (37063/250000)⟩, ⟨36, true, (14573/125000)⟩, ⟨479, true, (125463/1000000)⟩, ⟨489, true, (17411/125000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 44, [10, 45], ⟨357, true, (181067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [50, 66, 70, 18, 2, 64], ⟨689, true, (22623/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [50, 1, 73, 17, 49, 45], ⟨378, false, (473013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [50, 61, 72, 8, 75, 13, 7], ⟨467, true, (144201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [51, 62, 73, 9, 6, 13, 11], ⟨469, true, (212733/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [2, 40, 63, 64, 79, 21, 18], ⟨26, true, (151931/1000000)⟩⟩, ⟨.polynomial 50, [0, 75, 71], ⟨28, true, (337931/1000000)⟩⟩, ⟨.polynomial 59, [68, 66, 3], ⟨347, true, (330201/1000000)⟩⟩]
def state79 : List Endpoint := [⟨347, true, (330201/1000000)⟩, ⟨28, true, (337931/1000000)⟩, ⟨26, true, (151931/1000000)⟩, ⟨469, true, (212733/1000000)⟩, ⟨467, true, (144201/1000000)⟩, ⟨378, false, (473013/1000000)⟩, ⟨689, true, (22623/125000)⟩, ⟨357, true, (181067/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨347, true, (330201/1000000)⟩, ⟨28, true, (337931/1000000)⟩, ⟨469, true, (212733/1000000)⟩, ⟨467, true, (144201/1000000)⟩, ⟨689, true, (22623/125000)⟩, ⟨148, true, (83563/250000)⟩, ⟨167, true, (106909/1000000)⟩, ⟨259, true, (150553/500000)⟩, ⟨14, true, (75311/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (175093/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (538073/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 3, 4, 6, 8, 32, 45, 46, 47, 48, 50, 52, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 60, [22, 18, 2], ⟨349, true, (398733/1000000)⟩⟩, ⟨.polynomial 0, [20, 19, 5], ⟨389, true, (45873/125000)⟩⟩, ⟨.polynomial 18, [18, 0, 16, 1, 7, 19, 13], ⟨478, true, (4633/31250)⟩⟩, ⟨.polynomial 23, [32, 9, 30, 23, 13, 6, 15], ⟨267, true, (4287/31250)⟩⟩, ⟨.polynomial 34, [0, 29, 17], ⟨269, true, (20199/62500)⟩⟩, ⟨.polynomial 39, [21, 2, 19], ⟨148, true, (20891/62500)⟩⟩]
def state80 : List Endpoint := [⟨148, true, (20891/62500)⟩, ⟨269, true, (20199/62500)⟩, ⟨267, true, (4287/31250)⟩, ⟨478, true, (4633/31250)⟩, ⟨389, true, (45873/125000)⟩, ⟨349, true, (398733/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-337931/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-75311/250000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-20891/62500),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-330201/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-20199/62500),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor22 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-150553/500000),[])]
def factor23 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (337931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((337931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨14, true, (75311/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((75311/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (20891/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((20891/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (330201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((330201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (20199/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((20199/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨259, true, (150553/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((150553/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((9879/62500),(574177/1000000)), ((25927/200000),(29343/62500)), ((538331/1000000),(876149/1000000)), ((269207/500000),(875421/1000000)), ((269207/500000),(876149/1000000)), ((269207/500000),(875421/1000000)), ((452819/1000000),(167177/200000)), ((76551/500000),(466229/1000000)), ((44527/200000),(30483/50000)), ((395443/1000000),(782429/1000000)), ((164727/200000),1), ((124579/1000000),(108233/200000)), ((25927/200000),(575043/1000000)), ((398683/500000),1)]

def box0 : Box := [((39441/250000),(574221/1000000)), ((6479/50000),(469523/1000000)), ((26893/50000),(876149/1000000)), ((538073/1000000),(175093/200000)), ((538073/1000000),(876161/1000000)), ((538073/1000000),(175093/200000)), ((1809/4000),(208987/250000)), ((38249/250000),(93289/200000)), ((13899/62500),(152593/250000)), ((98637/250000),(97809/125000)), ((41179/50000),1), ((124567/1000000),(541487/1000000)), ((6479/50000),(575061/1000000)), ((199329/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(39441/250000)⟩, ⟨1,1,true,(6479/50000)⟩, ⟨2,0,false,(574221/1000000)⟩, ⟨3,12,true,(6479/50000)⟩, ⟨4,11,true,(124567/1000000)⟩, ⟨5,10,true,(41179/50000)⟩, ⟨5,13,true,(199329/250000)⟩, ⟨6,2,false,(876149/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((39441/250000),(574221/1000000)), ((6479/50000),(469523/1000000)), ((26893/50000),(876149/1000000)), ((107643/200000),(175093/200000)), ((538073/1000000),(876161/1000000)), ((538073/1000000),(875433/1000000)), ((1809/4000),(208977/250000)), ((76511/500000),(116573/250000)), ((13899/62500),(609673/1000000)), ((98637/250000),(782453/1000000)), ((41179/50000),1), ((124567/1000000),(541209/1000000)), ((6479/50000),(575061/1000000)), ((199329/250000),1)]
def cutGroup1 : List Cut := [⟨7,11,false,(541209/1000000)⟩, ⟨8,3,true,(107643/200000)⟩, ⟨9,5,false,(875433/1000000)⟩, ⟨10,6,false,(208977/250000)⟩, ⟨11,8,false,(609673/1000000)⟩, ⟨12,9,false,(782453/1000000)⟩, ⟨13,7,false,(116573/250000)⟩, ⟨14,7,true,(76511/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((39441/250000),(574221/1000000)), ((6479/50000),(29343/62500)), ((538073/1000000),(876149/1000000)), ((107643/200000),(875433/1000000)), ((107643/200000),(876149/1000000)), ((107643/200000),(875433/1000000)), ((113191/250000),(208977/250000)), ((76511/500000),(116573/250000)), ((11129/50000),(609673/1000000)), ((98637/250000),(782453/1000000)), ((41179/50000),1), ((124567/1000000),(541209/1000000)), ((6479/50000),(575061/1000000)), ((199329/250000),1)]
def cutGroup2 : List Cut := [⟨15,8,true,(11129/50000)⟩, ⟨16,6,true,(113191/250000)⟩, ⟨17,3,false,(875433/1000000)⟩, ⟨17,5,true,(107643/200000)⟩, ⟨18,2,true,(538073/1000000)⟩, ⟨18,4,false,(876149/1000000)⟩, ⟨19,4,true,(107643/200000)⟩, ⟨20,1,false,(29343/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31607/200000),(574189/1000000)), ((25927/200000),(29343/62500)), ((538073/1000000),(876149/1000000)), ((107643/200000),(875433/1000000)), ((107643/200000),(876149/1000000)), ((107643/200000),(875433/1000000)), ((113191/250000),(208977/250000)), ((76511/500000),(116573/250000)), ((11129/50000),(609673/1000000)), ((395237/1000000),(782453/1000000)), ((164727/200000),1), ((124579/1000000),(541209/1000000)), ((25927/200000),(575061/1000000)), ((398683/500000),1)]
def cutGroup3 : List Cut := [⟨21,9,true,(395237/1000000)⟩, ⟨0,0,true,(31607/200000)⟩, ⟨1,1,true,(25927/200000)⟩, ⟨2,0,false,(574189/1000000)⟩, ⟨3,12,true,(25927/200000)⟩, ⟨4,11,true,(124579/1000000)⟩, ⟨5,10,true,(164727/200000)⟩, ⟨5,13,true,(398683/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31607/200000),(574189/1000000)), ((25927/200000),(29343/62500)), ((538073/1000000),(876149/1000000)), ((538331/1000000),(875433/1000000)), ((107643/200000),(876149/1000000)), ((107643/200000),(875421/1000000)), ((113191/250000),(167177/200000)), ((76511/500000),(116573/250000)), ((11129/50000),(30483/50000)), ((395237/1000000),(782429/1000000)), ((164727/200000),1), ((124579/1000000),(541177/1000000)), ((25927/200000),(575043/1000000)), ((398683/500000),1)]
def cutGroup4 : List Cut := [⟨22,12,false,(575043/1000000)⟩, ⟨23,3,true,(269121/500000)⟩, ⟨7,11,false,(541177/1000000)⟩, ⟨8,3,true,(538331/1000000)⟩, ⟨9,5,false,(875421/1000000)⟩, ⟨10,6,false,(167177/200000)⟩, ⟨11,8,false,(30483/50000)⟩, ⟨12,9,false,(782429/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31607/200000),(574189/1000000)), ((25927/200000),(29343/62500)), ((107643/200000),(876149/1000000)), ((538331/1000000),(875421/1000000)), ((538331/1000000),(876149/1000000)), ((538331/1000000),(875421/1000000)), ((452819/1000000),(167177/200000)), ((76551/500000),(466243/1000000)), ((44527/200000),(30483/50000)), ((395237/1000000),(782429/1000000)), ((164727/200000),1), ((124579/1000000),(541177/1000000)), ((25927/200000),(575043/1000000)), ((398683/500000),1)]
def cutGroup5 : List Cut := [⟨13,7,false,(466243/1000000)⟩, ⟨14,7,true,(76551/500000)⟩, ⟨15,8,true,(44527/200000)⟩, ⟨16,6,true,(452819/1000000)⟩, ⟨17,3,false,(875421/1000000)⟩, ⟨17,5,true,(538331/1000000)⟩, ⟨18,2,true,(107643/200000)⟩, ⟨19,4,true,(538331/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((9879/62500),(574177/1000000)), ((25927/200000),(29343/62500)), ((107643/200000),(876149/1000000)), ((269207/500000),(875421/1000000)), ((538331/1000000),(876149/1000000)), ((269207/500000),(875421/1000000)), ((452819/1000000),(167177/200000)), ((76551/500000),(466229/1000000)), ((44527/200000),(30483/50000)), ((98839/250000),(782429/1000000)), ((164727/200000),1), ((124579/1000000),(108233/200000)), ((25927/200000),(575043/1000000)), ((398683/500000),1)]
def cutGroup6 : List Cut := [⟨21,9,true,(98839/250000)⟩, ⟨0,0,true,(9879/62500)⟩, ⟨2,0,false,(574177/1000000)⟩, ⟨23,3,true,(538341/1000000)⟩, ⟨7,11,false,(108233/200000)⟩, ⟨8,3,true,(269207/500000)⟩, ⟨13,7,false,(466229/1000000)⟩, ⟨17,5,true,(269207/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨18,2,true,(538331/1000000)⟩, ⟨19,4,true,(269207/500000)⟩, ⟨21,9,true,(395443/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmppmpmp
