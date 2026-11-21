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

/-! The scalar contradiction of the CR/SH route Rppmmmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpmm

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

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,9,2) true, Bracket.fact (5,6,2) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (5,6,8) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨148, false, (93923/125000)⟩, ⟨145, false, (11557/25000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (205242994041/250000000000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨14, false, (362911/500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨125, true, (1088668157/3125000000)⟩, ⟨249, true, (15946919763/68750000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨34, true, (1433504883/4000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (93923/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((93923/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11557/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11557/25000))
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
    cap_seed hs (2,8,9) true (13623/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((13623/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1546655643641/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1546655643641/2750000000000))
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
    cap_seed hs (2,4,8) false (1279513029/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((1279513029/1953125000))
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
    cap_seed hs (0,4,1) true (362911/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((362911/500000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31077/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31077/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (30941/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-30941/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (1088668157/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-1088668157/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (15946919763/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-15946919763/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,9⟩
def clause : Clause := [[(-1,[23, 249]), (1,[24, 239]), (-1,[29, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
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
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(1,[257, 139]), (-1,[579, 123]), (-1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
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
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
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
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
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
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,2,7,8,9⟩
def clause : Clause := [[(1,[127, 189]), (-1,[128, 179]), (-1,[129, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(1,[124, 78]), (-1,[148, 27]), (-1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (1,[157, 29]), (-1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 4 6 0 2 1 8
def clause : Clause := [[(-1,[12, 468]), (1,[128, 46]), (-1,[18, 246]), (-1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(1,[257, 189]), (-1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (2,3,6,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(-1,[12, 146]), (-1,[14, 126]), (1,[16, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 3 6 2 1 8 9
def clause : Clause := [[(-1,[128, 369]), (-1,[189, 236]), (1,[289, 136]), (-1,[129, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 0 5 2 6 7 9
def clause : Clause := [[(-1,[267, 59]), (1,[679, 25]), (-1,[279, 56]), (-1,[269, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C47.terms (by simpa [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.1
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,6,7,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 77, 85, 79, 26], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 1, [89, 63, 88, 67, 27], ⟨123, true, (110079/1000000)⟩⟩, ⟨.polynomial 2, [90, 61, 86, 68, 28], ⟨239, true, (36019/250000)⟩⟩, ⟨.polynomial 3, [90, 63, 88, 65, 14], ⟨24, true, (105521/500000)⟩⟩, ⟨.polynomial 4, [55, 47, 54, 49, 11], ⟨136, true, (110221/1000000)⟩⟩, ⟨.polynomial 5, [1, 42, 84, 65, 18], ⟨48, true, (156129/1000000)⟩⟩, ⟨.polynomial 6, [69, 38, 64, 45, 9], ⟨259, true, (105149/1000000)⟩⟩, ⟨.polynomial 7, [59, 39, 54, 46, 10], ⟨359, true, (133063/1000000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (133063/1000000)⟩, ⟨259, true, (105149/1000000)⟩, ⟨48, true, (156129/1000000)⟩, ⟨136, true, (110221/1000000)⟩, ⟨24, true, (105521/500000)⟩, ⟨239, true, (36019/250000)⟩, ⟨123, true, (110079/1000000)⟩, ⟨18, true, (125347/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 59, 87, 6, 21], ⟨13, true, (4351/40000)⟩⟩, ⟨.polynomial 9, [71, 37, 66, 47, 11], ⟨127, true, (50543/500000)⟩⟩, ⟨.polynomial 10, [61, 42, 55, 51, 16], ⟨149, true, (56619/500000)⟩⟩, ⟨.polynomial 11, [62, 39, 57, 49, 13], ⟨137, true, (120429/1000000)⟩⟩, ⟨.polynomial 12, [67, 85, 65, 87, 66, 86, 37], ⟨789, true, (112813/1000000)⟩⟩, ⟨.polynomial 13, [63, 80, 56, 7, 61, 83, 33], ⟨469, true, (118351/1000000)⟩⟩, ⟨.polynomial 14, [80, 85, 65, 98, 12, 90, 27], ⟨39, true, (142907/500000)⟩⟩, ⟨.polynomial 15, [67, 101, 95, 80, 97, 76, 37], ⟨256, true, (20859/200000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (20859/200000)⟩, ⟨39, true, (142907/500000)⟩, ⟨469, true, (118351/1000000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨137, true, (120429/1000000)⟩, ⟨149, true, (56619/500000)⟩, ⟨127, true, (50543/500000)⟩, ⟨13, true, (4351/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [67, 101, 95, 80, 7, 76, 38], ⟨128, true, (59609/200000)⟩⟩, ⟨.polynomial 17, [97, 71, 92, 76, 95, 10, 40], ⟨457, true, (5399/50000)⟩⟩, ⟨.polynomial 18, [93, 71, 87, 11, 92, 72, 41], ⟨578, true, (4649/40000)⟩⟩, ⟨.polynomial 19, [57, 72, 47, 78, 56, 73, 29], ⟨478, true, (2041/15625)⟩⟩, ⟨.polynomial 20, [51, 18, 74, 67, 13, 8, 25], ⟨257, true, (13207/125000)⟩⟩, ⟨.polynomial 21, [77, 6, 91, 18, 106, 64, 25], ⟨26, true, (47971/500000)⟩⟩, ⟨.polynomial 22, [76, 21, 90, 5, 106, 50, 22], ⟨27, true, (9467/100000)⟩⟩, ⟨.polynomial 23, [85, 93, 102, 79, 110, 59, 49], ⟨168, true, (61307/500000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (61307/500000)⟩, ⟨27, true, (9467/100000)⟩, ⟨26, true, (47971/500000)⟩, ⟨257, true, (13207/125000)⟩, ⟨478, true, (2041/15625)⟩, ⟨578, true, (4649/40000)⟩, ⟨457, true, (5399/50000)⟩, ⟨128, true, (59609/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [83, 94, 100, 80, 108, 60, 50], ⟨689, true, (13309/125000)⟩⟩, ⟨.polynomial 25, [77, 95, 105, 69, 107, 61, 47], ⟨568, true, (20859/200000)⟩⟩, ⟨.polynomial 26, [92, 55, 88, 69, 24, 12, 34], ⟨269, true, (80437/500000)⟩⟩, ⟨.polynomial 27, [110, 55, 106, 69, 18, 7, 35], ⟨78, true, (17897/125000)⟩⟩, ⟨.polynomial 28, [94, 55, 79, 82, 26, 63, 41], ⟨379, true, (7189/62500)⟩⟩, ⟨.polynomial 29, [81, 56, 70, 0, 80, 60, 35], ⟨479, true, (12889/125000)⟩⟩, ⟨.polynomial 30, [7, 105, 9], ⟨25, true, (146663/500000)⟩⟩, ⟨.polynomial 31, [9, 101, 87], ⟨28, true, (140971/500000)⟩⟩]
def state3 : List Endpoint := [⟨28, true, (140971/500000)⟩, ⟨25, true, (146663/500000)⟩, ⟨479, true, (12889/125000)⟩, ⟨379, true, (7189/62500)⟩, ⟨78, true, (17897/125000)⟩, ⟨269, true, (80437/500000)⟩, ⟨568, true, (20859/200000)⟩, ⟨689, true, (13309/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨28, true, (140971/500000)⟩, ⟨25, true, (146663/500000)⟩, ⟨479, true, (12889/125000)⟩, ⟨379, true, (7189/62500)⟩, ⟨78, true, (17897/125000)⟩, ⟨269, true, (80437/500000)⟩, ⟨568, true, (20859/200000)⟩, ⟨689, true, (13309/125000)⟩, ⟨168, true, (61307/500000)⟩, ⟨27, true, (9467/100000)⟩, ⟨26, true, (47971/500000)⟩, ⟨257, true, (13207/125000)⟩, ⟨478, true, (2041/15625)⟩, ⟨578, true, (4649/40000)⟩, ⟨457, true, (5399/50000)⟩, ⟨256, true, (20859/200000)⟩, ⟨469, true, (118351/1000000)⟩, ⟨789, true, (112813/1000000)⟩, ⟨137, true, (120429/1000000)⟩, ⟨149, true, (56619/500000)⟩, ⟨127, true, (50543/500000)⟩, ⟨359, true, (133063/1000000)⟩, ⟨259, true, (105149/1000000)⟩, ⟨136, true, (110221/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨349, false, (205242994041/250000000000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨14, false, (362911/500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (1088668157/3125000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 27, 31, 32, 33, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 68, 70, 71, 72, 73, 75, 76, 79, 81, 82, 83, 84, 86, 88, 90, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 107, 110, 111, 113, 114, 119, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [9, 78, 68], ⟨29, true, (28067/100000)⟩⟩, ⟨.polynomial 33, [84, 83, 15], ⟨45, true, (14699/50000)⟩⟩, ⟨.polynomial 34, [85, 80, 4], ⟨49, true, (36139/125000)⟩⟩, ⟨.polynomial 35, [85, 7, 16], ⟨58, true, (352401/1000000)⟩⟩, ⟨.polynomial 36, [8, 82, 21], ⟨89, true, (348989/1000000)⟩⟩, ⟨.polynomial 37, [20, 74, 11], ⟨258, true, (30159/100000)⟩⟩, ⟨.polynomial 38, [26, 74, 56], ⟨129, true, (143543/500000)⟩⟩, ⟨.polynomial 39, [76, 12, 14], ⟨289, true, (180173/500000)⟩⟩]
def state4 : List Endpoint := [⟨289, true, (180173/500000)⟩, ⟨129, true, (143543/500000)⟩, ⟨258, true, (30159/100000)⟩, ⟨89, true, (348989/1000000)⟩, ⟨58, true, (352401/1000000)⟩, ⟨49, true, (36139/125000)⟩, ⟨45, true, (14699/50000)⟩, ⟨29, true, (28067/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [39, 26, 65], ⟨347, false, (662263/1000000)⟩⟩, ⟨.polynomial 41, [74, 70, 25], ⟨349, true, (304351/1000000)⟩⟩, ⟨.polynomial 42, [33, 72, 18], ⟨138, true, (65167/200000)⟩⟩, ⟨.polynomial 43, [68, 23, 62], ⟨148, true, (19789/62500)⟩⟩, ⟨.polynomial 44, [63, 62, 29], ⟨189, true, (298813/1000000)⟩⟩, ⟨.polynomial 45, [97, 55], ⟨15, true, (13003/125000)⟩⟩, ⟨.polynomial 46, [2, 39], ⟨489, true, (20613/200000)⟩⟩, ⟨.polynomial 47, [92], ⟨123, true, (279/1000)⟩⟩]
def state5 : List Endpoint := [⟨123, true, (279/1000)⟩, ⟨489, true, (20613/200000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, true, (298813/1000000)⟩, ⟨148, true, (19789/62500)⟩, ⟨138, true, (65167/200000)⟩, ⟨349, true, (304351/1000000)⟩, ⟨347, false, (662263/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [82], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [65, 28, 99, 26, 97, 10, 70], ⟨179, true, (119159/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [65, 87, 97, 28, 16, 92, 77], ⟨456, true, (138891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [66, 88, 98, 29, 15, 13], ⟨568, true, (106321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [67, 89, 99, 30, 15, 12], ⟨689, true, (57659/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [67, 89, 99, 30, 108, 54], ⟨127, false, (348979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [68, 90, 100, 31, 20, 96, 80], ⟨457, true, (142473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [69, 91, 101, 32, 19, 17, 75], ⟨578, true, (175021/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (175021/1000000)⟩, ⟨457, true, (142473/1000000)⟩, ⟨127, false, (348979/1000000)⟩, ⟨689, true, (57659/500000)⟩, ⟨568, true, (106321/1000000)⟩, ⟨456, true, (138891/1000000)⟩, ⟨179, true, (119159/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [70, 92, 102, 33, 19, 16], ⟨789, true, (777/6250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 87, 104, 110, 109, 91, 13], ⟨146, true, (88503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [69, 88, 105, 111, 23, 16, 11], ⟨469, true, (167257/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 89, 106, 112, 108, 45, 78], ⟨167, true, (19509/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 6,8, false⟩, [69, 85, 109, 111, 107, 84, 36], ⟨678, true, (48397/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [69, 31, 107, 112, 29, 100, 21], ⟨278, true, (28883/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 95, 102, 106, 31, 116, 28], ⟨56, true, (164049/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [68, 96, 103, 107, 53, 52, 89], ⟨569, true, (25103/250000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (25103/250000)⟩, ⟨56, true, (164049/500000)⟩, ⟨278, true, (28883/100000)⟩, ⟨678, true, (48397/500000)⟩, ⟨167, true, (19509/200000)⟩, ⟨469, true, (167257/1000000)⟩, ⟨146, true, (88503/250000)⟩, ⟨789, true, (777/6250)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [67, 88, 101, 104, 119, 116, 56], ⟨16, true, (30999/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [68, 89, 102, 105, 101, 35, 8], ⟨679, true, (98881/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [67, 16, 102, 54, 111, 100, 24], ⟨347, true, (352179/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [68, 17, 103, 55, 111, 58, 96], ⟨367, true, (95847/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [69, 18, 104, 56, 108, 10, 9], ⟨467, true, (74753/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [70, 19, 105, 57, 108, 25, 22], ⟨478, true, (175653/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [71, 20, 106, 58, 53, 93, 6], ⟨567, true, (26153/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 8,9, false⟩, [72, 21, 107, 59, 31, 26], ⟨789, true, (31439/250000)⟩⟩]
def state8 : List Endpoint := [⟨789, true, (31439/250000)⟩, ⟨567, true, (26153/200000)⟩, ⟨478, true, (175653/1000000)⟩, ⟨467, true, (74753/500000)⟩, ⟨367, true, (95847/1000000)⟩, ⟨347, true, (352179/1000000)⟩, ⟨679, true, (98881/1000000)⟩, ⟨16, true, (30999/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [71, 97, 58, 5, 117, 24], ⟨237, true, (6023/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 98, 59, 6, 62, 99, 94], ⟨579, true, (48627/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [33, 5, 6, 107, 108, 60], ⟨136, true, (117351/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [73, 16, 104, 108, 27, 116, 36], ⟨126, true, (309223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [74, 17, 105, 109, 75, 63], ⟨146, false, (664467/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [73, 24, 106, 107, 133, 45, 44], ⟨26, true, (143971/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [74, 25, 107, 108, 5, 16, 114], ⟨267, true, (64583/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 19, 10, 104, 124, 31, 123], ⟨237, true, (32431/200000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (32431/200000)⟩, ⟨267, true, (64583/500000)⟩, ⟨26, true, (143971/1000000)⟩, ⟨146, false, (664467/1000000)⟩, ⟨126, true, (309223/1000000)⟩, ⟨136, true, (117351/1000000)⟩, ⟨579, true, (48627/500000)⟩, ⟨237, true, (6023/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨237, true, (32431/200000)⟩, ⟨267, true, (64583/500000)⟩, ⟨26, true, (143971/1000000)⟩, ⟨146, false, (664467/1000000)⟩, ⟨126, true, (309223/1000000)⟩, ⟨136, true, (117351/1000000)⟩, ⟨579, true, (48627/500000)⟩, ⟨789, true, (31439/250000)⟩, ⟨567, true, (26153/200000)⟩, ⟨478, true, (175653/1000000)⟩, ⟨467, true, (74753/500000)⟩, ⟨367, true, (95847/1000000)⟩, ⟨347, true, (352179/1000000)⟩, ⟨679, true, (98881/1000000)⟩, ⟨16, true, (30999/250000)⟩, ⟨56, true, (164049/500000)⟩, ⟨678, true, (48397/500000)⟩, ⟨167, true, (19509/200000)⟩, ⟨469, true, (167257/1000000)⟩, ⟨146, true, (88503/250000)⟩, ⟨578, true, (175021/1000000)⟩, ⟨457, true, (142473/1000000)⟩, ⟨127, false, (348979/1000000)⟩, ⟨689, true, (57659/500000)⟩, ⟨568, true, (106321/1000000)⟩, ⟨456, true, (138891/1000000)⟩, ⟨179, true, (119159/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨138, true, (65167/200000)⟩, ⟨49, true, (36139/125000)⟩, ⟨29, true, (28067/100000)⟩, ⟨28, true, (140971/500000)⟩, ⟨379, true, (7189/62500)⟩, ⟨78, true, (17897/125000)⟩, ⟨269, true, (80437/500000)⟩, ⟨168, true, (61307/500000)⟩, ⟨257, true, (13207/125000)⟩, ⟨256, true, (20859/200000)⟩, ⟨149, true, (56619/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (30941/250000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (1088668157/3125000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 37, 45, 47, 48, 51, 52, 53, 56, 59, 63, 67, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [3, 17, 10, 68, 84, 4], ⟨127, true, (122217/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [44, 65, 10, 69, 47, 76], ⟨347, false, (64741/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 66, 11, 70, 79, 32], ⟨137, true, (63113/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 67, 23, 69, 18, 17, 93], ⟨67, true, (7881/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [45, 11, 30, 68, 101, 37, 36], ⟨27, true, (150923/1000000)⟩⟩, ⟨.polynomial 49, [0, 98, 43], ⟨25, true, (349579/1000000)⟩⟩, ⟨.polynomial 50, [8, 96, 86], ⟨28, true, (329971/1000000)⟩⟩, ⟨.polynomial 51, [2, 96, 86], ⟨29, true, (336923/1000000)⟩⟩]
def state10 : List Endpoint := [⟨29, true, (336923/1000000)⟩, ⟨28, true, (329971/1000000)⟩, ⟨25, true, (349579/1000000)⟩, ⟨27, true, (150923/1000000)⟩, ⟨67, true, (7881/62500)⟩, ⟨137, true, (63113/500000)⟩, ⟨347, false, (64741/100000)⟩, ⟨127, true, (122217/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [102, 101, 29], ⟨45, true, (328473/1000000)⟩⟩, ⟨.polynomial 53, [102, 5, 17], ⟨56, true, (349861/1000000)⟩⟩, ⟨.polynomial 54, [103, 45, 30], ⟨58, true, (411197/1000000)⟩⟩, ⟨.polynomial 55, [7, 100, 24], ⟨69, true, (317977/1000000)⟩⟩, ⟨.polynomial 56, [51, 92, 36], ⟨258, true, (4744/15625)⟩⟩, ⟨.polynomial 57, [17, 93, 50], ⟨128, true, (524837/1000000)⟩⟩, ⟨.polynomial 58, [13, 93, 40], ⟨129, true, (41797/125000)⟩⟩, ⟨.polynomial 59, [16, 95, 31], ⟨278, true, (3987/12500)⟩⟩]
def state11 : List Endpoint := [⟨278, true, (3987/12500)⟩, ⟨129, true, (41797/125000)⟩, ⟨128, true, (524837/1000000)⟩, ⟨258, true, (4744/15625)⟩, ⟨69, true, (317977/1000000)⟩, ⟨58, true, (411197/1000000)⟩, ⟨56, true, (349861/1000000)⟩, ⟨45, true, (328473/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [96, 52, 39], ⟨289, true, (46149/125000)⟩⟩, ⟨.polynomial 61, [93, 89, 35], ⟨349, true, (353257/1000000)⟩⟩, ⟨.polynomial 62, [23, 91, 55], ⟨138, true, (66593/200000)⟩⟩, ⟨.polynomial 63, [16, 53, 45], ⟨139, true, (360409/1000000)⟩⟩, ⟨.polynomial 64, [31, 93, 36], ⟨378, true, (285641/1000000)⟩⟩, ⟨.polynomial 65, [89, 30, 85], ⟨148, true, (361653/1000000)⟩⟩, ⟨.polynomial 66, [88, 30, 39], ⟨156, true, (32131/100000)⟩⟩, ⟨.polynomial 67, [89, 43, 87], ⟨158, true, (361021/1000000)⟩⟩]
def state12 : List Endpoint := [⟨158, true, (361021/1000000)⟩, ⟨156, true, (32131/100000)⟩, ⟨148, true, (361653/1000000)⟩, ⟨378, true, (285641/1000000)⟩, ⟨139, true, (360409/1000000)⟩, ⟨138, true, (66593/200000)⟩, ⟨349, true, (353257/1000000)⟩, ⟨289, true, (46149/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [41, 50, 37], ⟨169, true, (63117/200000)⟩⟩, ⟨.polynomial 69, [113, 99, 53, 103, 71], ⟨235, true, (210733/1000000)⟩⟩, ⟨.polynomial 70, [114, 6, 54, 8, 72], ⟨239, true, (227377/1000000)⟩⟩, ⟨.polynomial 71, [97, 67, 96, 5, 54], ⟨489, true, (144329/1000000)⟩⟩, ⟨.polynomial 72, [19, 93, 57, 97, 55], ⟨59, true, (26289/200000)⟩⟩, ⟨.polynomial 6, [114, 94, 110, 98, 56], ⟨259, true, (158851/1000000)⟩⟩, ⟨.polynomial 7, [108, 95, 104, 99, 57], ⟨359, true, (201021/1000000)⟩⟩, ⟨.polynomial 73, [56, 96, 100, 8, 58], ⟨569, true, (27973/200000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (27973/200000)⟩, ⟨359, true, (201021/1000000)⟩, ⟨259, true, (158851/1000000)⟩, ⟨59, true, (26289/200000)⟩, ⟨489, true, (144329/1000000)⟩, ⟨239, true, (227377/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨169, true, (63117/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 74, [102, 97, 101, 8, 59], ⟨589, true, (68993/500000)⟩⟩, ⟨.polynomial 8, [130, 110, 128, 61, 84], ⟨13, true, (81297/500000)⟩⟩, ⟨.polynomial 75, [131, 12, 129, 20, 85], ⟨18, true, (205623/1000000)⟩⟩, ⟨.polynomial 76, [21, 61, 20, 99, 76], ⟨127, true, (16963/125000)⟩⟩, ⟨.polynomial 10, [113, 101, 16, 107, 81], ⟨149, true, (124787/1000000)⟩⟩, ⟨.polynomial 11, [114, 101, 18, 105, 80], ⟨137, true, (127109/1000000)⟩⟩, ⟨.polynomial 77, [27, 118, 128, 25, 99], ⟨568, true, (116209/1000000)⟩⟩, ⟨.polynomial 78, [127, 10, 21, 33, 12, 30, 97], ⟨249, true, (268023/1000000)⟩⟩]
def state14 : List Endpoint := [⟨249, true, (268023/1000000)⟩, ⟨568, true, (116209/1000000)⟩, ⟨137, true, (127109/1000000)⟩, ⟨149, true, (124787/1000000)⟩, ⟨127, true, (16963/125000)⟩, ⟨18, true, (205623/1000000)⟩, ⟨13, true, (81297/500000)⟩, ⟨589, true, (68993/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨249, true, (268023/1000000)⟩, ⟨568, true, (116209/1000000)⟩, ⟨137, true, (127109/1000000)⟩, ⟨149, true, (124787/1000000)⟩, ⟨127, true, (16963/125000)⟩, ⟨18, true, (205623/1000000)⟩, ⟨13, true, (81297/500000)⟩, ⟨589, true, (68993/500000)⟩, ⟨569, true, (27973/200000)⟩, ⟨359, true, (201021/1000000)⟩, ⟨259, true, (158851/1000000)⟩, ⟨59, true, (26289/200000)⟩, ⟨489, true, (144329/1000000)⟩, ⟨239, true, (227377/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨169, true, (63117/200000)⟩, ⟨158, true, (361021/1000000)⟩, ⟨148, true, (361653/1000000)⟩, ⟨378, true, (285641/1000000)⟩, ⟨139, true, (360409/1000000)⟩, ⟨349, true, (353257/1000000)⟩, ⟨289, true, (46149/125000)⟩, ⟨278, true, (3987/12500)⟩, ⟨129, true, (41797/125000)⟩, ⟨128, true, (524837/1000000)⟩, ⟨69, true, (317977/1000000)⟩, ⟨58, true, (411197/1000000)⟩, ⟨56, true, (349861/1000000)⟩, ⟨45, true, (328473/1000000)⟩, ⟨29, true, (336923/1000000)⟩, ⟨28, true, (329971/1000000)⟩, ⟨27, true, (150923/1000000)⟩, ⟨347, false, (64741/100000)⟩, ⟨237, true, (32431/200000)⟩, ⟨26, true, (143971/1000000)⟩, ⟨126, true, (309223/1000000)⟩, ⟨579, true, (48627/500000)⟩, ⟨478, true, (175653/1000000)⟩, ⟨467, true, (74753/500000)⟩, ⟨367, true, (95847/1000000)⟩, ⟨347, true, (352179/1000000)⟩, ⟨678, true, (48397/500000)⟩, ⟨167, true, (19509/200000)⟩, ⟨469, true, (167257/1000000)⟩, ⟨146, true, (88503/250000)⟩, ⟨127, false, (348979/1000000)⟩, ⟨456, true, (138891/1000000)⟩, ⟨179, true, (119159/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨49, true, (36139/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨34, false, (41926685773/50000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 38, 40, 42, 44, 46, 49, 50, 51, 52, 56, 57, 58, 59, 62, 65, 66, 67, 68, 69, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [33, 11, 88, 103, 13, 100, 73], ⟨379, true, (133997/1000000)⟩⟩, ⟨.polynomial 12, [23, 12, 22, 101, 89, 27, 74], ⟨789, true, (20743/125000)⟩⟩, ⟨.polynomial 80, [42, 13, 1, 30, 22, 102, 71], ⟨479, true, (28111/200000)⟩⟩, ⟨.polynomial 81, [99, 102, 90, 34, 52, 104, 65], ⟨37, true, (178869/1000000)⟩⟩, ⟨.polynomial 82, [21, 35, 28, 105, 94, 103, 66], ⟨78, true, (73849/500000)⟩⟩, ⟨.polynomial 83, [81, 106, 8, 105, 84, 104, 53], ⟨79, true, (47227/500000)⟩⟩, ⟨.polynomial 14, [102, 104, 93, 35, 55, 57, 68], ⟨39, true, (388759/1000000)⟩⟩, ⟨.polynomial 16, [94, 37, 109, 101, 13, 97, 67], ⟨34, true, (90041/250000)⟩⟩]
def state15 : List Endpoint := [⟨34, true, (90041/250000)⟩, ⟨39, true, (388759/1000000)⟩, ⟨79, true, (47227/500000)⟩, ⟨78, true, (73849/500000)⟩, ⟨37, true, (178869/1000000)⟩, ⟨479, true, (28111/200000)⟩, ⟨789, true, (20743/125000)⟩, ⟨379, true, (133997/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [90, 38, 33, 102, 1, 97, 66], ⟨36, true, (55291/500000)⟩⟩, ⟨.polynomial 85, [24, 103, 91, 33, 28, 98, 67], ⟨136, true, (128089/1000000)⟩⟩, ⟨.polynomial 86, [60, 98, 109, 20, 110, 33, 81], ⟨157, true, (4187/40000)⟩⟩, ⟨.polynomial 18, [111, 32, 6, 21, 37, 99, 82], ⟨578, true, (45247/250000)⟩⟩, ⟨.polynomial 87, [105, 2, 58, 61, 103, 96, 69], ⟨256, true, (126847/1000000)⟩⟩, ⟨.polynomial 88, [117, 90, 18, 104, 43, 57, 73], ⟨46, true, (86701/500000)⟩⟩, ⟨.polynomial 89, [50, 38, 102, 30, 24, 89, 66], ⟨257, true, (36011/250000)⟩⟩, ⟨.polynomial 90, [111, 57, 107, 54, 64, 53, 72], ⟨267, true, (68783/500000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (68783/500000)⟩, ⟨257, true, (36011/250000)⟩, ⟨46, true, (86701/500000)⟩, ⟨256, true, (126847/1000000)⟩, ⟨578, true, (45247/250000)⟩, ⟨157, true, (4187/40000)⟩, ⟨136, true, (128089/1000000)⟩, ⟨36, true, (55291/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [16, 113, 67, 105, 45, 93, 90], ⟨689, true, (120503/1000000)⟩⟩, ⟨.polynomial 91, [104, 114, 119, 100, 23, 94, 87], ⟨168, true, (62973/500000)⟩⟩, ⟨.polynomial 26, [114, 33, 110, 100, 67, 61, 75], ⟨269, true, (105471/500000)⟩⟩, ⟨.polynomial 27, [11, 94, 121, 37, 25, 56, 76], ⟨78, true, (161871/1000000)⟩⟩, ⟨.polynomial 28, [116, 67, 107, 108, 69, 17, 82], ⟨379, true, (3129/20000)⟩⟩, ⟨.polynomial 32, [52, 15, 109], ⟨29, true, (338377/1000000)⟩⟩, ⟨.polynomial 92, [13, 8, 108], ⟨34, true, (47123/125000)⟩⟩, ⟨.polynomial 93, [14, 120, 106], ⟨38, true, (148291/500000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (148291/500000)⟩, ⟨34, true, (47123/125000)⟩, ⟨29, true, (338377/1000000)⟩, ⟨379, true, (3129/20000)⟩, ⟨78, true, (161871/1000000)⟩, ⟨269, true, (105471/500000)⟩, ⟨168, true, (62973/500000)⟩, ⟨689, true, (120503/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨38, true, (148291/500000)⟩, ⟨34, true, (47123/125000)⟩, ⟨29, true, (338377/1000000)⟩, ⟨379, true, (3129/20000)⟩, ⟨78, true, (161871/1000000)⟩, ⟨269, true, (105471/500000)⟩, ⟨168, true, (62973/500000)⟩, ⟨689, true, (120503/1000000)⟩, ⟨267, true, (68783/500000)⟩, ⟨257, true, (36011/250000)⟩, ⟨256, true, (126847/1000000)⟩, ⟨578, true, (45247/250000)⟩, ⟨157, true, (4187/40000)⟩, ⟨136, true, (128089/1000000)⟩, ⟨36, true, (55291/500000)⟩, ⟨79, true, (47227/500000)⟩, ⟨37, true, (178869/1000000)⟩, ⟨479, true, (28111/200000)⟩, ⟨789, true, (20743/125000)⟩, ⟨568, true, (116209/1000000)⟩, ⟨137, true, (127109/1000000)⟩, ⟨149, true, (124787/1000000)⟩, ⟨127, true, (16963/125000)⟩, ⟨13, true, (81297/500000)⟩, ⟨589, true, (68993/500000)⟩, ⟨569, true, (27973/200000)⟩, ⟨359, true, (201021/1000000)⟩, ⟨489, true, (144329/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨148, true, (361653/1000000)⟩, ⟨349, true, (353257/1000000)⟩, ⟨56, true, (349861/1000000)⟩, ⟨45, true, (328473/1000000)⟩, ⟨28, true, (329971/1000000)⟩, ⟨27, true, (150923/1000000)⟩, ⟨347, false, (64741/100000)⟩, ⟨26, true, (143971/1000000)⟩, ⟨126, true, (309223/1000000)⟩, ⟨678, true, (48397/500000)⟩, ⟨127, false, (348979/1000000)⟩, ⟨179, true, (119159/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨148, false, (93923/125000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨245, true, (43574826041/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (430090987/800000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 18, 20, 21, 22, 25, 26, 27, 28, 30, 31, 32, 33, 36, 38, 41, 44, 51, 52, 54, 55, 56, 58, 59, 65, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [16, 15, 3], ⟨39, true, (429773/1000000)⟩⟩, ⟨.polynomial 34, [92, 16, 18], ⟨49, true, (328009/1000000)⟩⟩, ⟨.polynomial 35, [92, 6, 13], ⟨58, true, (435859/1000000)⟩⟩, ⟨.polynomial 36, [7, 18, 21], ⟨89, true, (422269/1000000)⟩⟩, ⟨.polynomial 37, [14, 83, 23], ⟨258, true, (42007/125000)⟩⟩, ⟨.polynomial 95, [42, 84, 11], ⟨128, true, (528169/1000000)⟩⟩, ⟨.polynomial 38, [28, 84, 46], ⟨129, true, (347863/1000000)⟩⟩, ⟨.polynomial 96, [15, 86, 45], ⟨278, true, (1023/3125)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (1023/3125)⟩, ⟨129, true, (347863/1000000)⟩, ⟨128, true, (528169/1000000)⟩, ⟨258, true, (42007/125000)⟩, ⟨89, true, (422269/1000000)⟩, ⟨58, true, (435859/1000000)⟩, ⟨49, true, (328009/1000000)⟩, ⟨39, true, (429773/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [87, 13, 15], ⟨289, true, (84889/200000)⟩⟩, ⟨.polynomial 42, [22, 82, 15], ⟨138, true, (69407/200000)⟩⟩, ⟨.polynomial 97, [52, 49], ⟨237, true, (183823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [75, 20, 101, 45, 99, 4, 77], ⟨179, true, (127351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 91, 99, 48, 44, 95, 82], ⟨456, true, (72249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [76, 92, 100, 49, 10, 8], ⟨568, true, (31373/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [77, 93, 101, 50, 103, 36, 79], ⟨167, true, (49971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [78, 94, 102, 51, 11, 6], ⟨689, true, (137653/1000000)⟩⟩]
def state19 : List Endpoint := [⟨689, true, (137653/1000000)⟩, ⟨167, true, (49971/500000)⟩, ⟨568, true, (31373/250000)⟩, ⟨456, true, (72249/500000)⟩, ⟨179, true, (127351/1000000)⟩, ⟨237, true, (183823/1000000)⟩, ⟨138, true, (69407/200000)⟩, ⟨289, true, (84889/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [78, 94, 31, 50, 109, 44, 42], ⟨357, true, (261741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [79, 95, 32, 51, 49, 100, 86], ⟨457, true, (148741/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [80, 96, 33, 52, 49, 28, 43], ⟨567, true, (33927/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [81, 97, 34, 53, 16, 14, 43], ⟨578, true, (225449/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [80, 93, 107, 34, 112, 97, 49], ⟨146, true, (11377/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [81, 94, 108, 35, 19, 51, 48], ⟨469, true, (41879/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [80, 39, 37, 113, 109, 89, 6], ⟨678, true, (24547/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [78, 99, 104, 108, 25, 22, 21], ⟨69, true, (343927/1000000)⟩⟩]
def state20 : List Endpoint := [⟨69, true, (343927/1000000)⟩, ⟨678, true, (24547/250000)⟩, ⟨469, true, (41879/200000)⟩, ⟨146, true, (11377/31250)⟩, ⟨578, true, (225449/1000000)⟩, ⟨567, true, (33927/200000)⟩, ⟨457, true, (148741/1000000)⟩, ⟨357, true, (261741/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [77, 91, 103, 105, 102, 41, 42], ⟨679, true, (55053/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [76, 13, 103, 47, 76], ⟨127, false, (34207/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [77, 14, 104, 48, 112, 103, 56], ⟨347, true, (18277/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [78, 15, 105, 49, 112, 40, 99], ⟨367, true, (49401/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [79, 16, 106, 50, 109, 7, 6], ⟨467, true, (82953/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [80, 17, 107, 51, 109, 58, 56], ⟨478, true, (210759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [79, 98, 50, 3, 56, 99, 96], ⟨579, true, (13059/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [66, 2, 3, 107, 54, 123, 120], ⟨16, true, (139219/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (139219/1000000)⟩, ⟨579, true, (13059/125000)⟩, ⟨478, true, (210759/1000000)⟩, ⟨467, true, (82953/500000)⟩, ⟨367, true, (49401/500000)⟩, ⟨347, true, (18277/50000)⟩, ⟨127, false, (34207/100000)⟩, ⟨679, true, (55053/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [79, 16, 104, 105, 127, 65, 34], ⟨26, true, (79141/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [80, 17, 105, 106, 75, 27, 26], ⟨126, true, (322043/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [81, 18, 106, 107, 23, 26, 112], ⟨267, true, (142913/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [81, 100, 5, 103, 112, 25], ⟨137, true, (2577/20000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [80, 54, 24, 101, 130, 69, 38], ⟨27, true, (169809/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [81, 55, 25, 102, 60, 37, 36], ⟨37, true, (111667/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [82, 56, 26, 103, 6, 125, 14], ⟨67, true, (8621/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [83, 57, 27, 104, 33, 32], ⟨127, true, (9023/62500)⟩⟩]
def state22 : List Endpoint := [⟨127, true, (9023/62500)⟩, ⟨67, true, (8621/62500)⟩, ⟨37, true, (111667/500000)⟩, ⟨27, true, (169809/1000000)⟩, ⟨137, true, (2577/20000)⟩, ⟨267, true, (142913/1000000)⟩, ⟨126, true, (322043/1000000)⟩, ⟨26, true, (79141/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨127, true, (9023/62500)⟩, ⟨67, true, (8621/62500)⟩, ⟨37, true, (111667/500000)⟩, ⟨27, true, (169809/1000000)⟩, ⟨137, true, (2577/20000)⟩, ⟨267, true, (142913/1000000)⟩, ⟨126, true, (322043/1000000)⟩, ⟨26, true, (79141/500000)⟩, ⟨579, true, (13059/125000)⟩, ⟨478, true, (210759/1000000)⟩, ⟨467, true, (82953/500000)⟩, ⟨367, true, (49401/500000)⟩, ⟨347, true, (18277/50000)⟩, ⟨127, false, (34207/100000)⟩, ⟨679, true, (55053/500000)⟩, ⟨69, true, (343927/1000000)⟩, ⟨678, true, (24547/250000)⟩, ⟨469, true, (41879/200000)⟩, ⟨146, true, (11377/31250)⟩, ⟨578, true, (225449/1000000)⟩, ⟨567, true, (33927/200000)⟩, ⟨457, true, (148741/1000000)⟩, ⟨357, true, (261741/1000000)⟩, ⟨689, true, (137653/1000000)⟩, ⟨167, true, (49971/500000)⟩, ⟨568, true, (31373/250000)⟩, ⟨456, true, (72249/500000)⟩, ⟨179, true, (127351/1000000)⟩, ⟨138, true, (69407/200000)⟩, ⟨89, true, (422269/1000000)⟩, ⟨34, true, (47123/125000)⟩, ⟨379, true, (3129/20000)⟩, ⟨78, true, (161871/1000000)⟩, ⟨269, true, (105471/500000)⟩, ⟨168, true, (62973/500000)⟩, ⟨257, true, (36011/250000)⟩, ⟨256, true, (126847/1000000)⟩, ⟨157, true, (4187/40000)⟩, ⟨79, true, (47227/500000)⟩, ⟨789, true, (20743/125000)⟩, ⟨149, true, (124787/1000000)⟩, ⟨13, true, (81297/500000)⟩, ⟨359, true, (201021/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 36, 41, 43, 44, 45, 46, 49, 50, 52, 55, 58, 61, 63, 66, 68, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [3, 91, 35], ⟨25, true, (406853/1000000)⟩⟩, ⟨.polynomial 50, [8, 89, 82], ⟨28, true, (172141/500000)⟩⟩, ⟨.polynomial 98, [4, 93, 24], ⟨35, true, (23123/40000)⟩⟩, ⟨.polynomial 99, [5, 41, 34], ⟨39, true, (237119/500000)⟩⟩, ⟨.polynomial 52, [96, 95, 25], ⟨45, true, (334741/1000000)⟩⟩, ⟨.polynomial 53, [96, 6, 25], ⟨56, true, (400571/1000000)⟩⟩, ⟨.polynomial 54, [97, 38, 25], ⟨58, true, (1501/3125)⟩⟩, ⟨.polynomial 100, [42, 7, 44], ⟨125, true, (393087/1000000)⟩⟩]
def state23 : List Endpoint := [⟨125, true, (393087/1000000)⟩, ⟨58, true, (1501/3125)⟩, ⟨56, true, (400571/1000000)⟩, ⟨45, true, (334741/1000000)⟩, ⟨39, true, (237119/500000)⟩, ⟨35, true, (23123/40000)⟩, ⟨28, true, (172141/500000)⟩, ⟨25, true, (406853/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [44, 89, 33], ⟨258, true, (345339/1000000)⟩⟩, ⟨.polynomial 57, [15, 90, 43], ⟨128, true, (540989/1000000)⟩⟩, ⟨.polynomial 58, [10, 90, 37], ⟨129, true, (364719/1000000)⟩⟩, ⟨.polynomial 59, [16, 92, 27], ⟨278, true, (334101/1000000)⟩⟩, ⟨.polynomial 60, [93, 45, 35], ⟨289, true, (88319/200000)⟩⟩, ⟨.polynomial 61, [91, 87, 30], ⟨349, true, (79079/200000)⟩⟩, ⟨.polynomial 63, [18, 45, 41], ⟨139, true, (412651/1000000)⟩⟩, ⟨.polynomial 64, [26, 90, 31], ⟨378, true, (28999/100000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (28999/100000)⟩, ⟨139, true, (412651/1000000)⟩, ⟨349, true, (79079/200000)⟩, ⟨289, true, (88319/200000)⟩, ⟨278, true, (334101/1000000)⟩, ⟨129, true, (364719/1000000)⟩, ⟨128, true, (540989/1000000)⟩, ⟨258, true, (345339/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [86, 25, 83], ⟨148, true, (396759/1000000)⟩⟩, ⟨.polynomial 66, [54, 37, 41], ⟨156, true, (93563/250000)⟩⟩, ⟨.polynomial 67, [55, 37, 85], ⟨158, true, (105781/250000)⟩⟩, ⟨.polynomial 68, [43, 46, 33], ⟨169, true, (337399/1000000)⟩⟩, ⟨.polynomial 101, [87, 47, 59], ⟨189, true, (77259/200000)⟩⟩, ⟨.polynomial 71, [93, 61, 92, 4, 65], ⟨489, true, (158509/1000000)⟩⟩, ⟨.polynomial 102, [21, 94, 17, 13, 81], ⟨245, true, (43963/250000)⟩⟩, ⟨.polynomial 72, [18, 91, 69, 94, 67], ⟨59, true, (2667/20000)⟩⟩]
def state25 : List Endpoint := [⟨59, true, (2667/20000)⟩, ⟨245, true, (43963/250000)⟩, ⟨489, true, (158509/1000000)⟩, ⟨189, true, (77259/200000)⟩, ⟨169, true, (337399/1000000)⟩, ⟨158, true, (105781/250000)⟩, ⟨156, true, (93563/250000)⟩, ⟨148, true, (396759/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 6, [1, 92, 16, 95, 68], ⟨259, true, (10807/62500)⟩⟩, ⟨.polynomial 73, [51, 93, 96, 7, 69], ⟨569, true, (157659/1000000)⟩⟩, ⟨.polynomial 74, [98, 94, 97, 7, 70], ⟨589, true, (156861/1000000)⟩⟩, ⟨.polynomial 103, [121, 45, 120, 33, 83], ⟨16, true, (35317/250000)⟩⟩, ⟨.polynomial 75, [122, 11, 121, 18, 84], ⟨18, true, (107249/500000)⟩⟩, ⟨.polynomial 76, [19, 56, 18, 96, 76], ⟨127, true, (74503/500000)⟩⟩, ⟨.polynomial 10, [109, 98, 15, 103, 80], ⟨149, true, (132199/1000000)⟩⟩, ⟨.polynomial 77, [24, 112, 119, 22, 96], ⟨568, true, (13423/100000)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (13423/100000)⟩, ⟨149, true, (132199/1000000)⟩, ⟨127, true, (74503/500000)⟩, ⟨18, true, (107249/500000)⟩, ⟨16, true, (35317/250000)⟩, ⟨589, true, (156861/1000000)⟩, ⟨569, true, (157659/1000000)⟩, ⟨259, true, (10807/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 104, [120, 19, 61, 113, 97], ⟨689, true, (140441/1000000)⟩⟩, ⟨.polynomial 12, [21, 9, 20, 124, 113, 26, 99], ⟨789, true, (94413/500000)⟩⟩, ⟨.polynomial 80, [46, 10, 65, 29, 20, 125, 97], ⟨479, true, (78681/500000)⟩⟩, ⟨.polynomial 105, [102, 32, 19, 81, 63, 126, 94], ⟨137, true, (133177/1000000)⟩⟩, ⟨.polynomial 83, [104, 128, 5, 127, 107, 126, 80], ⟨79, true, (96707/1000000)⟩⟩, ⟨.polynomial 84, [111, 35, 52, 122, 33, 118, 89], ⟨36, true, (61997/500000)⟩⟩, ⟨.polynomial 85, [18, 123, 112, 28, 23, 119, 90], ⟨136, true, (137711/1000000)⟩⟩, ⟨.polynomial 86, [85, 119, 129, 14, 130, 28, 103], ⟨157, true, (56229/500000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (56229/500000)⟩, ⟨136, true, (137711/1000000)⟩, ⟨36, true, (61997/500000)⟩, ⟨79, true, (96707/1000000)⟩, ⟨137, true, (133177/1000000)⟩, ⟨479, true, (78681/500000)⟩, ⟨789, true, (94413/500000)⟩, ⟨689, true, (140441/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨157, true, (56229/500000)⟩, ⟨136, true, (137711/1000000)⟩, ⟨36, true, (61997/500000)⟩, ⟨79, true, (96707/1000000)⟩, ⟨137, true, (133177/1000000)⟩, ⟨479, true, (78681/500000)⟩, ⟨789, true, (94413/500000)⟩, ⟨689, true, (140441/1000000)⟩, ⟨568, true, (13423/100000)⟩, ⟨149, true, (132199/1000000)⟩, ⟨127, true, (74503/500000)⟩, ⟨18, true, (107249/500000)⟩, ⟨16, true, (35317/250000)⟩, ⟨589, true, (156861/1000000)⟩, ⟨569, true, (157659/1000000)⟩, ⟨259, true, (10807/62500)⟩, ⟨245, true, (43963/250000)⟩, ⟨489, true, (158509/1000000)⟩, ⟨189, true, (77259/200000)⟩, ⟨169, true, (337399/1000000)⟩, ⟨158, true, (105781/250000)⟩, ⟨148, true, (396759/1000000)⟩, ⟨378, true, (28999/100000)⟩, ⟨349, true, (79079/200000)⟩, ⟨129, true, (364719/1000000)⟩, ⟨128, true, (540989/1000000)⟩, ⟨56, true, (400571/1000000)⟩, ⟨45, true, (334741/1000000)⟩, ⟨35, true, (23123/40000)⟩, ⟨28, true, (172141/500000)⟩, ⟨37, true, (111667/500000)⟩, ⟨27, true, (169809/1000000)⟩, ⟨26, true, (79141/500000)⟩, ⟨579, true, (13059/125000)⟩, ⟨478, true, (210759/1000000)⟩, ⟨467, true, (82953/500000)⟩, ⟨367, true, (49401/500000)⟩, ⟨127, false, (34207/100000)⟩, ⟨678, true, (24547/250000)⟩, ⟨469, true, (41879/200000)⟩, ⟨146, true, (11377/31250)⟩, ⟨578, true, (225449/1000000)⟩, ⟨167, true, (49971/500000)⟩, ⟨456, true, (72249/500000)⟩, ⟨179, true, (127351/1000000)⟩, ⟨34, true, (47123/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨359, true, (201021/1000000)⟩, ⟨235, true, (210733/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 29, 30, 34, 35, 37, 38, 42, 43, 47, 48, 49, 50, 51, 53, 56, 57, 58, 59, 64, 66, 67, 70, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [16, 1, 43, 51, 89, 82, 57], ⟨256, true, (16349/125000)⟩⟩, ⟨.polynomial 106, [26, 81, 19, 93, 25, 82, 59], ⟨136, true, (68907/500000)⟩⟩, ⟨.polynomial 88, [102, 77, 13, 91, 31, 42, 62], ⟨46, true, (92309/500000)⟩⟩, ⟨.polynomial 89, [36, 28, 89, 23, 18, 76, 56], ⟨257, true, (32449/200000)⟩⟩, ⟨.polynomial 90, [97, 46, 94, 40, 55, 39, 61], ⟨267, true, (14537/100000)⟩⟩, ⟨.polynomial 26, [98, 24, 95, 85, 56, 44, 62], ⟨269, true, (115659/500000)⟩⟩, ⟨.polynomial 27, [51, 79, 105, 28, 53, 40, 63], ⟨78, true, (171561/1000000)⟩⟩, ⟨.polynomial 28, [100, 51, 92, 93, 58, 12, 69], ⟨379, true, (32883/200000)⟩⟩]
def state28 : List Endpoint := [⟨379, true, (32883/200000)⟩, ⟨78, true, (171561/1000000)⟩, ⟨269, true, (115659/500000)⟩, ⟨267, true, (14537/100000)⟩, ⟨257, true, (32449/200000)⟩, ⟨46, true, (92309/500000)⟩, ⟨136, true, (68907/500000)⟩, ⟨256, true, (16349/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 32, [39, 11, 94], ⟨29, true, (89879/250000)⟩⟩, ⟨.polynomial 92, [11, 6, 93], ⟨34, true, (100403/250000)⟩⟩, ⟨.polynomial 93, [12, 104, 91], ⟨38, true, (154997/500000)⟩⟩, ⟨.polynomial 94, [41, 14, 3], ⟨39, true, (60557/125000)⟩⟩, ⟨.polynomial 34, [110, 15, 17], ⟨49, true, (347069/1000000)⟩⟩, ⟨.polynomial 35, [110, 6, 54], ⟨58, true, (49001/100000)⟩⟩, ⟨.polynomial 36, [7, 17, 20], ⟨89, true, (228547/500000)⟩⟩, ⟨.polynomial 37, [14, 102, 23], ⟨258, true, (179011/500000)⟩⟩]
def state29 : List Endpoint := [⟨258, true, (179011/500000)⟩, ⟨89, true, (228547/500000)⟩, ⟨58, true, (49001/100000)⟩, ⟨49, true, (347069/1000000)⟩, ⟨39, true, (60557/125000)⟩, ⟨38, true, (154997/500000)⟩, ⟨34, true, (100403/250000)⟩, ⟨29, true, (89879/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [26, 102, 60], ⟨129, true, (369357/1000000)⟩⟩, ⟨.polynomial 96, [12, 104, 55], ⟨278, true, (168279/500000)⟩⟩, ⟨.polynomial 39, [105, 12, 25], ⟨289, true, (464759/1000000)⟩⟩, ⟨.polynomial 42, [17, 100, 65], ⟨138, true, (8919/25000)⟩⟩, ⟨.polynomial 97, [71, 57], ⟨237, true, (46427/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [93, 17, 118, 52, 116, 4, 95], ⟨179, true, (16281/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [93, 109, 116, 54, 49, 38, 100], ⟨456, true, (14577/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [94, 110, 117, 55, 9, 7], ⟨568, true, (137867/1000000)⟩⟩]
def state30 : List Endpoint := [⟨568, true, (137867/1000000)⟩, ⟨456, true, (14577/100000)⟩, ⟨179, true, (16281/125000)⟩, ⟨237, true, (46427/250000)⟩, ⟨138, true, (8919/25000)⟩, ⟨289, true, (464759/1000000)⟩, ⟨278, true, (168279/500000)⟩, ⟨129, true, (369357/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [95, 111, 118, 56, 120, 34, 97], ⟨167, true, (20421/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [96, 112, 119, 57, 10, 6], ⟨689, true, (37467/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [96, 112, 29, 57, 54, 75, 74], ⟨357, true, (134437/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [97, 113, 30, 58, 54, 43, 104], ⟨457, true, (150467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [98, 114, 31, 59, 54, 27, 42], ⟨567, true, (11667/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [99, 115, 32, 60, 15, 13, 42], ⟨578, true, (25191/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [98, 111, 124, 32, 129, 115, 51], ⟨146, true, (373797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [99, 112, 125, 33, 18, 54, 48], ⟨469, true, (229017/1000000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (229017/1000000)⟩, ⟨146, true, (373797/1000000)⟩, ⟨578, true, (25191/100000)⟩, ⟨567, true, (11667/62500)⟩, ⟨457, true, (150467/1000000)⟩, ⟨357, true, (134437/500000)⟩, ⟨689, true, (37467/250000)⟩, ⟨167, true, (20421/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨469, true, (229017/1000000)⟩, ⟨146, true, (373797/1000000)⟩, ⟨578, true, (25191/100000)⟩, ⟨567, true, (11667/62500)⟩, ⟨457, true, (150467/1000000)⟩, ⟨357, true, (134437/500000)⟩, ⟨689, true, (37467/250000)⟩, ⟨167, true, (20421/200000)⟩, ⟨568, true, (137867/1000000)⟩, ⟨456, true, (14577/100000)⟩, ⟨179, true, (16281/125000)⟩, ⟨237, true, (46427/250000)⟩, ⟨138, true, (8919/25000)⟩, ⟨278, true, (168279/500000)⟩, ⟨129, true, (369357/1000000)⟩, ⟨89, true, (228547/500000)⟩, ⟨49, true, (347069/1000000)⟩, ⟨39, true, (60557/125000)⟩, ⟨38, true, (154997/500000)⟩, ⟨34, true, (100403/250000)⟩, ⟨29, true, (89879/250000)⟩, ⟨379, true, (32883/200000)⟩, ⟨78, true, (171561/1000000)⟩, ⟨269, true, (115659/500000)⟩, ⟨257, true, (32449/200000)⟩, ⟨136, true, (68907/500000)⟩, ⟨256, true, (16349/125000)⟩, ⟨157, true, (56229/500000)⟩, ⟨79, true, (96707/1000000)⟩, ⟨137, true, (133177/1000000)⟩, ⟨479, true, (78681/500000)⟩, ⟨789, true, (94413/500000)⟩, ⟨149, true, (132199/1000000)⟩, ⟨127, true, (74503/500000)⟩, ⟨16, true, (35317/250000)⟩, ⟨489, true, (158509/1000000)⟩, ⟨148, true, (396759/1000000)⟩, ⟨349, true, (79079/200000)⟩, ⟨128, true, (540989/1000000)⟩, ⟨28, true, (172141/500000)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨49, false, (250136111/312500000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 36, 37, 38, 41, 42, 44, 49, 53, 55, 57, 61, 65, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [59, 30, 28, 91, 87, 68, 6], ⟨678, true, (99607/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [57, 78, 83, 86, 21, 18, 17], ⟨69, true, (368339/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [56, 70, 82, 84, 81, 32, 33], ⟨679, true, (5787/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [55, 13, 82, 36, 89, 81, 40], ⟨347, true, (18923/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [56, 14, 83, 37, 89, 29, 77], ⟨367, true, (10041/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [57, 15, 84, 38, 87, 6, 5], ⟨467, true, (175467/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [58, 16, 85, 39, 87, 42, 41], ⟨478, true, (225809/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [55, 13, 80, 81, 101, 46, 27], ⟨26, true, (4077/25000)⟩⟩]
def state32 : List Endpoint := [⟨26, true, (4077/25000)⟩, ⟨478, true, (225809/1000000)⟩, ⟨467, true, (175467/1000000)⟩, ⟨367, true, (10041/100000)⟩, ⟨347, true, (18923/50000)⟩, ⟨679, true, (5787/50000)⟩, ⟨69, true, (368339/1000000)⟩, ⟨678, true, (99607/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [56, 14, 81, 82, 52, 46, 22], ⟨126, true, (326687/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [57, 15, 82, 83, 20, 22, 88], ⟨267, true, (146183/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [56, 41, 20, 76, 103, 49, 30], ⟨27, true, (35271/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [57, 42, 21, 77, 53, 29, 28], ⟨37, true, (233799/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [58, 43, 22, 78, 46, 99, 10], ⟨67, true, (143319/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [59, 44, 23, 79, 51, 27], ⟨127, true, (75951/500000)⟩⟩, ⟨.polynomial 49, [3, 104, 38], ⟨25, true, (1079/2500)⟩⟩, ⟨.polynomial 50, [7, 102, 95], ⟨28, true, (8727/25000)⟩⟩]
def state33 : List Endpoint := [⟨28, true, (8727/25000)⟩, ⟨25, true, (1079/2500)⟩, ⟨127, true, (75951/500000)⟩, ⟨67, true, (143319/1000000)⟩, ⟨37, true, (233799/1000000)⟩, ⟨27, true, (35271/200000)⟩, ⟨267, true, (146183/1000000)⟩, ⟨126, true, (326687/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 98, [4, 106, 21], ⟨35, true, (595673/1000000)⟩⟩, ⟨.polynomial 99, [5, 45, 38], ⟨39, true, (494921/1000000)⟩⟩, ⟨.polynomial 52, [109, 108, 22], ⟨45, true, (336467/1000000)⟩⟩, ⟨.polynomial 53, [109, 6, 22], ⟨56, true, (422991/1000000)⟩⟩, ⟨.polynomial 54, [110, 42, 22], ⟨58, true, (516471/1000000)⟩⟩, ⟨.polynomial 100, [45, 7, 48], ⟨125, true, (85321/200000)⟩⟩, ⟨.polynomial 56, [48, 102, 30], ⟨258, true, (361659/1000000)⟩⟩, ⟨.polynomial 57, [14, 103, 64], ⟨128, true, (545633/1000000)⟩⟩]
def state34 : List Endpoint := [⟨128, true, (545633/1000000)⟩, ⟨258, true, (361659/1000000)⟩, ⟨125, true, (85321/200000)⟩, ⟨58, true, (516471/1000000)⟩, ⟨56, true, (422991/1000000)⟩, ⟨45, true, (336467/1000000)⟩, ⟨39, true, (494921/1000000)⟩, ⟨35, true, (595673/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [10, 103, 34], ⟨129, true, (7503/20000)⟩⟩, ⟨.polynomial 59, [15, 105, 24], ⟨278, true, (33879/100000)⟩⟩, ⟨.polynomial 60, [106, 49, 32], ⟨289, true, (237093/500000)⟩⟩, ⟨.polynomial 61, [104, 100, 27], ⟨349, true, (415017/1000000)⟩⟩, ⟨.polynomial 63, [57, 49, 38], ⟨139, true, (1337/3125)⟩⟩, ⟨.polynomial 64, [24, 103, 28], ⟨378, true, (293017/1000000)⟩⟩, ⟨.polynomial 65, [99, 23, 96], ⟨148, true, (411809/1000000)⟩⟩, ⟨.polynomial 66, [58, 34, 38], ⟨156, true, (80247/200000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (80247/200000)⟩, ⟨148, true, (411809/1000000)⟩, ⟨378, true, (293017/1000000)⟩, ⟨139, true, (1337/3125)⟩, ⟨349, true, (415017/1000000)⟩, ⟨289, true, (237093/500000)⟩, ⟨278, true, (33879/100000)⟩, ⟨129, true, (7503/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨156, true, (80247/200000)⟩, ⟨148, true, (411809/1000000)⟩, ⟨378, true, (293017/1000000)⟩, ⟨139, true, (1337/3125)⟩, ⟨349, true, (415017/1000000)⟩, ⟨289, true, (237093/500000)⟩, ⟨278, true, (33879/100000)⟩, ⟨129, true, (7503/20000)⟩, ⟨128, true, (545633/1000000)⟩, ⟨258, true, (361659/1000000)⟩, ⟨125, true, (85321/200000)⟩, ⟨58, true, (516471/1000000)⟩, ⟨56, true, (422991/1000000)⟩, ⟨45, true, (336467/1000000)⟩, ⟨39, true, (494921/1000000)⟩, ⟨35, true, (595673/1000000)⟩, ⟨28, true, (8727/25000)⟩, ⟨25, true, (1079/2500)⟩, ⟨37, true, (233799/1000000)⟩, ⟨27, true, (35271/200000)⟩, ⟨126, true, (326687/1000000)⟩, ⟨26, true, (4077/25000)⟩, ⟨478, true, (225809/1000000)⟩, ⟨467, true, (175467/1000000)⟩, ⟨367, true, (10041/100000)⟩, ⟨347, true, (18923/50000)⟩, ⟨679, true, (5787/50000)⟩, ⟨69, true, (368339/1000000)⟩, ⟨469, true, (229017/1000000)⟩, ⟨146, true, (373797/1000000)⟩, ⟨578, true, (25191/100000)⟩, ⟨167, true, (20421/200000)⟩, ⟨456, true, (14577/100000)⟩, ⟨179, true, (16281/125000)⟩, ⟨138, true, (8919/25000)⟩, ⟨89, true, (228547/500000)⟩, ⟨34, true, (100403/250000)⟩, ⟨379, true, (32883/200000)⟩, ⟨157, true, (56229/500000)⟩, ⟨789, true, (94413/500000)⟩, ⟨149, true, (132199/1000000)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (107532443/200000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 39, 41, 42, 44, 47, 51, 53, 59, 63, 64, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 67, [38, 30, 66], ⟨158, true, (57171/125000)⟩⟩, ⟨.polynomial 68, [32, 34, 27], ⟨169, true, (348093/1000000)⟩⟩, ⟨.polynomial 101, [68, 35, 41], ⟨189, true, (206037/500000)⟩⟩, ⟨.polynomial 70, [89, 6, 48, 7, 54], ⟨239, true, (134269/500000)⟩⟩, ⟨.polynomial 71, [75, 44, 74, 5, 48], ⟨489, true, (33067/200000)⟩⟩, ⟨.polynomial 102, [22, 76, 18, 14, 64], ⟨245, true, (92733/500000)⟩⟩, ⟨.polynomial 72, [19, 73, 52, 76, 50], ⟨59, true, (66937/500000)⟩⟩, ⟨.polynomial 6, [1, 74, 17, 77, 51], ⟨259, true, (186021/1000000)⟩⟩]
def state36 : List Endpoint := [⟨259, true, (186021/1000000)⟩, ⟨59, true, (66937/500000)⟩, ⟨245, true, (92733/500000)⟩, ⟨489, true, (33067/200000)⟩, ⟨239, true, (134269/500000)⟩, ⟨189, true, (206037/500000)⟩, ⟨169, true, (348093/1000000)⟩, ⟨158, true, (57171/125000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 73, [40, 75, 78, 8, 52], ⟨569, true, (83123/500000)⟩⟩, ⟨.polynomial 74, [80, 76, 79, 8, 53], ⟨589, true, (41817/250000)⟩⟩, ⟨.polynomial 103, [103, 39, 102, 30, 66], ⟨16, true, (71891/500000)⟩⟩, ⟨.polynomial 75, [104, 12, 103, 19, 67], ⟨18, true, (27197/125000)⟩⟩, ⟨.polynomial 76, [20, 45, 19, 78, 59], ⟨127, true, (3839/25000)⟩⟩, ⟨.polynomial 10, [91, 80, 16, 85, 63], ⟨149, true, (67177/500000)⟩⟩, ⟨.polynomial 77, [25, 94, 101, 23, 78], ⟨568, true, (3569/25000)⟩⟩, ⟨.polynomial 104, [102, 20, 50, 95, 79], ⟨689, true, (151401/1000000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (151401/1000000)⟩, ⟨568, true, (3569/25000)⟩, ⟨149, true, (67177/500000)⟩, ⟨127, true, (3839/25000)⟩, ⟨18, true, (27197/125000)⟩, ⟨16, true, (71891/500000)⟩, ⟨589, true, (41817/250000)⟩, ⟨569, true, (83123/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 78, [102, 9, 20, 33, 12, 29, 78], ⟨249, true, (87541/250000)⟩⟩, ⟨.polynomial 12, [23, 10, 22, 107, 96, 28, 82], ⟨789, true, (39851/200000)⟩⟩, ⟨.polynomial 80, [43, 11, 55, 31, 22, 108, 80], ⟨479, true, (41251/250000)⟩⟩, ⟨.polynomial 105, [85, 34, 21, 65, 53, 109, 78], ⟨137, true, (2729/20000)⟩⟩, ⟨.polynomial 83, [87, 111, 6, 110, 90, 109, 64], ⟨79, true, (48681/500000)⟩⟩, ⟨.polynomial 84, [94, 37, 48, 105, 35, 101, 73], ⟨36, true, (32329/250000)⟩⟩, ⟨.polynomial 85, [20, 106, 95, 30, 25, 102, 74], ⟨136, true, (140967/1000000)⟩⟩, ⟨.polynomial 17, [36, 102, 113, 6, 114, 15, 86], ⟨457, true, (152943/1000000)⟩⟩]
def state38 : List Endpoint := [⟨457, true, (152943/1000000)⟩, ⟨136, true, (140967/1000000)⟩, ⟨36, true, (32329/250000)⟩, ⟨79, true, (48681/500000)⟩, ⟨137, true, (2729/20000)⟩, ⟨479, true, (41251/250000)⟩, ⟨789, true, (39851/200000)⟩, ⟨249, true, (87541/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 86, [70, 103, 113, 16, 114, 31, 87], ⟨157, true, (116583/1000000)⟩⟩, ⟨.polynomial 87, [19, 2, 57, 70, 107, 100, 76], ⟨256, true, (133399/1000000)⟩⟩, ⟨.polynomial 106, [34, 99, 23, 111, 33, 100, 78], ⟨136, true, (142171/1000000)⟩⟩, ⟨.polynomial 88, [120, 95, 15, 109, 43, 56, 81], ⟨46, true, (191131/1000000)⟩⟩, ⟨.polynomial 89, [69, 36, 107, 27, 20, 94, 75], ⟨257, true, (169331/1000000)⟩⟩, ⟨.polynomial 90, [115, 60, 112, 53, 74, 52, 80], ⟨267, true, (37523/250000)⟩⟩, ⟨.polynomial 26, [116, 28, 113, 103, 75, 58, 81], ⟨269, true, (240977/1000000)⟩⟩, ⟨.polynomial 27, [67, 97, 123, 33, 74, 53, 82], ⟨78, true, (35587/200000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (35587/200000)⟩, ⟨269, true, (240977/1000000)⟩, ⟨267, true, (37523/250000)⟩, ⟨257, true, (169331/1000000)⟩, ⟨46, true, (191131/1000000)⟩, ⟨136, true, (142171/1000000)⟩, ⟨256, true, (133399/1000000)⟩, ⟨157, true, (116583/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨78, true, (35587/200000)⟩, ⟨269, true, (240977/1000000)⟩, ⟨267, true, (37523/250000)⟩, ⟨257, true, (169331/1000000)⟩, ⟨46, true, (191131/1000000)⟩, ⟨136, true, (142171/1000000)⟩, ⟨256, true, (133399/1000000)⟩, ⟨157, true, (116583/1000000)⟩, ⟨457, true, (152943/1000000)⟩, ⟨36, true, (32329/250000)⟩, ⟨79, true, (48681/500000)⟩, ⟨137, true, (2729/20000)⟩, ⟨479, true, (41251/250000)⟩, ⟨789, true, (39851/200000)⟩, ⟨689, true, (151401/1000000)⟩, ⟨568, true, (3569/25000)⟩, ⟨149, true, (67177/500000)⟩, ⟨127, true, (3839/25000)⟩, ⟨16, true, (71891/500000)⟩, ⟨589, true, (41817/250000)⟩, ⟨569, true, (83123/500000)⟩, ⟨245, true, (92733/500000)⟩, ⟨489, true, (33067/200000)⟩, ⟨148, true, (411809/1000000)⟩, ⟨349, true, (415017/1000000)⟩, ⟨128, true, (545633/1000000)⟩, ⟨56, true, (422991/1000000)⟩, ⟨28, true, (8727/25000)⟩, ⟨37, true, (233799/1000000)⟩, ⟨27, true, (35271/200000)⟩, ⟨26, true, (4077/25000)⟩, ⟨578, true, (25191/100000)⟩, ⟨179, true, (16281/125000)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨248, false, (1279513029/1953125000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 26, 27, 33, 36, 40, 44, 48, 50, 51, 53, 62, 65, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 28, [77, 32, 69, 70, 37, 12, 48], ⟨379, true, (41943/250000)⟩⟩, ⟨.polynomial 32, [30, 11, 71], ⟨29, true, (366717/1000000)⟩⟩, ⟨.polynomial 92, [11, 6, 70], ⟨34, true, (413447/1000000)⟩⟩, ⟨.polynomial 93, [12, 81, 69], ⟨38, true, (78829/250000)⟩⟩, ⟨.polynomial 94, [32, 14, 3], ⟨39, true, (498933/1000000)⟩⟩, ⟨.polynomial 33, [87, 86, 13], ⟨45, true, (338943/1000000)⟩⟩, ⟨.polynomial 34, [88, 16, 18], ⟨49, true, (177683/500000)⟩⟩, ⟨.polynomial 35, [88, 7, 38], ⟨58, true, (104569/200000)⟩⟩]
def state40 : List Endpoint := [⟨58, true, (104569/200000)⟩, ⟨49, true, (177683/500000)⟩, ⟨45, true, (338943/1000000)⟩, ⟨39, true, (498933/1000000)⟩, ⟨38, true, (78829/250000)⟩, ⟨34, true, (413447/1000000)⟩, ⟨29, true, (366717/1000000)⟩, ⟨379, true, (41943/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [8, 18, 21], ⟨89, true, (59319/125000)⟩⟩, ⟨.polynomial 37, [15, 80, 24], ⟨258, true, (369159/1000000)⟩⟩, ⟨.polynomial 38, [27, 80, 42], ⟨129, true, (47101/125000)⟩⟩, ⟨.polynomial 39, [82, 12, 25], ⟨289, true, (242689/500000)⟩⟩, ⟨.polynomial 107, [55, 80, 17], ⟨146, false, (640521/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [70, 16, 94, 42, 92, 2, 72], ⟨179, true, (32813/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 85, 92, 44, 8, 35, 77], ⟨456, true, (9251/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [71, 86, 93, 45, 7, 5], ⟨568, true, (18127/125000)⟩⟩]
def state41 : List Endpoint := [⟨568, true, (18127/125000)⟩, ⟨456, true, (9251/62500)⟩, ⟨179, true, (32813/250000)⟩, ⟨146, false, (640521/1000000)⟩, ⟨289, true, (242689/500000)⟩, ⟨129, true, (47101/125000)⟩, ⟨258, true, (369159/1000000)⟩, ⟨89, true, (59319/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [72, 87, 94, 46, 96, 33, 74], ⟨167, true, (20569/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [73, 88, 95, 47, 8, 5], ⟨689, true, (156059/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [73, 88, 28, 47, 12, 39, 80], ⟨457, true, (15307/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [74, 89, 29, 48, 45, 25, 39], ⟨567, true, (19507/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [75, 90, 30, 49, 12, 10, 39], ⟨578, true, (266631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 87, 99, 30, 104, 90, 44], ⟨146, true, (189191/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 88, 100, 31, 15, 46, 44], ⟨469, true, (238207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [75, 4, 104, 105, 101, 83, 7], ⟨678, true, (5027/50000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (5027/50000)⟩, ⟨469, true, (238207/1000000)⟩, ⟨146, true, (189191/500000)⟩, ⟨578, true, (266631/1000000)⟩, ⟨567, true, (19507/100000)⟩, ⟨457, true, (15307/100000)⟩, ⟨689, true, (156059/1000000)⟩, ⟨167, true, (20569/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 92, 97, 100, 22, 19, 17], ⟨69, true, (188679/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [72, 85, 96, 98, 95, 37, 38], ⟨679, true, (23661/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [71, 12, 96, 43, 103, 95, 50], ⟨347, true, (9619/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [72, 13, 97, 44, 103, 32, 92], ⟨367, true, (10113/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [73, 14, 98, 45, 101, 6, 5], ⟨467, true, (44959/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [74, 15, 99, 46, 101, 52, 51], ⟨478, true, (232617/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [71, 12, 95, 96, 115, 57, 28], ⟨26, true, (5147/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [72, 13, 96, 97, 68, 56, 20], ⟨126, true, (82081/250000)⟩⟩]
def state43 : List Endpoint := [⟨126, true, (82081/250000)⟩, ⟨26, true, (5147/31250)⟩, ⟨478, true, (232617/1000000)⟩, ⟨467, true, (44959/250000)⟩, ⟨367, true, (10113/100000)⟩, ⟨347, true, (9619/25000)⟩, ⟨679, true, (23661/200000)⟩, ⟨69, true, (188679/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [72, 90, 11, 39, 58, 50, 110], ⟨67, true, (146641/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [72, 46, 19, 91, 117, 60, 31], ⟨27, true, (178603/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [73, 47, 20, 92, 69, 30, 29], ⟨37, true, (236977/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [74, 48, 21, 93, 60, 24], ⟨127, true, (154577/1000000)⟩⟩, ⟨.polynomial 49, [2, 117, 39], ⟨25, true, (220467/500000)⟩⟩, ⟨.polynomial 50, [6, 115, 108], ⟨28, true, (21919/62500)⟩⟩, ⟨.polynomial 99, [3, 48, 37], ⟨39, true, (502111/1000000)⟩⟩, ⟨.polynomial 52, [121, 120, 20], ⟨45, true, (33907/100000)⟩⟩]
def state44 : List Endpoint := [⟨45, true, (33907/100000)⟩, ⟨39, true, (502111/1000000)⟩, ⟨28, true, (21919/62500)⟩, ⟨25, true, (220467/500000)⟩, ⟨127, true, (154577/1000000)⟩, ⟨37, true, (236977/1000000)⟩, ⟨27, true, (178603/1000000)⟩, ⟨67, true, (146641/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨45, true, (33907/100000)⟩, ⟨39, true, (502111/1000000)⟩, ⟨28, true, (21919/62500)⟩, ⟨25, true, (220467/500000)⟩, ⟨127, true, (154577/1000000)⟩, ⟨37, true, (236977/1000000)⟩, ⟨27, true, (178603/1000000)⟩, ⟨67, true, (146641/1000000)⟩, ⟨126, true, (82081/250000)⟩, ⟨26, true, (5147/31250)⟩, ⟨478, true, (232617/1000000)⟩, ⟨467, true, (44959/250000)⟩, ⟨367, true, (10113/100000)⟩, ⟨347, true, (9619/25000)⟩, ⟨679, true, (23661/200000)⟩, ⟨69, true, (188679/500000)⟩, ⟨678, true, (5027/50000)⟩, ⟨469, true, (238207/1000000)⟩, ⟨146, true, (189191/500000)⟩, ⟨578, true, (266631/1000000)⟩, ⟨567, true, (19507/100000)⟩, ⟨689, true, (156059/1000000)⟩, ⟨167, true, (20569/200000)⟩, ⟨568, true, (18127/125000)⟩, ⟨456, true, (9251/62500)⟩, ⟨179, true, (32813/250000)⟩, ⟨146, false, (640521/1000000)⟩, ⟨89, true, (59319/125000)⟩, ⟨38, true, (78829/250000)⟩, ⟨34, true, (413447/1000000)⟩, ⟨379, true, (41943/250000)⟩, ⟨78, true, (35587/200000)⟩, ⟨269, true, (240977/1000000)⟩, ⟨267, true, (37523/250000)⟩, ⟨257, true, (169331/1000000)⟩, ⟨256, true, (133399/1000000)⟩, ⟨157, true, (116583/1000000)⟩, ⟨137, true, (2729/20000)⟩, ⟨789, true, (39851/200000)⟩, ⟨149, true, (67177/500000)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 31, 36, 37, 39, 40, 41, 42, 43, 46, 47, 51, 53, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [87, 7, 20], ⟨56, true, (434711/1000000)⟩⟩, ⟨.polynomial 54, [88, 32, 20], ⟨58, true, (268783/500000)⟩⟩, ⟨.polynomial 100, [36, 6, 38], ⟨125, true, (440491/1000000)⟩⟩, ⟨.polynomial 56, [38, 80, 26], ⟨258, true, (74283/200000)⟩⟩, ⟨.polynomial 57, [12, 81, 45], ⟨128, true, (54727/100000)⟩⟩, ⟨.polynomial 58, [9, 81, 30], ⟨129, true, (378829/1000000)⟩⟩, ⟨.polynomial 59, [39, 83, 22], ⟨278, true, (21477/62500)⟩⟩, ⟨.polynomial 60, [84, 39, 28], ⟨289, true, (122509/250000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (122509/250000)⟩, ⟨278, true, (21477/62500)⟩, ⟨129, true, (378829/1000000)⟩, ⟨128, true, (54727/100000)⟩, ⟨258, true, (74283/200000)⟩, ⟨125, true, (440491/1000000)⟩, ⟨58, true, (268783/500000)⟩, ⟨56, true, (434711/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 61, [82, 79, 25], ⟨349, true, (424207/1000000)⟩⟩, ⟨.polynomial 63, [46, 39, 34], ⟨139, true, (217737/500000)⟩⟩, ⟨.polynomial 64, [22, 82, 26], ⟨378, true, (29467/100000)⟩⟩, ⟨.polynomial 108, [83, 82, 32], ⟨389, true, (342059/1000000)⟩⟩, ⟨.polynomial 65, [79, 22, 76], ⟨148, true, (418617/1000000)⟩⟩, ⟨.polynomial 66, [49, 33, 35], ⟨156, true, (207249/500000)⟩⟩, ⟨.polynomial 67, [50, 33, 78], ⟨158, true, (238107/500000)⟩⟩, ⟨.polynomial 68, [37, 40, 29], ⟨169, true, (176201/500000)⟩⟩]
def state46 : List Endpoint := [⟨169, true, (176201/500000)⟩, ⟨158, true, (238107/500000)⟩, ⟨156, true, (207249/500000)⟩, ⟨148, true, (418617/1000000)⟩, ⟨389, true, (342059/1000000)⟩, ⟨378, true, (29467/100000)⟩, ⟨139, true, (217737/500000)⟩, ⟨349, true, (424207/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 101, [80, 41, 54], ⟨189, true, (423507/1000000)⟩⟩, ⟨.polynomial 70, [100, 7, 61, 8, 67], ⟨239, true, (136949/500000)⟩⟩, ⟨.polynomial 71, [87, 57, 86, 5, 61], ⟨489, true, (168059/1000000)⟩⟩, ⟨.polynomial 102, [22, 88, 19, 15, 76], ⟨245, true, (191331/1000000)⟩⟩, ⟨.polynomial 72, [20, 85, 65, 88, 63], ⟨59, true, (26933/200000)⟩⟩, ⟨.polynomial 6, [1, 86, 18, 89, 64], ⟨259, true, (24003/125000)⟩⟩, ⟨.polynomial 73, [46, 87, 90, 8, 65], ⟨569, true, (2137/12500)⟩⟩, ⟨.polynomial 74, [92, 88, 91, 8, 66], ⟨589, true, (43249/250000)⟩⟩]
def state47 : List Endpoint := [⟨589, true, (43249/250000)⟩, ⟨569, true, (2137/12500)⟩, ⟨259, true, (24003/125000)⟩, ⟨59, true, (26933/200000)⟩, ⟨245, true, (191331/1000000)⟩, ⟨489, true, (168059/1000000)⟩, ⟨239, true, (136949/500000)⟩, ⟨189, true, (423507/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 103, [114, 42, 113, 32, 78], ⟨16, true, (14479/100000)⟩⟩, ⟨.polynomial 75, [115, 12, 114, 20, 79], ⟨18, true, (10941/50000)⟩⟩, ⟨.polynomial 76, [21, 51, 20, 90, 72], ⟨127, true, (155161/1000000)⟩⟩, ⟨.polynomial 10, [102, 92, 17, 97, 76], ⟨149, true, (135437/1000000)⟩⟩, ⟨.polynomial 109, [107, 14, 36, 52, 54], ⟨256, true, (68027/500000)⟩⟩, ⟨.polynomial 77, [27, 106, 113, 25, 91], ⟨568, true, (2309/15625)⟩⟩, ⟨.polynomial 104, [114, 22, 57, 107, 92], ⟨689, true, (9801/62500)⟩⟩, ⟨.polynomial 78, [114, 10, 22, 34, 13, 31, 91], ⟨249, true, (362333/1000000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (362333/1000000)⟩, ⟨689, true, (9801/62500)⟩, ⟨568, true, (2309/15625)⟩, ⟨256, true, (68027/500000)⟩, ⟨149, true, (135437/1000000)⟩, ⟨127, true, (155161/1000000)⟩, ⟨18, true, (10941/50000)⟩, ⟨16, true, (14479/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 110, [65, 11, 108, 31, 64, 119, 95], ⟨679, true, (120363/1000000)⟩⟩, ⟨.polynomial 12, [26, 12, 25, 120, 109, 31, 96], ⟨789, true, (3212/15625)⟩⟩, ⟨.polynomial 80, [47, 13, 64, 34, 25, 121, 94], ⟨479, true, (169077/1000000)⟩⟩, ⟨.polynomial 83, [100, 123, 7, 122, 103, 121, 78], ⟨79, true, (97691/1000000)⟩⟩, ⟨.polynomial 84, [107, 38, 51, 117, 37, 113, 87], ⟨36, true, (65609/500000)⟩⟩, ⟨.polynomial 17, [37, 113, 124, 5, 125, 15, 98], ⟨457, true, (19573/125000)⟩⟩, ⟨.polynomial 86, [83, 114, 124, 16, 125, 32, 99], ⟨157, true, (2957/25000)⟩⟩, ⟨.polynomial 106, [34, 110, 22, 121, 33, 111, 90], ⟨136, true, (71979/500000)⟩⟩]
def state49 : List Endpoint := [⟨136, true, (71979/500000)⟩, ⟨157, true, (2957/25000)⟩, ⟨457, true, (19573/125000)⟩, ⟨36, true, (65609/500000)⟩, ⟨79, true, (97691/1000000)⟩, ⟨479, true, (169077/1000000)⟩, ⟨789, true, (3212/15625)⟩, ⟨679, true, (120363/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨136, true, (71979/500000)⟩, ⟨157, true, (2957/25000)⟩, ⟨457, true, (19573/125000)⟩, ⟨36, true, (65609/500000)⟩, ⟨79, true, (97691/1000000)⟩, ⟨479, true, (169077/1000000)⟩, ⟨789, true, (3212/15625)⟩, ⟨679, true, (120363/1000000)⟩, ⟨689, true, (9801/62500)⟩, ⟨568, true, (2309/15625)⟩, ⟨256, true, (68027/500000)⟩, ⟨149, true, (135437/1000000)⟩, ⟨127, true, (155161/1000000)⟩, ⟨18, true, (10941/50000)⟩, ⟨16, true, (14479/100000)⟩, ⟨589, true, (43249/250000)⟩, ⟨569, true, (2137/12500)⟩, ⟨259, true, (24003/125000)⟩, ⟨245, true, (191331/1000000)⟩, ⟨489, true, (168059/1000000)⟩, ⟨169, true, (176201/500000)⟩, ⟨158, true, (238107/500000)⟩, ⟨148, true, (418617/1000000)⟩, ⟨389, true, (342059/1000000)⟩, ⟨378, true, (29467/100000)⟩, ⟨349, true, (424207/1000000)⟩, ⟨128, true, (54727/100000)⟩, ⟨56, true, (434711/1000000)⟩, ⟨39, true, (502111/1000000)⟩, ⟨28, true, (21919/62500)⟩, ⟨37, true, (236977/1000000)⟩, ⟨27, true, (178603/1000000)⟩, ⟨26, true, (5147/31250)⟩, ⟨478, true, (232617/1000000)⟩, ⟨467, true, (44959/250000)⟩, ⟨367, true, (10113/100000)⟩, ⟨469, true, (238207/1000000)⟩, ⟨146, true, (189191/500000)⟩, ⟨578, true, (266631/1000000)⟩, ⟨167, true, (20569/200000)⟩, ⟨179, true, (32813/250000)⟩, ⟨38, true, (78829/250000)⟩, ⟨34, true, (413447/1000000)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 27, 28, 29, 31, 35, 39, 41, 42, 45, 46, 49, 50, 51, 52, 57, 58, 59, 62, 65, 68, 69, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 88, [93, 69, 13, 82, 29, 37, 56], ⟨46, true, (96963/500000)⟩⟩, ⟨.polynomial 111, [42, 41, 24, 90, 29, 68, 60], ⟨137, true, (13863/100000)⟩⟩, ⟨.polynomial 89, [45, 28, 81, 23, 19, 69, 51], ⟨257, true, (2702/15625)⟩⟩, ⟨.polynomial 90, [89, 42, 86, 38, 50, 37, 56], ⟨267, true, (76081/500000)⟩⟩, ⟨.polynomial 26, [90, 24, 87, 78, 51, 40, 57], ⟨269, true, (245277/1000000)⟩⟩, ⟨.polynomial 27, [47, 72, 97, 29, 50, 38, 58], ⟨78, true, (180983/1000000)⟩⟩, ⟨.polynomial 28, [92, 46, 84, 85, 53, 11, 63], ⟨379, true, (16939/100000)⟩⟩, ⟨.polynomial 32, [38, 11, 86], ⟨29, true, (184647/500000)⟩⟩]
def state50 : List Endpoint := [⟨29, true, (184647/500000)⟩, ⟨379, true, (16939/100000)⟩, ⟨78, true, (180983/1000000)⟩, ⟨269, true, (245277/1000000)⟩, ⟨267, true, (76081/500000)⟩, ⟨257, true, (2702/15625)⟩, ⟨137, true, (13863/100000)⟩, ⟨46, true, (96963/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 92, [11, 7, 85], ⟨34, true, (13067/31250)⟩⟩, ⟨.polynomial 93, [12, 96, 84], ⟨38, true, (158609/500000)⟩⟩, ⟨.polynomial 94, [40, 14, 3], ⟨39, true, (252029/500000)⟩⟩, ⟨.polynomial 33, [102, 101, 13], ⟨45, true, (42823/125000)⟩⟩, ⟨.polynomial 34, [103, 16, 17], ⟨49, true, (44971/125000)⟩⟩, ⟨.polynomial 35, [103, 7, 51], ⟨58, true, (270307/500000)⟩⟩, ⟨.polynomial 36, [8, 18, 20], ⟨89, true, (242121/500000)⟩⟩, ⟨.polynomial 37, [25, 95, 24], ⟨258, true, (37683/100000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (37683/100000)⟩, ⟨89, true, (242121/500000)⟩, ⟨58, true, (270307/500000)⟩, ⟨49, true, (44971/125000)⟩, ⟨45, true, (42823/125000)⟩, ⟨39, true, (252029/500000)⟩, ⟨38, true, (158609/500000)⟩, ⟨34, true, (13067/31250)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [28, 95, 56], ⟨129, true, (379413/1000000)⟩⟩, ⟨.polynomial 39, [97, 12, 25], ⟨289, true, (495093/1000000)⟩⟩, ⟨.polynomial 107, [71, 95, 18], ⟨146, false, (319367/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [85, 16, 109, 50, 107, 2, 87], ⟨179, true, (131603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [85, 100, 107, 52, 8, 38, 92], ⟨456, true, (149561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [86, 101, 108, 53, 7, 5], ⟨568, true, (149151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [87, 102, 109, 54, 111, 34, 89], ⟨167, true, (20621/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [88, 103, 110, 55, 8, 5], ⟨689, true, (159213/1000000)⟩⟩]
def state52 : List Endpoint := [⟨689, true, (159213/1000000)⟩, ⟨167, true, (20621/200000)⟩, ⟨568, true, (149151/1000000)⟩, ⟨456, true, (149561/1000000)⟩, ⟨179, true, (131603/1000000)⟩, ⟨146, false, (319367/500000)⟩, ⟨289, true, (495093/1000000)⟩, ⟨129, true, (379413/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [88, 103, 28, 55, 51, 34, 40], ⟨567, true, (100073/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [89, 104, 29, 56, 11, 9, 40], ⟨578, true, (34369/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [88, 101, 113, 29, 118, 104, 48], ⟨146, true, (47553/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [89, 102, 114, 30, 14, 52, 46], ⟨469, true, (242281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [89, 30, 118, 119, 115, 97, 6], ⟨678, true, (101139/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [87, 106, 111, 114, 21, 18, 16], ⟨69, true, (381603/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [85, 10, 109, 42, 116, 108, 55], ⟨347, true, (193841/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [86, 11, 110, 43, 116, 31, 105], ⟨367, true, (50713/500000)⟩⟩]
def state53 : List Endpoint := [⟨367, true, (50713/500000)⟩, ⟨347, true, (193841/500000)⟩, ⟨69, true, (381603/1000000)⟩, ⟨678, true, (101139/1000000)⟩, ⟨469, true, (242281/1000000)⟩, ⟨146, true, (47553/125000)⟩, ⟨578, true, (34369/125000)⟩, ⟨567, true, (100073/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨367, true, (50713/500000)⟩, ⟨347, true, (193841/500000)⟩, ⟨69, true, (381603/1000000)⟩, ⟨678, true, (101139/1000000)⟩, ⟨469, true, (242281/1000000)⟩, ⟨146, true, (47553/125000)⟩, ⟨578, true, (34369/125000)⟩, ⟨567, true, (100073/500000)⟩, ⟨689, true, (159213/1000000)⟩, ⟨167, true, (20621/200000)⟩, ⟨568, true, (149151/1000000)⟩, ⟨456, true, (149561/1000000)⟩, ⟨179, true, (131603/1000000)⟩, ⟨146, false, (319367/500000)⟩, ⟨129, true, (379413/1000000)⟩, ⟨89, true, (242121/500000)⟩, ⟨45, true, (42823/125000)⟩, ⟨39, true, (252029/500000)⟩, ⟨38, true, (158609/500000)⟩, ⟨34, true, (13067/31250)⟩, ⟨29, true, (184647/500000)⟩, ⟨379, true, (16939/100000)⟩, ⟨78, true, (180983/1000000)⟩, ⟨269, true, (245277/1000000)⟩, ⟨267, true, (76081/500000)⟩, ⟨257, true, (2702/15625)⟩, ⟨137, true, (13863/100000)⟩, ⟨157, true, (2957/25000)⟩, ⟨79, true, (97691/1000000)⟩, ⟨789, true, (3212/15625)⟩, ⟨679, true, (120363/1000000)⟩, ⟨256, true, (68027/500000)⟩, ⟨149, true, (135437/1000000)⟩, ⟨127, true, (155161/1000000)⟩, ⟨16, true, (14479/100000)⟩, ⟨489, true, (168059/1000000)⟩, ⟨148, true, (418617/1000000)⟩, ⟨128, true, (54727/100000)⟩, ⟨56, true, (434711/1000000)⟩, ⟨28, true, (21919/62500)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 36, 38, 39, 42, 43, 44, 46, 51, 54, 58, 59, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [52, 12, 76, 33, 79, 5, 4], ⟨467, true, (181711/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [53, 13, 77, 34, 79, 37, 36], ⟨478, true, (4709/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [50, 10, 73, 74, 93, 41, 22], ⟨26, true, (20659/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [51, 11, 74, 75, 47, 40, 17], ⟨126, true, (164449/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [51, 68, 10, 31, 42, 38, 88], ⟨67, true, (37203/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [51, 34, 17, 69, 95, 44, 25], ⟨27, true, (179391/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 35, 18, 70, 48, 24, 23], ⟨37, true, (59527/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [53, 36, 19, 71, 44, 21], ⟨127, true, (77759/500000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (77759/500000)⟩, ⟨37, true, (59527/250000)⟩, ⟨27, true, (179391/1000000)⟩, ⟨67, true, (37203/250000)⟩, ⟨126, true, (164449/500000)⟩, ⟨26, true, (20659/125000)⟩, ⟨478, true, (4709/20000)⟩, ⟨467, true, (181711/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [2, 95, 33], ⟨25, true, (445319/1000000)⟩⟩, ⟨.polynomial 50, [6, 93, 86], ⟨28, true, (43909/125000)⟩⟩, ⟨.polynomial 99, [3, 38, 31], ⟨39, true, (505189/1000000)⟩⟩, ⟨.polynomial 53, [98, 6, 18], ⟨56, true, (220979/500000)⟩⟩, ⟨.polynomial 54, [99, 34, 18], ⟨58, true, (109787/200000)⟩⟩, ⟨.polynomial 100, [38, 5, 40], ⟨125, true, (223363/500000)⟩⟩, ⟨.polynomial 56, [45, 91, 24], ⟨258, true, (75641/200000)⟩⟩, ⟨.polynomial 57, [11, 92, 56], ⟨128, true, (136961/250000)⟩⟩]
def state55 : List Endpoint := [⟨128, true, (136961/250000)⟩, ⟨258, true, (75641/200000)⟩, ⟨125, true, (223363/500000)⟩, ⟨58, true, (109787/200000)⟩, ⟨56, true, (220979/500000)⟩, ⟨39, true, (505189/1000000)⟩, ⟨28, true, (43909/125000)⟩, ⟨25, true, (445319/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 58, [8, 92, 28], ⟨129, true, (380121/1000000)⟩⟩, ⟨.polynomial 59, [41, 94, 20], ⟨278, true, (346301/1000000)⟩⟩, ⟨.polynomial 60, [95, 41, 26], ⟨289, true, (49749/100000)⟩⟩, ⟨.polynomial 61, [93, 90, 23], ⟨349, true, (428281/1000000)⟩⟩, ⟨.polynomial 63, [46, 41, 32], ⟨139, true, (439623/1000000)⟩⟩, ⟨.polynomial 64, [21, 93, 24], ⟨378, true, (59113/200000)⟩⟩, ⟨.polynomial 108, [94, 93, 30], ⟨389, true, (345213/1000000)⟩⟩, ⟨.polynomial 65, [90, 21, 87], ⟨148, true, (8429/20000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (8429/20000)⟩, ⟨389, true, (345213/1000000)⟩, ⟨378, true, (59113/200000)⟩, ⟨139, true, (439623/1000000)⟩, ⟨349, true, (428281/1000000)⟩, ⟨289, true, (49749/100000)⟩, ⟨278, true, (346301/1000000)⟩, ⟨129, true, (380121/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [51, 31, 33], ⟨156, true, (421531/1000000)⟩⟩, ⟨.polynomial 67, [52, 31, 89], ⟨158, true, (60779/125000)⟩⟩, ⟨.polynomial 68, [35, 38, 56], ⟨169, true, (355071/1000000)⟩⟩, ⟨.polynomial 101, [91, 39, 56], ⟨189, true, (430171/1000000)⟩⟩, ⟨.polynomial 70, [111, 7, 72, 8, 78], ⟨239, true, (138259/500000)⟩⟩, ⟨.polynomial 71, [98, 61, 97, 5, 72], ⟨489, true, (169249/1000000)⟩⟩, ⟨.polynomial 102, [21, 99, 46, 15, 87], ⟨245, true, (195961/1000000)⟩⟩, ⟨.polynomial 72, [47, 96, 76, 99, 74], ⟨59, true, (135733/1000000)⟩⟩]
def state57 : List Endpoint := [⟨59, true, (135733/1000000)⟩, ⟨245, true, (195961/1000000)⟩, ⟨489, true, (169249/1000000)⟩, ⟨239, true, (138259/500000)⟩, ⟨189, true, (430171/1000000)⟩, ⟨169, true, (355071/1000000)⟩, ⟨158, true, (60779/125000)⟩, ⟨156, true, (421531/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 6, [1, 97, 18, 100, 75], ⟨259, true, (97663/500000)⟩⟩, ⟨.polynomial 73, [44, 98, 101, 8, 76], ⟨569, true, (173567/1000000)⟩⟩, ⟨.polynomial 74, [103, 99, 102, 8, 77], ⟨589, true, (176041/1000000)⟩⟩, ⟨.polynomial 103, [125, 40, 124, 31, 89], ⟨16, true, (14519/100000)⟩⟩, ⟨.polynomial 75, [126, 12, 125, 20, 90], ⟨18, true, (27413/125000)⟩⟩, ⟨.polynomial 76, [21, 49, 20, 101, 83], ⟨127, true, (155723/1000000)⟩⟩, ⟨.polynomial 10, [113, 103, 17, 108, 87], ⟨149, true, (5441/40000)⟩⟩, ⟨.polynomial 109, [118, 14, 35, 50, 52], ⟨256, true, (138387/1000000)⟩⟩]
def state58 : List Endpoint := [⟨256, true, (138387/1000000)⟩, ⟨149, true, (5441/40000)⟩, ⟨127, true, (155723/1000000)⟩, ⟨18, true, (27413/125000)⟩, ⟨16, true, (14519/100000)⟩, ⟨589, true, (176041/1000000)⟩, ⟨569, true, (173567/1000000)⟩, ⟨259, true, (97663/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 77, [27, 117, 124, 25, 102], ⟨568, true, (18841/125000)⟩⟩, ⟨.polynomial 104, [125, 22, 56, 118, 103], ⟨689, true, (159603/1000000)⟩⟩, ⟨.polynomial 78, [125, 10, 22, 33, 13, 58, 102], ⟨249, true, (368989/1000000)⟩⟩, ⟨.polynomial 110, [67, 11, 119, 31, 66, 130, 106], ⟨679, true, (122559/1000000)⟩⟩, ⟨.polynomial 12, [26, 12, 25, 131, 120, 31, 107], ⟨789, true, (104581/500000)⟩⟩, ⟨.polynomial 80, [46, 13, 66, 61, 25, 132, 105], ⟨479, true, (21467/125000)⟩⟩, ⟨.polynomial 83, [111, 134, 7, 133, 114, 132, 89], ⟨79, true, (9787/100000)⟩⟩, ⟨.polynomial 84, [118, 37, 49, 128, 36, 124, 98], ⟨36, true, (6603/50000)⟩⟩]
def state59 : List Endpoint := [⟨36, true, (6603/50000)⟩, ⟨79, true, (9787/100000)⟩, ⟨479, true, (21467/125000)⟩, ⟨789, true, (104581/500000)⟩, ⟨679, true, (122559/1000000)⟩, ⟨249, true, (368989/1000000)⟩, ⟨689, true, (159603/1000000)⟩, ⟨568, true, (18841/125000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨36, true, (6603/50000)⟩, ⟨79, true, (9787/100000)⟩, ⟨479, true, (21467/125000)⟩, ⟨789, true, (104581/500000)⟩, ⟨679, true, (122559/1000000)⟩, ⟨249, true, (368989/1000000)⟩, ⟨689, true, (159603/1000000)⟩, ⟨568, true, (18841/125000)⟩, ⟨256, true, (138387/1000000)⟩, ⟨149, true, (5441/40000)⟩, ⟨127, true, (155723/1000000)⟩, ⟨18, true, (27413/125000)⟩, ⟨16, true, (14519/100000)⟩, ⟨589, true, (176041/1000000)⟩, ⟨569, true, (173567/1000000)⟩, ⟨259, true, (97663/500000)⟩, ⟨245, true, (195961/1000000)⟩, ⟨489, true, (169249/1000000)⟩, ⟨189, true, (430171/1000000)⟩, ⟨169, true, (355071/1000000)⟩, ⟨158, true, (60779/125000)⟩, ⟨148, true, (8429/20000)⟩, ⟨389, true, (345213/1000000)⟩, ⟨378, true, (59113/200000)⟩, ⟨349, true, (428281/1000000)⟩, ⟨129, true, (380121/1000000)⟩, ⟨128, true, (136961/250000)⟩, ⟨56, true, (220979/500000)⟩, ⟨39, true, (505189/1000000)⟩, ⟨28, true, (43909/125000)⟩, ⟨37, true, (59527/250000)⟩, ⟨27, true, (179391/1000000)⟩, ⟨26, true, (20659/125000)⟩, ⟨478, true, (4709/20000)⟩, ⟨467, true, (181711/1000000)⟩, ⟨367, true, (50713/500000)⟩, ⟨469, true, (242281/1000000)⟩, ⟨146, true, (47553/125000)⟩, ⟨578, true, (34369/125000)⟩, ⟨167, true, (20621/200000)⟩, ⟨179, true, (131603/1000000)⟩, ⟨45, true, (42823/125000)⟩, ⟨38, true, (158609/500000)⟩, ⟨34, true, (13067/31250)⟩, ⟨579, true, (13059/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 28, 31, 32, 36, 37, 38, 41, 42, 45, 46, 47, 48, 52, 53, 54, 57, 60, 64, 66, 67, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 17, [41, 80, 91, 5, 92, 15, 65], ⟨457, true, (31789/200000)⟩⟩, ⟨.polynomial 86, [50, 81, 91, 16, 92, 26, 66], ⟨157, true, (23817/200000)⟩⟩, ⟨.polynomial 106, [28, 77, 20, 88, 27, 78, 57], ⟨136, true, (36217/250000)⟩⟩, ⟨.polynomial 88, [97, 73, 14, 86, 32, 40, 60], ⟨46, true, (97549/500000)⟩⟩, ⟨.polynomial 111, [46, 44, 26, 94, 32, 72, 64], ⟨137, true, (69859/500000)⟩⟩, ⟨.polynomial 89, [49, 31, 85, 25, 20, 73, 55], ⟨257, true, (17481/100000)⟩⟩, ⟨.polynomial 90, [93, 45, 90, 41, 54, 40, 60], ⟨267, true, (2391/15625)⟩⟩, ⟨.polynomial 26, [94, 26, 91, 82, 55, 43, 61], ⟨269, true, (123713/500000)⟩⟩]
def state60 : List Endpoint := [⟨269, true, (123713/500000)⟩, ⟨267, true, (2391/15625)⟩, ⟨257, true, (17481/100000)⟩, ⟨137, true, (69859/500000)⟩, ⟨46, true, (97549/500000)⟩, ⟨136, true, (36217/250000)⟩, ⟨157, true, (23817/200000)⟩, ⟨457, true, (31789/200000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 27, [51, 76, 101, 31, 54, 41, 62], ⟨78, true, (182293/1000000)⟩⟩, ⟨.polynomial 28, [96, 49, 88, 89, 57, 11, 67], ⟨379, true, (170349/1000000)⟩⟩, ⟨.polynomial 32, [41, 11, 90], ⟨29, true, (370261/1000000)⟩⟩, ⟨.polynomial 92, [11, 7, 89], ⟨34, true, (210079/500000)⟩⟩, ⟨.polynomial 93, [12, 100, 88], ⟨38, true, (15903/50000)⟩⟩, ⟨.polynomial 94, [43, 14, 3], ⟨39, true, (506327/1000000)⟩⟩, ⟨.polynomial 33, [106, 105, 13], ⟨45, true, (68989/200000)⟩⟩, ⟨.polynomial 34, [107, 16, 17], ⟨49, true, (181303/500000)⟩⟩]
def state61 : List Endpoint := [⟨49, true, (181303/500000)⟩, ⟨45, true, (68989/200000)⟩, ⟨39, true, (506327/1000000)⟩, ⟨38, true, (15903/50000)⟩, ⟨34, true, (210079/500000)⟩, ⟨29, true, (370261/1000000)⟩, ⟨379, true, (170349/1000000)⟩, ⟨78, true, (182293/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 35, [107, 7, 54], ⟨58, true, (110049/200000)⟩⟩, ⟨.polynomial 36, [8, 18, 20], ⟨89, true, (19573/40000)⟩⟩, ⟨.polynomial 37, [26, 99, 25], ⟨258, true, (76423/200000)⟩⟩, ⟨.polynomial 38, [29, 99, 59], ⟨129, true, (190163/500000)⟩⟩, ⟨.polynomial 39, [101, 12, 26], ⟨289, true, (500029/1000000)⟩⟩, ⟨.polynomial 107, [75, 99, 18], ⟨146, false, (9966/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [89, 16, 113, 53, 111, 2, 91], ⟨179, true, (65863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [89, 104, 111, 55, 8, 39, 96], ⟨456, true, (75349/500000)⟩⟩]
def state62 : List Endpoint := [⟨456, true, (75349/500000)⟩, ⟨179, true, (65863/500000)⟩, ⟨146, false, (9966/15625)⟩, ⟨289, true, (500029/1000000)⟩, ⟨129, true, (190163/500000)⟩, ⟨258, true, (76423/200000)⟩, ⟨89, true, (19573/40000)⟩, ⟨58, true, (110049/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [90, 105, 112, 56, 7, 5], ⟨568, true, (18947/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 106, 113, 57, 115, 35, 93], ⟨167, true, (103197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [92, 107, 114, 58, 8, 5], ⟨689, true, (80421/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [92, 107, 28, 58, 54, 35, 41], ⟨567, true, (40697/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [93, 108, 29, 59, 11, 9, 41], ⟨578, true, (279633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [92, 105, 117, 29, 122, 108, 50], ⟨146, true, (3813/10000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [93, 106, 118, 30, 14, 54, 47], ⟨469, true, (122111/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [93, 30, 122, 123, 119, 101, 6], ⟨678, true, (10149/100000)⟩⟩]
def state63 : List Endpoint := [⟨678, true, (10149/100000)⟩, ⟨469, true, (122111/500000)⟩, ⟨146, true, (3813/10000)⟩, ⟨578, true, (279633/1000000)⟩, ⟨567, true, (40697/200000)⟩, ⟨689, true, (80421/500000)⟩, ⟨167, true, (103197/1000000)⟩, ⟨568, true, (18947/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨678, true, (10149/100000)⟩, ⟨469, true, (122111/500000)⟩, ⟨146, true, (3813/10000)⟩, ⟨578, true, (279633/1000000)⟩, ⟨567, true, (40697/200000)⟩, ⟨689, true, (80421/500000)⟩, ⟨167, true, (103197/1000000)⟩, ⟨568, true, (18947/125000)⟩, ⟨456, true, (75349/500000)⟩, ⟨179, true, (65863/500000)⟩, ⟨146, false, (9966/15625)⟩, ⟨129, true, (190163/500000)⟩, ⟨89, true, (19573/40000)⟩, ⟨49, true, (181303/500000)⟩, ⟨45, true, (68989/200000)⟩, ⟨39, true, (506327/1000000)⟩, ⟨38, true, (15903/50000)⟩, ⟨34, true, (210079/500000)⟩, ⟨29, true, (370261/1000000)⟩, ⟨379, true, (170349/1000000)⟩, ⟨78, true, (182293/1000000)⟩, ⟨269, true, (123713/500000)⟩, ⟨267, true, (2391/15625)⟩, ⟨257, true, (17481/100000)⟩, ⟨137, true, (69859/500000)⟩, ⟨136, true, (36217/250000)⟩, ⟨157, true, (23817/200000)⟩, ⟨79, true, (9787/100000)⟩, ⟨789, true, (104581/500000)⟩, ⟨679, true, (122559/1000000)⟩, ⟨256, true, (138387/1000000)⟩, ⟨149, true, (5441/40000)⟩, ⟨127, true, (155723/1000000)⟩, ⟨16, true, (14519/100000)⟩, ⟨569, true, (173567/1000000)⟩, ⟨489, true, (169249/1000000)⟩, ⟨148, true, (8429/20000)⟩, ⟨349, true, (428281/1000000)⟩, ⟨128, true, (136961/250000)⟩, ⟨56, true, (220979/500000)⟩, ⟨28, true, (43909/125000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 33, 35, 36, 40, 41, 42, 44, 46, 49, 53, 56, 58, 59, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [55, 74, 79, 82, 18, 15, 13], ⟨69, true, (76819/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [53, 10, 77, 33, 84, 76, 38], ⟨347, true, (97239/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [54, 11, 78, 34, 84, 27, 73], ⟨367, true, (12697/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [55, 12, 79, 35, 82, 5, 4], ⟨467, true, (91271/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [56, 13, 80, 36, 82, 40, 39], ⟨478, true, (236657/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [53, 10, 76, 77, 96, 45, 23], ⟨26, true, (4137/25000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [54, 11, 77, 78, 50, 44, 17], ⟨126, true, (329099/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 13, 3, 74, 75, 72, 41], ⟨579, true, (104747/1000000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (104747/1000000)⟩, ⟨126, true, (329099/1000000)⟩, ⟨26, true, (4137/25000)⟩, ⟨478, true, (236657/1000000)⟩, ⟨467, true, (91271/500000)⟩, ⟨367, true, (12697/125000)⟩, ⟨347, true, (97239/250000)⟩, ⟨69, true, (76819/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [55, 72, 11, 34, 47, 41, 92], ⟨67, true, (150059/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [55, 37, 18, 73, 99, 49, 27], ⟨27, true, (7187/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [56, 38, 19, 74, 52, 26, 25], ⟨37, true, (119301/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [57, 39, 20, 75, 49, 22], ⟨127, true, (19481/125000)⟩⟩, ⟨.polynomial 49, [2, 99, 35], ⟨25, true, (89497/200000)⟩⟩, ⟨.polynomial 50, [7, 97, 90], ⟨28, true, (8787/25000)⟩⟩, ⟨.polynomial 99, [3, 41, 33], ⟨39, true, (506821/1000000)⟩⟩, ⟨.polynomial 53, [102, 6, 19], ⟨56, true, (27909/62500)⟩⟩]
def state65 : List Endpoint := [⟨56, true, (27909/62500)⟩, ⟨39, true, (506821/1000000)⟩, ⟨28, true, (8787/25000)⟩, ⟨25, true, (89497/200000)⟩, ⟨127, true, (19481/125000)⟩, ⟨37, true, (119301/500000)⟩, ⟨27, true, (7187/40000)⟩, ⟨67, true, (150059/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [103, 36, 19], ⟨58, true, (277463/500000)⟩⟩, ⟨.polynomial 100, [40, 5, 43], ⟨125, true, (449743/1000000)⟩⟩, ⟨.polynomial 56, [48, 95, 25], ⟨258, true, (382963/1000000)⟩⟩, ⟨.polynomial 57, [12, 96, 60], ⟨128, true, (109609/200000)⟩⟩, ⟨.polynomial 58, [8, 96, 29], ⟨129, true, (190287/500000)⟩⟩, ⟨.polynomial 59, [43, 98, 21], ⟨278, true, (173757/500000)⟩⟩, ⟨.polynomial 60, [99, 43, 27], ⟨289, true, (125317/250000)⟩⟩, ⟨.polynomial 61, [97, 94, 24], ⟨349, true, (215111/500000)⟩⟩]
def state66 : List Endpoint := [⟨349, true, (215111/500000)⟩, ⟨289, true, (125317/250000)⟩, ⟨278, true, (173757/500000)⟩, ⟨129, true, (190287/500000)⟩, ⟨128, true, (109609/200000)⟩, ⟨258, true, (382963/1000000)⟩, ⟨125, true, (449743/1000000)⟩, ⟨58, true, (277463/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 63, [48, 43, 33], ⟨139, true, (441793/1000000)⟩⟩, ⟨.polynomial 64, [22, 97, 25], ⟨378, true, (148033/500000)⟩⟩, ⟨.polynomial 108, [98, 97, 31], ⟨389, true, (173421/500000)⟩⟩, ⟨.polynomial 65, [94, 22, 91], ⟨148, true, (422657/1000000)⟩⟩, ⟨.polynomial 66, [54, 32, 34], ⟨156, true, (425767/1000000)⟩⟩, ⟨.polynomial 67, [55, 32, 93], ⟨158, true, (245859/500000)⟩⟩, ⟨.polynomial 68, [36, 39, 59], ⟨169, true, (178741/500000)⟩⟩, ⟨.polynomial 101, [95, 40, 59], ⟨189, true, (13559/31250)⟩⟩]
def state67 : List Endpoint := [⟨189, true, (13559/31250)⟩, ⟨169, true, (178741/500000)⟩, ⟨158, true, (245859/500000)⟩, ⟨156, true, (425767/1000000)⟩, ⟨148, true, (422657/1000000)⟩, ⟨389, true, (173421/500000)⟩, ⟨378, true, (148033/500000)⟩, ⟨139, true, (441793/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 70, [115, 7, 76, 8, 82], ⟨239, true, (69457/250000)⟩⟩, ⟨.polynomial 71, [102, 64, 101, 5, 76], ⟨489, true, (33959/200000)⟩⟩, ⟨.polynomial 102, [21, 103, 48, 15, 91], ⟨245, true, (24887/125000)⟩⟩, ⟨.polynomial 72, [49, 100, 80, 103, 78], ⟨59, true, (136451/1000000)⟩⟩, ⟨.polynomial 6, [1, 101, 18, 104, 79], ⟨259, true, (49299/250000)⟩⟩, ⟨.polynomial 73, [45, 102, 105, 8, 80], ⟨569, true, (219/1250)⟩⟩, ⟨.polynomial 74, [107, 103, 106, 8, 81], ⟨589, true, (44427/250000)⟩⟩, ⟨.polynomial 103, [129, 41, 128, 32, 93], ⟨16, true, (145347/1000000)⟩⟩]
def state68 : List Endpoint := [⟨16, true, (145347/1000000)⟩, ⟨589, true, (44427/250000)⟩, ⟨569, true, (219/1250)⟩, ⟨259, true, (49299/250000)⟩, ⟨59, true, (136451/1000000)⟩, ⟨245, true, (24887/125000)⟩, ⟨489, true, (33959/200000)⟩, ⟨239, true, (69457/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 75, [130, 12, 129, 20, 94], ⟨18, true, (27437/125000)⟩⟩, ⟨.polynomial 76, [21, 50, 20, 105, 87], ⟨127, true, (1949/12500)⟩⟩, ⟨.polynomial 10, [117, 107, 17, 112, 91], ⟨149, true, (136333/1000000)⟩⟩, ⟨.polynomial 109, [122, 14, 36, 51, 53], ⟨256, true, (34959/250000)⟩⟩, ⟨.polynomial 77, [27, 121, 128, 25, 106], ⟨568, true, (6099/40000)⟩⟩, ⟨.polynomial 104, [129, 22, 57, 122, 107], ⟨689, true, (40261/250000)⟩⟩, ⟨.polynomial 78, [129, 10, 22, 33, 13, 60, 106], ⟨249, true, (23283/62500)⟩⟩, ⟨.polynomial 110, [69, 11, 123, 31, 68, 134, 110], ⟨679, true, (30949/250000)⟩⟩]
def state69 : List Endpoint := [⟨679, true, (30949/250000)⟩, ⟨249, true, (23283/62500)⟩, ⟨689, true, (40261/250000)⟩, ⟨568, true, (6099/40000)⟩, ⟨256, true, (34959/250000)⟩, ⟨149, true, (136333/1000000)⟩, ⟨127, true, (1949/12500)⟩, ⟨18, true, (27437/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨679, true, (30949/250000)⟩, ⟨249, true, (23283/62500)⟩, ⟨689, true, (40261/250000)⟩, ⟨568, true, (6099/40000)⟩, ⟨256, true, (34959/250000)⟩, ⟨149, true, (136333/1000000)⟩, ⟨127, true, (1949/12500)⟩, ⟨18, true, (27437/125000)⟩, ⟨16, true, (145347/1000000)⟩, ⟨589, true, (44427/250000)⟩, ⟨569, true, (219/1250)⟩, ⟨259, true, (49299/250000)⟩, ⟨59, true, (136451/1000000)⟩, ⟨245, true, (24887/125000)⟩, ⟨489, true, (33959/200000)⟩, ⟨189, true, (13559/31250)⟩, ⟨169, true, (178741/500000)⟩, ⟨158, true, (245859/500000)⟩, ⟨148, true, (422657/1000000)⟩, ⟨389, true, (173421/500000)⟩, ⟨378, true, (148033/500000)⟩, ⟨349, true, (215111/500000)⟩, ⟨289, true, (125317/250000)⟩, ⟨278, true, (173757/500000)⟩, ⟨129, true, (190287/500000)⟩, ⟨128, true, (109609/200000)⟩, ⟨58, true, (277463/500000)⟩, ⟨56, true, (27909/62500)⟩, ⟨39, true, (506821/1000000)⟩, ⟨28, true, (8787/25000)⟩, ⟨37, true, (119301/500000)⟩, ⟨27, true, (7187/40000)⟩, ⟨579, true, (104747/1000000)⟩, ⟨26, true, (4137/25000)⟩, ⟨478, true, (236657/1000000)⟩, ⟨467, true, (91271/500000)⟩, ⟨367, true, (12697/125000)⟩, ⟨347, true, (97239/250000)⟩, ⟨69, true, (76819/200000)⟩, ⟨469, true, (122111/500000)⟩, ⟨146, true, (3813/10000)⟩, ⟨578, true, (279633/1000000)⟩, ⟨167, true, (103197/1000000)⟩, ⟨179, true, (65863/500000)⟩, ⟨45, true, (68989/200000)⟩, ⟨38, true, (15903/50000)⟩, ⟨34, true, (210079/500000)⟩, ⟨379, true, (170349/1000000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 33, 34, 37, 38, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 54, 57, 62, 64, 65, 67, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 12, [23, 12, 22, 94, 83, 26, 70], ⟨789, true, (211079/1000000)⟩⟩, ⟨.polynomial 80, [38, 13, 48, 45, 22, 95, 68], ⟨479, true, (43323/250000)⟩⟩, ⟨.polynomial 83, [74, 97, 7, 96, 77, 95, 52], ⟨79, true, (97963/1000000)⟩⟩, ⟨.polynomial 84, [81, 32, 41, 91, 31, 87, 61], ⟨36, true, (66261/500000)⟩⟩, ⟨.polynomial 17, [48, 87, 98, 5, 99, 15, 72], ⟨457, true, (160307/1000000)⟩⟩, ⟨.polynomial 86, [57, 88, 98, 16, 99, 29, 73], ⟨157, true, (119493/1000000)⟩⟩, ⟨.polynomial 106, [31, 84, 21, 95, 30, 85, 64], ⟨136, true, (72667/500000)⟩⟩, ⟨.polynomial 88, [104, 80, 14, 93, 36, 47, 67], ⟨46, true, (3056/15625)⟩⟩]
def state70 : List Endpoint := [⟨46, true, (3056/15625)⟩, ⟨136, true, (72667/500000)⟩, ⟨157, true, (119493/1000000)⟩, ⟨457, true, (160307/1000000)⟩, ⟨36, true, (66261/500000)⟩, ⟨79, true, (97963/1000000)⟩, ⟨479, true, (43323/250000)⟩, ⟨789, true, (211079/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 111, [53, 51, 27, 101, 36, 79, 71], ⟨137, true, (70121/500000)⟩⟩, ⟨.polynomial 89, [41, 34, 92, 26, 20, 80, 62], ⟨257, true, (3521/20000)⟩⟩, ⟨.polynomial 90, [100, 52, 97, 46, 61, 45, 67], ⟨267, true, (15341/100000)⟩⟩, ⟨.polynomial 26, [101, 27, 98, 89, 62, 50, 68], ⟨269, true, (62203/250000)⟩⟩, ⟨.polynomial 27, [58, 83, 108, 32, 61, 46, 69], ⟨78, true, (18289/100000)⟩⟩, ⟨.polynomial 28, [103, 56, 95, 96, 64, 11, 74], ⟨379, true, (42721/250000)⟩⟩, ⟨.polynomial 32, [45, 11, 97], ⟨29, true, (185319/500000)⟩⟩, ⟨.polynomial 92, [11, 7, 96], ⟨34, true, (210553/500000)⟩⟩]
def state71 : List Endpoint := [⟨34, true, (210553/500000)⟩, ⟨29, true, (185319/500000)⟩, ⟨379, true, (42721/250000)⟩, ⟨78, true, (18289/100000)⟩, ⟨269, true, (62203/250000)⟩, ⟨267, true, (15341/100000)⟩, ⟨257, true, (3521/20000)⟩, ⟨137, true, (70121/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 93, [12, 107, 95], ⟨38, true, (159261/500000)⟩⟩, ⟨.polynomial 94, [47, 14, 3], ⟨39, true, (507449/1000000)⟩⟩, ⟨.polynomial 33, [113, 112, 13], ⟨45, true, (346307/1000000)⟩⟩, ⟨.polynomial 34, [114, 16, 17], ⟨49, true, (72851/200000)⟩⟩, ⟨.polynomial 35, [114, 7, 61], ⟨58, true, (555523/1000000)⟩⟩, ⟨.polynomial 36, [8, 18, 20], ⟨89, true, (122983/250000)⟩⟩, ⟨.polynomial 37, [26, 106, 25], ⟨258, true, (385311/1000000)⟩⟩, ⟨.polynomial 38, [29, 106, 66], ⟨129, true, (190323/500000)⟩⟩]
def state72 : List Endpoint := [⟨129, true, (190323/500000)⟩, ⟨258, true, (385311/1000000)⟩, ⟨89, true, (122983/250000)⟩, ⟨58, true, (555523/1000000)⟩, ⟨49, true, (72851/200000)⟩, ⟨45, true, (346307/1000000)⟩, ⟨39, true, (507449/1000000)⟩, ⟨38, true, (159261/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨129, true, (190323/500000)⟩, ⟨258, true, (385311/1000000)⟩, ⟨89, true, (122983/250000)⟩, ⟨58, true, (555523/1000000)⟩, ⟨49, true, (72851/200000)⟩, ⟨45, true, (346307/1000000)⟩, ⟨39, true, (507449/1000000)⟩, ⟨38, true, (159261/500000)⟩, ⟨34, true, (210553/500000)⟩, ⟨29, true, (185319/500000)⟩, ⟨379, true, (42721/250000)⟩, ⟨78, true, (18289/100000)⟩, ⟨269, true, (62203/250000)⟩, ⟨267, true, (15341/100000)⟩, ⟨257, true, (3521/20000)⟩, ⟨137, true, (70121/500000)⟩, ⟨136, true, (72667/500000)⟩, ⟨157, true, (119493/1000000)⟩, ⟨457, true, (160307/1000000)⟩, ⟨36, true, (66261/500000)⟩, ⟨79, true, (97963/1000000)⟩, ⟨789, true, (211079/1000000)⟩, ⟨679, true, (30949/250000)⟩, ⟨689, true, (40261/250000)⟩, ⟨256, true, (34959/250000)⟩, ⟨149, true, (136333/1000000)⟩, ⟨127, true, (1949/12500)⟩, ⟨16, true, (145347/1000000)⟩, ⟨589, true, (44427/250000)⟩, ⟨569, true, (219/1250)⟩, ⟨245, true, (24887/125000)⟩, ⟨489, true, (33959/200000)⟩, ⟨148, true, (422657/1000000)⟩, ⟨349, true, (215111/500000)⟩, ⟨128, true, (109609/200000)⟩, ⟨56, true, (27909/62500)⟩, ⟨28, true, (8787/25000)⟩, ⟨27, true, (7187/40000)⟩, ⟨26, true, (4137/25000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 32, 33, 34, 37, 38, 42, 45, 49, 51, 53, 55, 57, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 39, [75, 12, 23], ⟨289, true, (62857/125000)⟩⟩, ⟨.polynomial 107, [49, 73, 17], ⟨146, false, (318679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [63, 16, 87, 39, 85, 2, 65], ⟨179, true, (131769/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 78, 85, 41, 8, 33, 70], ⟨456, true, (151429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [64, 79, 86, 42, 7, 5], ⟨568, true, (76477/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [65, 80, 87, 43, 89, 31, 67], ⟨167, true, (103229/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [66, 81, 88, 44, 8, 5], ⟨689, true, (80863/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [66, 81, 27, 44, 42, 31, 36], ⟨567, true, (51391/250000)⟩⟩]
def state73 : List Endpoint := [⟨567, true, (51391/250000)⟩, ⟨689, true, (80863/500000)⟩, ⟨167, true, (103229/1000000)⟩, ⟨568, true, (76477/500000)⟩, ⟨456, true, (151429/1000000)⟩, ⟨179, true, (131769/1000000)⟩, ⟨146, false, (318679/500000)⟩, ⟨289, true, (62857/125000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [67, 82, 28, 45, 11, 9, 36], ⟨578, true, (282251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 79, 91, 28, 96, 82, 41], ⟨146, true, (190851/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [67, 80, 92, 29, 14, 43, 41], ⟨469, true, (122591/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [67, 29, 96, 97, 93, 75, 6], ⟨678, true, (10169/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [65, 84, 89, 92, 21, 18, 16], ⟨69, true, (385489/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [63, 10, 87, 39, 94, 86, 46], ⟨347, true, (194773/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [64, 11, 88, 40, 94, 30, 83], ⟨367, true, (101653/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [65, 12, 89, 41, 92, 5, 4], ⟨467, true, (11433/62500)⟩⟩]
def state74 : List Endpoint := [⟨467, true, (11433/62500)⟩, ⟨367, true, (101653/1000000)⟩, ⟨347, true, (194773/500000)⟩, ⟨69, true, (385489/1000000)⟩, ⟨678, true, (10169/100000)⟩, ⟨469, true, (122591/500000)⟩, ⟨146, true, (190851/500000)⟩, ⟨578, true, (282251/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [66, 13, 90, 42, 92, 48, 47], ⟨478, true, (237193/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [63, 10, 86, 87, 106, 53, 26], ⟨26, true, (165559/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [64, 11, 87, 88, 60, 52, 18], ⟨126, true, (32917/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 13, 3, 84, 85, 82, 48], ⟨579, true, (52497/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 82, 11, 37, 55, 47, 102], ⟨67, true, (37699/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [65, 42, 18, 83, 109, 57, 30], ⟨27, true, (89891/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [66, 43, 19, 84, 62, 29, 28], ⟨37, true, (238851/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [67, 44, 20, 85, 57, 23], ⟨127, true, (38991/250000)⟩⟩]
def state75 : List Endpoint := [⟨127, true, (38991/250000)⟩, ⟨37, true, (238851/1000000)⟩, ⟨27, true, (89891/500000)⟩, ⟨67, true, (37699/250000)⟩, ⟨579, true, (52497/500000)⟩, ⟨126, true, (32917/100000)⟩, ⟨26, true, (165559/1000000)⟩, ⟨478, true, (237193/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 49, [2, 109, 38], ⟨25, true, (7013/15625)⟩⟩, ⟨.polynomial 50, [7, 107, 100], ⟨28, true, (351559/1000000)⟩⟩, ⟨.polynomial 99, [3, 46, 36], ⟨39, true, (253849/500000)⟩⟩, ⟨.polynomial 53, [112, 6, 19], ⟨56, true, (5617/12500)⟩⟩, ⟨.polynomial 54, [113, 39, 19], ⟨58, true, (558141/1000000)⟩⟩, ⟨.polynomial 100, [43, 5, 46], ⟨125, true, (451507/1000000)⟩⟩, ⟨.polynomial 56, [54, 105, 25], ⟨258, true, (38579/100000)⟩⟩, ⟨.polynomial 57, [12, 106, 70], ⟨128, true, (137029/250000)⟩⟩]
def state76 : List Endpoint := [⟨128, true, (137029/250000)⟩, ⟨258, true, (38579/100000)⟩, ⟨125, true, (451507/1000000)⟩, ⟨58, true, (558141/1000000)⟩, ⟨56, true, (5617/12500)⟩, ⟨39, true, (253849/500000)⟩, ⟨28, true, (351559/1000000)⟩, ⟨25, true, (7013/15625)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 58, [8, 106, 29], ⟨129, true, (380733/1000000)⟩⟩, ⟨.polynomial 59, [46, 108, 21], ⟨278, true, (3481/10000)⟩⟩, ⟨.polynomial 60, [109, 46, 27], ⟨289, true, (251769/500000)⟩⟩, ⟨.polynomial 61, [107, 104, 24], ⟨349, true, (215591/500000)⟩⟩, ⟨.polynomial 63, [51, 46, 33], ⟨139, true, (88579/200000)⟩⟩, ⟨.polynomial 64, [22, 107, 25], ⟨378, true, (296343/1000000)⟩⟩, ⟨.polynomial 108, [108, 107, 31], ⟨389, true, (173863/500000)⟩⟩, ⟨.polynomial 65, [104, 22, 101], ⟨148, true, (423193/1000000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (423193/1000000)⟩, ⟨389, true, (173863/500000)⟩, ⟨378, true, (296343/1000000)⟩, ⟨139, true, (88579/200000)⟩, ⟨349, true, (215591/500000)⟩, ⟨289, true, (251769/500000)⟩, ⟨278, true, (3481/10000)⟩, ⟨129, true, (380733/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨148, true, (423193/1000000)⟩, ⟨389, true, (173863/500000)⟩, ⟨378, true, (296343/1000000)⟩, ⟨139, true, (88579/200000)⟩, ⟨349, true, (215591/500000)⟩, ⟨289, true, (251769/500000)⟩, ⟨278, true, (3481/10000)⟩, ⟨129, true, (380733/1000000)⟩, ⟨128, true, (137029/250000)⟩, ⟨258, true, (38579/100000)⟩, ⟨125, true, (451507/1000000)⟩, ⟨58, true, (558141/1000000)⟩, ⟨56, true, (5617/12500)⟩, ⟨39, true, (253849/500000)⟩, ⟨28, true, (351559/1000000)⟩, ⟨25, true, (7013/15625)⟩, ⟨37, true, (238851/1000000)⟩, ⟨27, true, (89891/500000)⟩, ⟨579, true, (52497/500000)⟩, ⟨126, true, (32917/100000)⟩, ⟨26, true, (165559/1000000)⟩, ⟨478, true, (237193/1000000)⟩, ⟨467, true, (11433/62500)⟩, ⟨367, true, (101653/1000000)⟩, ⟨347, true, (194773/500000)⟩, ⟨69, true, (385489/1000000)⟩, ⟨469, true, (122591/500000)⟩, ⟨146, true, (190851/500000)⟩, ⟨578, true, (282251/1000000)⟩, ⟨567, true, (51391/250000)⟩, ⟨167, true, (103229/1000000)⟩, ⟨456, true, (151429/1000000)⟩, ⟨179, true, (131769/1000000)⟩, ⟨146, false, (318679/500000)⟩, ⟨89, true, (122983/250000)⟩, ⟨45, true, (346307/1000000)⟩, ⟨38, true, (159261/500000)⟩, ⟨34, true, (210553/500000)⟩, ⟨379, true, (42721/250000)⟩, ⟨269, true, (62203/250000)⟩, ⟨267, true, (15341/100000)⟩, ⟨157, true, (119493/1000000)⟩, ⟨789, true, (211079/1000000)⟩, ⟨679, true, (30949/250000)⟩, ⟨149, true, (136333/1000000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨128, false, (162854673/195312500)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 37, 38, 42, 45, 47, 48, 50, 52, 53, 57, 61, 62, 65, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 66, [41, 29, 30], ⟨156, true, (214143/500000)⟩⟩, ⟨.polynomial 67, [42, 29, 69], ⟨158, true, (61843/125000)⟩⟩, ⟨.polynomial 68, [32, 34, 45], ⟨169, true, (179397/500000)⟩⟩, ⟨.polynomial 101, [71, 35, 45], ⟨189, true, (54481/125000)⟩⟩, ⟨.polynomial 70, [91, 7, 52, 8, 58], ⟨239, true, (55697/200000)⟩⟩, ⟨.polynomial 71, [78, 49, 77, 5, 52], ⟨489, true, (42513/250000)⟩⟩, ⟨.polynomial 102, [21, 79, 41, 15, 67], ⟨245, true, (200959/1000000)⟩⟩, ⟨.polynomial 72, [42, 76, 56, 79, 54], ⟨59, true, (27373/200000)⟩⟩]
def state78 : List Endpoint := [⟨59, true, (27373/200000)⟩, ⟨245, true, (200959/1000000)⟩, ⟨489, true, (42513/250000)⟩, ⟨239, true, (55697/200000)⟩, ⟨189, true, (54481/125000)⟩, ⟨169, true, (179397/500000)⟩, ⟨158, true, (61843/125000)⟩, ⟨156, true, (214143/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 6, [1, 77, 18, 80, 55], ⟨259, true, (99149/500000)⟩⟩, ⟨.polynomial 73, [40, 78, 81, 8, 56], ⟨569, true, (176187/1000000)⟩⟩, ⟨.polynomial 74, [83, 79, 82, 8, 57], ⟨589, true, (44657/250000)⟩⟩, ⟨.polynomial 103, [105, 38, 104, 30, 69], ⟨16, true, (36353/250000)⟩⟩, ⟨.polynomial 75, [106, 12, 105, 20, 70], ⟨18, true, (27447/125000)⟩⟩, ⟨.polynomial 76, [21, 45, 20, 81, 63], ⟨127, true, (155989/1000000)⟩⟩, ⟨.polynomial 10, [93, 83, 17, 88, 67], ⟨149, true, (136489/1000000)⟩⟩, ⟨.polynomial 109, [98, 14, 34, 46, 48], ⟨256, true, (1407/10000)⟩⟩]
def state79 : List Endpoint := [⟨256, true, (1407/10000)⟩, ⟨149, true, (136489/1000000)⟩, ⟨127, true, (155989/1000000)⟩, ⟨18, true, (27447/125000)⟩, ⟨16, true, (36353/250000)⟩, ⟨589, true, (44657/250000)⟩, ⟨569, true, (176187/1000000)⟩, ⟨259, true, (99149/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 77, [27, 97, 104, 25, 82], ⟨568, true, (76729/500000)⟩⟩, ⟨.polynomial 104, [105, 22, 51, 98, 83], ⟨689, true, (40459/250000)⟩⟩, ⟨.polynomial 78, [105, 10, 22, 33, 13, 53, 82], ⟨249, true, (74901/200000)⟩⟩, ⟨.polynomial 110, [59, 11, 99, 31, 58, 110, 86], ⟨679, true, (124531/1000000)⟩⟩, ⟨.polynomial 12, [26, 12, 25, 111, 100, 31, 87], ⟨789, true, (212143/1000000)⟩⟩, ⟨.polynomial 80, [45, 13, 59, 56, 25, 112, 85], ⟨479, true, (87073/500000)⟩⟩, ⟨.polynomial 83, [91, 114, 7, 113, 94, 112, 69], ⟨79, true, (98011/1000000)⟩⟩, ⟨.polynomial 84, [98, 37, 48, 108, 36, 104, 78], ⟨36, true, (132773/1000000)⟩⟩]
def state80 : List Endpoint := [⟨36, true, (132773/1000000)⟩, ⟨79, true, (98011/1000000)⟩, ⟨479, true, (87073/500000)⟩, ⟨789, true, (212143/1000000)⟩, ⟨679, true, (124531/1000000)⟩, ⟨249, true, (74901/200000)⟩, ⟨689, true, (40459/250000)⟩, ⟨568, true, (76729/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 17, [59, 104, 115, 5, 116, 15, 89], ⟨457, true, (32217/200000)⟩⟩, ⟨.polynomial 86, [74, 105, 115, 16, 116, 32, 90], ⟨157, true, (59857/500000)⟩⟩, ⟨.polynomial 106, [34, 101, 22, 112, 33, 102, 81], ⟨136, true, (4549/31250)⟩⟩, ⟨.polynomial 88, [121, 97, 14, 110, 41, 54, 84], ⟨46, true, (195799/1000000)⟩⟩, ⟨.polynomial 111, [64, 60, 29, 118, 41, 96, 88], ⟨137, true, (140517/1000000)⟩⟩, ⟨.polynomial 89, [47, 37, 109, 27, 20, 97, 79], ⟨257, true, (88407/500000)⟩⟩, ⟨.polynomial 90, [117, 60, 114, 53, 78, 52, 84], ⟨267, true, (153591/1000000)⟩⟩, ⟨.polynomial 26, [118, 28, 115, 106, 79, 57, 85], ⟨269, true, (3899/15625)⟩⟩]
def state81 : List Endpoint := [⟨269, true, (3899/15625)⟩, ⟨267, true, (153591/1000000)⟩, ⟨257, true, (88407/500000)⟩, ⟨137, true, (140517/1000000)⟩, ⟨46, true, (195799/1000000)⟩, ⟨136, true, (4549/31250)⟩, ⟨157, true, (59857/500000)⟩, ⟨457, true, (32217/200000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨269, true, (3899/15625)⟩, ⟨267, true, (153591/1000000)⟩, ⟨257, true, (88407/500000)⟩, ⟨137, true, (140517/1000000)⟩, ⟨46, true, (195799/1000000)⟩, ⟨136, true, (4549/31250)⟩, ⟨157, true, (59857/500000)⟩, ⟨457, true, (32217/200000)⟩, ⟨36, true, (132773/1000000)⟩, ⟨79, true, (98011/1000000)⟩, ⟨479, true, (87073/500000)⟩, ⟨789, true, (212143/1000000)⟩, ⟨679, true, (124531/1000000)⟩, ⟨689, true, (40459/250000)⟩, ⟨568, true, (76729/500000)⟩, ⟨256, true, (1407/10000)⟩, ⟨149, true, (136489/1000000)⟩, ⟨127, true, (155989/1000000)⟩, ⟨16, true, (36353/250000)⟩, ⟨589, true, (44657/250000)⟩, ⟨569, true, (176187/1000000)⟩, ⟨245, true, (200959/1000000)⟩, ⟨489, true, (42513/250000)⟩, ⟨148, true, (423193/1000000)⟩, ⟨378, true, (296343/1000000)⟩, ⟨349, true, (215591/500000)⟩, ⟨128, true, (137029/250000)⟩, ⟨56, true, (5617/12500)⟩, ⟨28, true, (351559/1000000)⟩, ⟨37, true, (238851/1000000)⟩, ⟨27, true, (89891/500000)⟩, ⟨26, true, (165559/1000000)⟩, ⟨478, true, (237193/1000000)⟩, ⟨578, true, (282251/1000000)⟩, ⟨179, true, (131769/1000000)⟩, ⟨34, true, (210553/500000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (51532904827/62500000000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 32, 34, 36, 40, 44, 46, 48, 49, 52, 53, 60, 64, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 27, [35, 58, 83, 24, 37, 32, 45], ⟨78, true, (183179/1000000)⟩⟩, ⟨.polynomial 28, [78, 35, 70, 71, 40, 11, 49], ⟨379, true, (17117/100000)⟩⟩, ⟨.polynomial 32, [32, 11, 72], ⟨29, true, (370793/1000000)⟩⟩, ⟨.polynomial 92, [11, 7, 71], ⟨34, true, (105393/250000)⟩⟩, ⟨.polynomial 93, [12, 82, 70], ⟨38, true, (318773/1000000)⟩⟩, ⟨.polynomial 94, [34, 14, 3], ⟨39, true, (7938/15625)⟩⟩, ⟨.polynomial 33, [88, 87, 13], ⟨45, true, (69417/200000)⟩⟩, ⟨.polynomial 34, [89, 16, 17], ⟨49, true, (365157/1000000)⟩⟩]
def state82 : List Endpoint := [⟨49, true, (365157/1000000)⟩, ⟨45, true, (69417/200000)⟩, ⟨39, true, (7938/15625)⟩, ⟨38, true, (318773/1000000)⟩, ⟨34, true, (105393/250000)⟩, ⟨29, true, (370793/1000000)⟩, ⟨379, true, (17117/100000)⟩, ⟨78, true, (183179/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 35, [89, 7, 41], ⟨58, true, (55843/100000)⟩⟩, ⟨.polynomial 36, [8, 18, 20], ⟨89, true, (493333/1000000)⟩⟩, ⟨.polynomial 37, [25, 81, 24], ⟨258, true, (193579/500000)⟩⟩, ⟨.polynomial 38, [28, 81, 45], ⟨129, true, (190379/500000)⟩⟩, ⟨.polynomial 39, [83, 12, 25], ⟨289, true, (126093/250000)⟩⟩, ⟨.polynomial 107, [58, 81, 18], ⟨146, false, (159281/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [71, 16, 95, 44, 93, 2, 73], ⟨179, true, (16473/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 86, 93, 46, 8, 36, 78], ⟨456, true, (75929/500000)⟩⟩]
def state83 : List Endpoint := [⟨456, true, (75929/500000)⟩, ⟨179, true, (16473/125000)⟩, ⟨146, false, (159281/250000)⟩, ⟨289, true, (126093/250000)⟩, ⟨129, true, (190379/500000)⟩, ⟨258, true, (193579/500000)⟩, ⟨89, true, (493333/1000000)⟩, ⟨58, true, (55843/100000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [72, 87, 94, 47, 7, 5], ⟨568, true, (153727/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [73, 88, 95, 48, 97, 34, 75], ⟨167, true, (2581/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [74, 89, 96, 49, 8, 5], ⟨689, true, (811/5000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [74, 89, 28, 49, 46, 34, 39], ⟨567, true, (206819/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [75, 90, 29, 50, 11, 9, 39], ⟨578, true, (283709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 87, 99, 29, 104, 90, 44], ⟨146, true, (381893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [75, 88, 100, 30, 14, 47, 44], ⟨469, true, (245663/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [75, 30, 104, 105, 101, 83, 6], ⟨678, true, (50901/500000)⟩⟩]
def state84 : List Endpoint := [⟨678, true, (50901/500000)⟩, ⟨469, true, (245663/1000000)⟩, ⟨146, true, (381893/1000000)⟩, ⟨578, true, (283709/1000000)⟩, ⟨567, true, (206819/1000000)⟩, ⟨689, true, (811/5000)⟩, ⟨167, true, (2581/25000)⟩, ⟨568, true, (153727/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [73, 92, 97, 100, 21, 18, 16], ⟨69, true, (386239/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [72, 10, 95, 42, 102, 94, 50], ⟨347, true, (389831/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [73, 11, 96, 43, 102, 31, 91], ⟨367, true, (25423/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [74, 12, 97, 44, 100, 5, 4], ⟨467, true, (183111/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [75, 13, 98, 45, 100, 51, 50], ⟨478, true, (118719/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [72, 10, 94, 95, 114, 57, 26], ⟨26, true, (165591/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [73, 11, 95, 96, 69, 56, 18], ⟨126, true, (164597/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [17, 13, 3, 92, 93, 90, 51], ⟨579, true, (52571/500000)⟩⟩]
def state85 : List Endpoint := [⟨579, true, (52571/500000)⟩, ⟨126, true, (164597/500000)⟩, ⟨26, true, (165591/1000000)⟩, ⟨478, true, (118719/500000)⟩, ⟨467, true, (183111/1000000)⟩, ⟨367, true, (25423/250000)⟩, ⟨347, true, (389831/1000000)⟩, ⟨69, true, (386239/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 90, 11, 38, 59, 50, 110], ⟨67, true, (37807/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [74, 44, 18, 91, 117, 61, 30], ⟨27, true, (11239/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [75, 45, 19, 92, 71, 29, 28], ⟨37, true, (238981/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [76, 46, 20, 93, 61, 23], ⟨127, true, (39001/250000)⟩⟩, ⟨.polynomial 49, [2, 117, 38], ⟨25, true, (224819/500000)⟩⟩, ⟨.polynomial 50, [7, 115, 108], ⟨28, true, (351591/1000000)⟩⟩, ⟨.polynomial 99, [3, 47, 36], ⟨39, true, (254081/500000)⟩⟩, ⟨.polynomial 53, [120, 6, 19], ⟨56, true, (451047/1000000)⟩⟩]
def state86 : List Endpoint := [⟨56, true, (451047/1000000)⟩, ⟨39, true, (254081/500000)⟩, ⟨28, true, (351591/1000000)⟩, ⟨25, true, (224819/500000)⟩, ⟨127, true, (39001/250000)⟩, ⟨37, true, (238981/1000000)⟩, ⟨27, true, (11239/62500)⟩, ⟨67, true, (37807/250000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨56, true, (451047/1000000)⟩, ⟨39, true, (254081/500000)⟩, ⟨28, true, (351591/1000000)⟩, ⟨25, true, (224819/500000)⟩, ⟨127, true, (39001/250000)⟩, ⟨37, true, (238981/1000000)⟩, ⟨27, true, (11239/62500)⟩, ⟨579, true, (52571/500000)⟩, ⟨126, true, (164597/500000)⟩, ⟨26, true, (165591/1000000)⟩, ⟨478, true, (118719/500000)⟩, ⟨467, true, (183111/1000000)⟩, ⟨367, true, (25423/250000)⟩, ⟨347, true, (389831/1000000)⟩, ⟨69, true, (386239/1000000)⟩, ⟨678, true, (50901/500000)⟩, ⟨469, true, (245663/1000000)⟩, ⟨578, true, (283709/1000000)⟩, ⟨567, true, (206819/1000000)⟩, ⟨689, true, (811/5000)⟩, ⟨167, true, (2581/25000)⟩, ⟨568, true, (153727/1000000)⟩, ⟨456, true, (75929/500000)⟩, ⟨179, true, (16473/125000)⟩, ⟨146, false, (159281/250000)⟩, ⟨89, true, (493333/1000000)⟩, ⟨45, true, (69417/200000)⟩, ⟨38, true, (318773/1000000)⟩, ⟨34, true, (105393/250000)⟩, ⟨379, true, (17117/100000)⟩, ⟨78, true, (183179/1000000)⟩, ⟨269, true, (3899/15625)⟩, ⟨267, true, (153591/1000000)⟩, ⟨257, true, (88407/500000)⟩, ⟨137, true, (140517/1000000)⟩, ⟨157, true, (59857/500000)⟩, ⟨789, true, (212143/1000000)⟩, ⟨679, true, (124531/1000000)⟩, ⟨256, true, (1407/10000)⟩, ⟨149, true, (136489/1000000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨35, false, (219059/250000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 30, 33, 35, 36, 38, 39, 40, 41, 42, 43, 46, 51, 52, 55, 56, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 54, [84, 30, 17], ⟨58, true, (34993/62500)⟩⟩, ⟨.polynomial 100, [34, 5, 36], ⟨125, true, (113133/250000)⟩⟩, ⟨.polynomial 56, [40, 76, 23], ⟨258, true, (387427/1000000)⟩⟩, ⟨.polynomial 57, [11, 77, 43], ⟨128, true, (27407/50000)⟩⟩, ⟨.polynomial 58, [8, 77, 27], ⟨129, true, (95197/250000)⟩⟩, ⟨.polynomial 59, [37, 79, 20], ⟨278, true, (348393/1000000)⟩⟩, ⟨.polynomial 60, [80, 37, 25], ⟨289, true, (15773/31250)⟩⟩, ⟨.polynomial 61, [78, 75, 23], ⟨349, true, (431663/1000000)⟩⟩]
def state87 : List Endpoint := [⟨349, true, (431663/1000000)⟩, ⟨289, true, (15773/31250)⟩, ⟨278, true, (348393/1000000)⟩, ⟨129, true, (95197/250000)⟩, ⟨128, true, (27407/50000)⟩, ⟨258, true, (387427/1000000)⟩, ⟨125, true, (113133/250000)⟩, ⟨58, true, (34993/62500)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 63, [42, 37, 31], ⟨139, true, (443471/1000000)⟩⟩, ⟨.polynomial 64, [21, 78, 24], ⟨378, true, (148247/500000)⟩⟩, ⟨.polynomial 108, [79, 78, 29], ⟨389, true, (1741/5000)⟩⟩, ⟨.polynomial 65, [75, 21, 72], ⟨148, true, (211719/500000)⟩⟩, ⟨.polynomial 66, [47, 30, 32], ⟨156, true, (429773/1000000)⟩⟩, ⟨.polynomial 67, [48, 30, 74], ⟨158, true, (496423/1000000)⟩⟩, ⟨.polynomial 68, [34, 37, 51], ⟨169, true, (71911/200000)⟩⟩, ⟨.polynomial 101, [76, 38, 51], ⟨189, true, (436927/1000000)⟩⟩]
def state88 : List Endpoint := [⟨189, true, (436927/1000000)⟩, ⟨169, true, (71911/200000)⟩, ⟨158, true, (496423/1000000)⟩, ⟨156, true, (429773/1000000)⟩, ⟨148, true, (211719/500000)⟩, ⟨389, true, (1741/5000)⟩, ⟨378, true, (148247/500000)⟩, ⟨139, true, (443471/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 70, [96, 7, 59, 8, 64], ⟨239, true, (139411/500000)⟩⟩, ⟨.polynomial 71, [83, 56, 82, 5, 59], ⟨489, true, (170173/1000000)⟩⟩, ⟨.polynomial 102, [21, 84, 44, 15, 72], ⟨245, true, (5051/25000)⟩⟩, ⟨.polynomial 72, [45, 81, 63, 84, 61], ⟨59, true, (137101/1000000)⟩⟩, ⟨.polynomial 6, [1, 82, 18, 85, 62], ⟨259, true, (99469/500000)⟩⟩, ⟨.polynomial 73, [43, 83, 86, 8, 63], ⟨569, true, (17677/100000)⟩⟩, ⟨.polynomial 74, [88, 84, 87, 8, 64], ⟨589, true, (89569/500000)⟩⟩, ⟨.polynomial 76, [19, 46, 18, 84, 68], ⟨127, true, (156013/1000000)⟩⟩]
def state89 : List Endpoint := [⟨127, true, (156013/1000000)⟩, ⟨589, true, (89569/500000)⟩, ⟨569, true, (17677/100000)⟩, ⟨259, true, (99469/500000)⟩, ⟨59, true, (137101/1000000)⟩, ⟨245, true, (5051/25000)⟩, ⟨489, true, (170173/1000000)⟩, ⟨239, true, (139411/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 10, [96, 86, 15, 91, 71], ⟨149, true, (136571/1000000)⟩⟩, ⟨.polynomial 109, [101, 12, 33, 47, 49], ⟨256, true, (35299/250000)⟩⟩, ⟨.polynomial 77, [25, 100, 107, 23, 85], ⟨568, true, (19251/125000)⟩⟩, ⟨.polynomial 104, [108, 20, 52, 101, 86], ⟨689, true, (162259/1000000)⟩⟩, ⟨.polynomial 78, [108, 8, 20, 31, 11, 54, 85], ⟨249, true, (93901/250000)⟩⟩, ⟨.polynomial 110, [61, 9, 102, 29, 60, 113, 89], ⟨679, true, (7809/62500)⟩⟩, ⟨.polynomial 12, [24, 10, 23, 114, 103, 29, 90], ⟨789, true, (212717/1000000)⟩⟩, ⟨.polynomial 80, [44, 11, 60, 57, 23, 115, 88], ⟨479, true, (43653/250000)⟩⟩]
def state90 : List Endpoint := [⟨479, true, (43653/250000)⟩, ⟨789, true, (212717/1000000)⟩, ⟨679, true, (7809/62500)⟩, ⟨249, true, (93901/250000)⟩, ⟨689, true, (162259/1000000)⟩, ⟨568, true, (19251/125000)⟩, ⟨256, true, (35299/250000)⟩, ⟨149, true, (136571/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨479, true, (43653/250000)⟩, ⟨789, true, (212717/1000000)⟩, ⟨679, true, (7809/62500)⟩, ⟨249, true, (93901/250000)⟩, ⟨689, true, (162259/1000000)⟩, ⟨568, true, (19251/125000)⟩, ⟨256, true, (35299/250000)⟩, ⟨149, true, (136571/1000000)⟩, ⟨127, true, (156013/1000000)⟩, ⟨589, true, (89569/500000)⟩, ⟨569, true, (17677/100000)⟩, ⟨259, true, (99469/500000)⟩, ⟨489, true, (170173/1000000)⟩, ⟨189, true, (436927/1000000)⟩, ⟨169, true, (71911/200000)⟩, ⟨158, true, (496423/1000000)⟩, ⟨148, true, (211719/500000)⟩, ⟨389, true, (1741/5000)⟩, ⟨378, true, (148247/500000)⟩, ⟨349, true, (431663/1000000)⟩, ⟨129, true, (95197/250000)⟩, ⟨128, true, (27407/50000)⟩, ⟨39, true, (254081/500000)⟩, ⟨28, true, (351591/1000000)⟩, ⟨37, true, (238981/1000000)⟩, ⟨27, true, (11239/62500)⟩, ⟨579, true, (52571/500000)⟩, ⟨26, true, (165591/1000000)⟩, ⟨478, true, (118719/500000)⟩, ⟨467, true, (183111/1000000)⟩, ⟨367, true, (25423/250000)⟩, ⟨69, true, (386239/1000000)⟩, ⟨469, true, (245663/1000000)⟩, ⟨578, true, (283709/1000000)⟩, ⟨167, true, (2581/25000)⟩, ⟨179, true, (16473/125000)⟩, ⟨45, true, (69417/200000)⟩, ⟨38, true, (318773/1000000)⟩, ⟨34, true, (105393/250000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨124, false, (218923/250000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨89, false, (23783183117/27500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨45, false, (320787649/500000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨29, false, (5836948777819/11000000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 17, 18, 20, 21, 22, 24, 27, 28, 33, 34, 37, 38, 39, 41, 42, 43, 44, 46, 48, 49, 52, 55, 58, 59, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 112, [73, 31, 12, 27, 3, 79, 48], ⟨46, true, (195981/1000000)⟩⟩, ⟨.polynomial 83, [61, 84, 8, 83, 64, 82, 42], ⟨79, true, (24509/250000)⟩⟩, ⟨.polynomial 84, [68, 25, 33, 78, 24, 74, 50], ⟨36, true, (66453/500000)⟩⟩, ⟨.polynomial 17, [39, 74, 85, 6, 86, 14, 59], ⟨457, true, (80763/500000)⟩⟩, ⟨.polynomial 86, [47, 75, 85, 15, 86, 24, 60], ⟨157, true, (23967/200000)⟩⟩, ⟨.polynomial 106, [26, 71, 18, 82, 25, 72, 53], ⟨136, true, (145691/1000000)⟩⟩, ⟨.polynomial 111, [43, 41, 23, 87, 28, 65, 58], ⟨137, true, (70331/500000)⟩⟩, ⟨.polynomial 89, [33, 28, 78, 22, 18, 66, 51], ⟨257, true, (177247/1000000)⟩⟩]
def state91 : List Endpoint := [⟨257, true, (177247/1000000)⟩, ⟨137, true, (70331/500000)⟩, ⟨136, true, (145691/1000000)⟩, ⟨157, true, (23967/200000)⟩, ⟨457, true, (80763/500000)⟩, ⟨36, true, (66453/500000)⟩, ⟨79, true, (24509/250000)⟩, ⟨46, true, (195981/1000000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 90, [86, 42, 83, 38, 50, 37, 55], ⟨267, true, (153677/1000000)⟩⟩, ⟨.polynomial 26, [87, 23, 84, 75, 51, 41, 56], ⟨269, true, (62483/250000)⟩⟩, ⟨.polynomial 27, [48, 69, 94, 28, 50, 38, 57], ⟨78, true, (91661/500000)⟩⟩, ⟨.polynomial 28, [89, 46, 81, 82, 53, 11, 61], ⟨379, true, (171323/1000000)⟩⟩, ⟨.polynomial 32, [37, 10, 83], ⟨29, true, (18543/50000)⟩⟩, ⟨.polynomial 92, [10, 12, 82], ⟨34, true, (421887/1000000)⟩⟩, ⟨.polynomial 93, [11, 93, 81], ⟨38, true, (159453/500000)⟩⟩, ⟨.polynomial 94, [39, 13, 3], ⟨39, true, (25417/50000)⟩⟩]
def state92 : List Endpoint := [⟨39, true, (25417/50000)⟩, ⟨38, true, (159453/500000)⟩, ⟨34, true, (421887/1000000)⟩, ⟨29, true, (18543/50000)⟩, ⟨379, true, (171323/1000000)⟩, ⟨78, true, (91661/500000)⟩, ⟨269, true, (62483/250000)⟩, ⟨267, true, (153677/1000000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 33, [99, 98, 12], ⟨45, true, (173763/500000)⟩⟩, ⟨.polynomial 34, [100, 15, 17], ⟨49, true, (22853/62500)⟩⟩, ⟨.polynomial 35, [100, 7, 51], ⟨58, true, (560031/1000000)⟩⟩, ⟨.polynomial 36, [8, 17, 20], ⟨89, true, (19763/40000)⟩⟩, ⟨.polynomial 37, [26, 92, 25], ⟨258, true, (97051/250000)⟩⟩, ⟨.polynomial 38, [29, 92, 56], ⟨129, true, (380797/1000000)⟩⟩, ⟨.polynomial 39, [94, 12, 26], ⟨289, true, (505191/1000000)⟩⟩, ⟨.polynomial 107, [70, 92, 17], ⟨146, false, (637001/1000000)⟩⟩]
def state93 : List Endpoint := [⟨146, false, (637001/1000000)⟩, ⟨289, true, (505191/1000000)⟩, ⟨129, true, (380797/1000000)⟩, ⟨258, true, (97051/250000)⟩, ⟨89, true, (19763/40000)⟩, ⟨58, true, (560031/1000000)⟩, ⟨49, true, (22853/62500)⟩, ⟨45, true, (173763/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [82, 16, 106, 49, 104, 2, 84], ⟨179, true, (13179/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [82, 97, 104, 52, 6, 4], ⟨568, true, (154157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [83, 98, 105, 53, 107, 34, 85], ⟨167, true, (25811/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [84, 99, 106, 54, 7, 4], ⟨689, true, (81227/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [84, 99, 26, 53, 9, 7, 37], ⟨578, true, (7113/25000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [84, 96, 108, 26, 113, 99, 45], ⟨146, true, (190993/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 97, 109, 27, 12, 49, 42], ⟨469, true, (49181/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [85, 27, 113, 114, 110, 92, 5], ⟨678, true, (20373/200000)⟩⟩]
def state94 : List Endpoint := [⟨678, true, (20373/200000)⟩, ⟨469, true, (49181/200000)⟩, ⟨146, true, (190993/500000)⟩, ⟨578, true, (7113/25000)⟩, ⟨689, true, (81227/500000)⟩, ⟨167, true, (25811/250000)⟩, ⟨568, true, (154157/1000000)⟩, ⟨179, true, (13179/100000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨678, true, (20373/200000)⟩, ⟨469, true, (49181/200000)⟩, ⟨146, true, (190993/500000)⟩, ⟨578, true, (7113/25000)⟩, ⟨689, true, (81227/500000)⟩, ⟨167, true, (25811/250000)⟩, ⟨568, true, (154157/1000000)⟩, ⟨179, true, (13179/100000)⟩, ⟨146, false, (637001/1000000)⟩, ⟨129, true, (380797/1000000)⟩, ⟨89, true, (19763/40000)⟩, ⟨49, true, (22853/62500)⟩, ⟨45, true, (173763/500000)⟩, ⟨39, true, (25417/50000)⟩, ⟨38, true, (159453/500000)⟩, ⟨34, true, (421887/1000000)⟩, ⟨29, true, (18543/50000)⟩, ⟨379, true, (171323/1000000)⟩, ⟨78, true, (91661/500000)⟩, ⟨269, true, (62483/250000)⟩, ⟨267, true, (153677/1000000)⟩, ⟨257, true, (177247/1000000)⟩, ⟨137, true, (70331/500000)⟩, ⟨136, true, (145691/1000000)⟩, ⟨157, true, (23967/200000)⟩, ⟨79, true, (24509/250000)⟩, ⟨789, true, (212717/1000000)⟩, ⟨679, true, (7809/62500)⟩, ⟨256, true, (35299/250000)⟩, ⟨127, true, (156013/1000000)⟩, ⟨569, true, (17677/100000)⟩, ⟨489, true, (170173/1000000)⟩, ⟨148, true, (211719/500000)⟩, ⟨128, true, (27407/50000)⟩, ⟨28, true, (351591/1000000)⟩, ⟨168, true, (62973/500000)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨234, false, (40944511921/62500000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 34, 38, 40, 42, 44, 48, 53, 55, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [46, 60, 65, 68, 16, 13, 11], ⟨69, true, (96661/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [46, 8, 63, 30, 69, 24, 58], ⟨367, true, (6357/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [47, 9, 64, 31, 67, 4, 3], ⟨467, true, (229/1250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [48, 10, 65, 32, 67, 35, 34], ⟨478, true, (237553/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [45, 8, 61, 62, 81, 38, 20], ⟨26, true, (41401/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [46, 9, 62, 63, 43, 38, 14], ⟨126, true, (329203/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 11, 3, 59, 60, 58, 36], ⟨579, true, (10523/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [47, 33, 14, 58, 83, 41, 23], ⟨27, true, (179841/1000000)⟩⟩]
def state95 : List Endpoint := [⟨27, true, (179841/1000000)⟩, ⟨579, true, (10523/100000)⟩, ⟨126, true, (329203/1000000)⟩, ⟨26, true, (41401/250000)⟩, ⟨478, true, (237553/1000000)⟩, ⟨467, true, (229/1250)⟩, ⟨367, true, (6357/62500)⟩, ⟨69, true, (96661/250000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [48, 34, 15, 59, 44, 22, 21], ⟨37, true, (4781/20000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,1, true⟩, [49, 35, 16, 60, 42, 18], ⟨127, true, (156019/1000000)⟩⟩, ⟨.polynomial 49, [2, 83, 31], ⟨25, true, (56261/125000)⟩⟩, ⟨.polynomial 50, [6, 81, 74], ⟨28, true, (87901/250000)⟩⟩, ⟨.polynomial 99, [3, 37, 29], ⟨39, true, (508409/1000000)⟩⟩, ⟨.polynomial 54, [86, 31, 16], ⟨58, true, (280421/500000)⟩⟩, ⟨.polynomial 100, [35, 4, 38], ⟨125, true, (453101/1000000)⟩⟩, ⟨.polynomial 56, [43, 78, 21], ⟨258, true, (388353/1000000)⟩⟩]
def state96 : List Endpoint := [⟨258, true, (388353/1000000)⟩, ⟨125, true, (453101/1000000)⟩, ⟨58, true, (280421/500000)⟩, ⟨39, true, (508409/1000000)⟩, ⟨28, true, (87901/250000)⟩, ⟨25, true, (56261/125000)⟩, ⟨127, true, (156019/1000000)⟩, ⟨37, true, (4781/20000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 57, [10, 79, 51], ⟨128, true, (548149/1000000)⟩⟩, ⟨.polynomial 58, [7, 79, 24], ⟨129, true, (380809/1000000)⟩⟩, ⟨.polynomial 59, [38, 81, 18], ⟨278, true, (174271/500000)⟩⟩, ⟨.polynomial 60, [82, 38, 23], ⟨289, true, (252693/500000)⟩⟩, ⟨.polynomial 61, [80, 77, 21], ⟨349, true, (86381/200000)⟩⟩, ⟨.polynomial 63, [43, 38, 28], ⟨139, true, (17751/40000)⟩⟩, ⟨.polynomial 64, [20, 80, 22], ⟨378, true, (296577/1000000)⟩⟩, ⟨.polynomial 65, [76, 19, 74], ⟨148, true, (423553/1000000)⟩⟩]
def state97 : List Endpoint := [⟨148, true, (423553/1000000)⟩, ⟨378, true, (296577/1000000)⟩, ⟨139, true, (17751/40000)⟩, ⟨349, true, (86381/200000)⟩, ⟨289, true, (252693/500000)⟩, ⟨278, true, (174271/500000)⟩, ⟨129, true, (380809/1000000)⟩, ⟨128, true, (548149/1000000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨148, true, (423553/1000000)⟩, ⟨378, true, (296577/1000000)⟩, ⟨139, true, (17751/40000)⟩, ⟨349, true, (86381/200000)⟩, ⟨289, true, (252693/500000)⟩, ⟨278, true, (174271/500000)⟩, ⟨129, true, (380809/1000000)⟩, ⟨128, true, (548149/1000000)⟩, ⟨258, true, (388353/1000000)⟩, ⟨125, true, (453101/1000000)⟩, ⟨58, true, (280421/500000)⟩, ⟨39, true, (508409/1000000)⟩, ⟨28, true, (87901/250000)⟩, ⟨25, true, (56261/125000)⟩, ⟨27, true, (179841/1000000)⟩, ⟨579, true, (10523/100000)⟩, ⟨26, true, (41401/250000)⟩, ⟨478, true, (237553/1000000)⟩, ⟨69, true, (96661/250000)⟩, ⟨469, true, (49181/200000)⟩, ⟨578, true, (7113/25000)⟩, ⟨167, true, (25811/250000)⟩, ⟨179, true, (13179/100000)⟩, ⟨89, true, (19763/40000)⟩, ⟨45, true, (173763/500000)⟩, ⟨34, true, (421887/1000000)⟩, ⟨157, true, (23967/200000)⟩, ⟨679, true, (7809/62500)⟩, ⟨13, true, (81297/500000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (13003/125000)⟩, ⟨189, false, (69/100)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨135, false, (219059/250000)⟩, ⟨134, false, (218923/250000)⟩, ⟨289, false, (13623/15625)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨58, false, (109066043079/125000000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31077/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨124, true, (13443/25000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 23, 25, 27, 29, 31, 34, 36, 39, 48, 51, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 67, [26, 20, 42], ⟨158, true, (99471/200000)⟩⟩, ⟨.polynomial 68, [22, 23, 28], ⟨169, true, (179989/500000)⟩⟩, ⟨.polynomial 102, [15, 48, 26, 10, 40], ⟨245, true, (202653/1000000)⟩⟩, ⟨.polynomial 72, [27, 46, 34, 48, 32], ⟨59, true, (27447/200000)⟩⟩, ⟨.polynomial 6, [1, 47, 13, 49, 33], ⟨259, true, (199297/1000000)⟩⟩, ⟨.polynomial 76, [12, 27, 11, 47, 37], ⟨127, true, (78011/500000)⟩⟩, ⟨.polynomial 10, [58, 49, 8, 53, 40], ⟨149, true, (68307/500000)⟩⟩, ⟨.polynomial 104, [66, 11, 30, 61, 47], ⟨689, true, (32497/200000)⟩⟩]
def state98 : List Endpoint := [⟨689, true, (32497/200000)⟩, ⟨149, true, (68307/500000)⟩, ⟨127, true, (78011/500000)⟩, ⟨259, true, (199297/1000000)⟩, ⟨59, true, (27447/200000)⟩, ⟨245, true, (202653/1000000)⟩, ⟨169, true, (179989/500000)⟩, ⟨158, true, (99471/200000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 12, [13, 4, 12, 70, 61, 18, 49], ⟨789, true, (21303/100000)⟩⟩, ⟨.polynomial 83, [52, 72, 2, 71, 54, 70, 38], ⟨79, true, (98049/1000000)⟩⟩, ⟨.polynomial 84, [58, 22, 28, 66, 21, 64, 46], ⟨36, true, (132977/1000000)⟩⟩, ⟨.polynomial 89, [26, 18, 64, 10, 6, 53, 43], ⟨257, true, (177493/1000000)⟩⟩, ⟨.polynomial 26, [70, 10, 67, 60, 42, 31, 47], ⟨269, true, (7817/31250)⟩⟩, ⟨.polynomial 27, [38, 55, 77, 14, 41, 30, 48], ⟨78, true, (183403/1000000)⟩⟩, ⟨.polynomial 93, [3, 73, 63], ⟨38, true, (318977/1000000)⟩⟩, ⟨.polynomial 36, [1, 5, 6], ⟨89, true, (247241/500000)⟩⟩]
def state99 : List Endpoint := [⟨89, true, (247241/500000)⟩, ⟨38, true, (318977/1000000)⟩, ⟨78, true, (183403/1000000)⟩, ⟨269, true, (7817/31250)⟩, ⟨257, true, (177493/1000000)⟩, ⟨36, true, (132977/1000000)⟩, ⟨79, true, (98049/1000000)⟩, ⟨789, true, (21303/100000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨89, true, (247241/500000)⟩, ⟨38, true, (318977/1000000)⟩, ⟨269, true, (7817/31250)⟩, ⟨257, true, (177493/1000000)⟩, ⟨36, true, (132977/1000000)⟩, ⟨789, true, (21303/100000)⟩, ⟨689, true, (32497/200000)⟩, ⟨127, true, (78011/500000)⟩, ⟨148, true, (423553/1000000)⟩, ⟨349, true, (86381/200000)⟩, ⟨128, true, (548149/1000000)⟩, ⟨28, true, (87901/250000)⟩, ⟨27, true, (179841/1000000)⟩, ⟨26, true, (41401/250000)⟩, ⟨179, true, (13179/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨389, false, (343572938277/500000000000)⟩, ⟨129, false, (1546655643641/2750000000000)⟩, ⟨38, false, (22446386439/40000000000)⟩, ⟨28, false, (1787654487/3125000000)⟩, ⟨25, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 3, 4, 5, 7, 8, 10, 16, 19, 23, 28, 30, 32, 38, 45, 46, 49, 53, 55, 56, 57, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 38, [7, 30, 14], ⟨129, true, (95203/250000)⟩⟩, ⟨.polynomial 39, [32, 3, 7], ⟨289, true, (505629/1000000)⟩⟩, ⟨.polynomial 113, [28, 27, 8], ⟨389, true, (69697/200000)⟩⟩, ⟨.polynomial 44, [25, 17, 8], ⟨189, true, (21891/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [25, 7, 42, 16, 40, 3, 27], ⟨179, true, (8237/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [25, 36, 40, 18, 5, 3], ⟨689, true, (162591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [25, 32, 41, 10, 45, 35, 14], ⟨146, true, (382031/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [25, 2, 37, 14, 41, 36, 16], ⟨347, true, (9751/25000)⟩⟩]
def state100 : List Endpoint := [⟨347, true, (9751/25000)⟩, ⟨146, true, (382031/1000000)⟩, ⟨689, true, (162591/1000000)⟩, ⟨179, true, (8237/62500)⟩, ⟨189, true, (21891/50000)⟩, ⟨389, true, (69697/200000)⟩, ⟨289, true, (505629/1000000)⟩, ⟨129, true, (95203/250000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [25, 2, 33, 34, 24, 18, 7], ⟨126, true, (164603/500000)⟩⟩]
def state101 : List Endpoint := [⟨126, true, (164603/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-87901/250000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5]), ((-548149/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-95203/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-69697/200000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-423553/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-21891/50000),[])]
def factor10 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-9751/25000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-382031/1000000),[])]
def factor17 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-164603/500000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
def factor36 : Polynomial := [(1,[5]), (-1,[0]), ((-279/1000),[])]
def factor37 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor39 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-318977/1000000),[])]
def factor40 : Polynomial := [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3]), ((-86381/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (87901/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((87901/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨128, true, (548149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,8) false hs (by decide) (by decide +kernel)
    change (((548149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (95203/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((95203/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨389, true, (69697/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((69697/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (423553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((423553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (21891/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((21891/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (9751/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((9751/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (382031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((382031/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (164603/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((164603/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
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
  · have he := p.simple_cap_costs.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨14, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (318977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((318977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨349, true, (86381/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)
    change (((86381/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((30603/100000),(546227/1000000)), ((90251/500000),(429457/1000000)), ((59631/100000),(431551/500000)), ((59631/100000),(410629/500000)), ((59631/100000),(431551/500000)), ((59631/100000),(410629/500000)), ((116039/200000),(814739/1000000)), ((35643/200000),(373427/1000000)), ((180159/1000000),(219463/500000)), ((59393/125000),(36529/50000)), ((165407/200000),1), ((28581/200000),(200837/500000)), ((857/2500),(567003/1000000)), ((214173/250000),1)]

def box0 : Box := [((35377/200000),(575457/1000000)), ((133083/1000000),(469703/1000000)), ((107519/200000),(876091/1000000)), ((13443/25000),(218923/250000)), ((13443/25000),(219059/250000)), ((547517/1000000),(218923/250000)), ((420457/1000000),(839001/1000000)), ((124313/1000000),(487843/1000000)), ((2002/15625),(306437/500000)), ((98109/250000),(782699/1000000)), ((759707/1000000),1), ((62571/500000),(274431/500000)), ((6147/20000),(31657/55000)), ((715457/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(35377/200000)⟩, ⟨1,1,true,(133083/1000000)⟩, ⟨2,12,true,(133083/1000000)⟩, ⟨3,11,true,(62571/500000)⟩, ⟨4,5,true,(547517/1000000)⟩, ⟨5,12,true,(6147/20000)⟩, ⟨6,2,false,(876091/1000000)⟩, ⟨7,10,true,(759707/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((35377/200000),(575457/1000000)), ((133083/1000000),(469703/1000000)), ((107519/200000),(876091/1000000)), ((268899/500000),(218923/250000)), ((13443/25000),(219059/250000)), ((547517/1000000),(836523/1000000)), ((420457/1000000),(838919/1000000)), ((62583/500000),(487843/1000000)), ((70493/500000),(306437/500000)), ((98109/250000),(782699/1000000)), ((759707/1000000),1), ((62571/500000),(452139/1000000)), ((6147/20000),(31657/55000)), ((406183/500000),1)]
def cutGroup1 : List Cut := [⟨8,11,false,(452139/1000000)⟩, ⟨9,13,true,(29689/40000)⟩, ⟨10,3,true,(268899/500000)⟩, ⟨11,5,false,(836523/1000000)⟩, ⟨11,13,true,(406183/500000)⟩, ⟨12,7,true,(62583/500000)⟩, ⟨13,6,false,(838919/1000000)⟩, ⟨14,8,true,(70493/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((35377/200000),(575457/1000000)), ((133083/1000000),(469703/1000000)), ((107519/200000),(876091/1000000)), ((268899/500000),(218923/250000)), ((13443/25000),(219059/250000)), ((547517/1000000),(836523/1000000)), ((53003/100000),(838919/1000000)), ((26677/200000),(26913/62500)), ((70493/500000),(57209/125000)), ((98109/250000),(764731/1000000)), ((759707/1000000),1), ((62571/500000),(452139/1000000)), ((6147/20000),(31657/55000)), ((406183/500000),1)]
def cutGroup2 : List Cut := [⟨15,8,false,(270717/500000)⟩, ⟨16,7,false,(60919/125000)⟩, ⟨17,9,false,(764731/1000000)⟩, ⟨18,7,false,(26913/62500)⟩, ⟨19,7,true,(26677/200000)⟩, ⟨20,8,false,(57209/125000)⟩, ⟨21,6,true,(229059/500000)⟩, ⟨22,6,true,(53003/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((35377/200000),(575457/1000000)), ((133083/1000000),(469703/1000000)), ((13443/25000),(54329/62500)), ((268899/500000),(166899/200000)), ((13443/25000),(54329/62500)), ((547517/1000000),(836523/1000000)), ((53003/100000),(838919/1000000)), ((26677/200000),(26913/62500)), ((70493/500000),(57209/125000)), ((10387/25000),(764731/1000000)), ((759707/1000000),1), ((62583/500000),(452139/1000000)), ((6147/20000),(31657/55000)), ((406183/500000),1)]
def cutGroup3 : List Cut := [⟨23,9,true,(10387/25000)⟩, ⟨24,3,false,(836523/1000000)⟩, ⟨25,2,true,(13443/25000)⟩, ⟨25,4,false,(876091/1000000)⟩, ⟨26,11,true,(62583/500000)⟩, ⟨27,2,false,(54329/62500)⟩, ⟨28,4,false,(54329/62500)⟩, ⟨29,3,false,(166899/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((135929/500000),(143013/250000)), ((141421/1000000),(442341/1000000)), ((13443/25000),(54329/62500)), ((8469/15625),(166899/200000)), ((268899/500000),(54329/62500)), ((547517/1000000),(166899/200000)), ((53003/100000),(838919/1000000)), ((26677/200000),(26913/62500)), ((70493/500000),(57209/125000)), ((228317/500000),(764731/1000000)), ((759707/1000000),1), ((62583/500000),(452139/1000000)), ((6147/20000),(31657/55000)), ((406183/500000),1)]
def cutGroup4 : List Cut := [⟨30,5,false,(166899/200000)⟩, ⟨31,1,true,(141421/1000000)⟩, ⟨32,4,true,(268899/500000)⟩, ⟨33,0,false,(143013/250000)⟩, ⟨34,1,false,(442341/1000000)⟩, ⟨34,3,true,(8469/15625)⟩, ⟨35,9,true,(228317/500000)⟩, ⟨0,0,true,(135929/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((135929/500000),(111099/200000)), ((165293/1000000),(442341/1000000)), ((13443/25000),(173519/200000)), ((8469/15625),(166899/200000)), ((268899/500000),(54329/62500)), ((567161/1000000),(166899/200000)), ((53003/100000),(838919/1000000)), ((26677/200000),(26913/62500)), ((70493/500000),(57209/125000)), ((228317/500000),(764731/1000000)), ((794029/1000000),1), ((132107/1000000),(452139/1000000)), ((66771/200000),(31657/55000)), ((406183/500000),1)]
def cutGroup5 : List Cut := [⟨1,1,true,(165293/1000000)⟩, ⟨36,0,false,(111099/200000)⟩, ⟨36,5,true,(275429/500000)⟩, ⟨3,11,true,(132107/1000000)⟩, ⟨4,5,true,(567161/1000000)⟩, ⟨5,12,true,(66771/200000)⟩, ⟨6,2,false,(173519/200000)⟩, ⟨7,10,true,(794029/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((135929/500000),(111099/200000)), ((165293/1000000),(442341/1000000)), ((13443/25000),(173519/200000)), ((573253/1000000),(166899/200000)), ((109743/200000),(54329/62500)), ((567161/1000000),(413151/500000)), ((53003/100000),(824473/1000000)), ((26677/200000),(26913/62500)), ((33547/200000),(57209/125000)), ((228317/500000),(764731/1000000)), ((794029/1000000),1), ((132107/1000000),(205471/500000)), ((66771/200000),(31657/55000)), ((420193/500000),1)]
def cutGroup6 : List Cut := [⟨37,3,true,(114643/200000)⟩, ⟨8,11,false,(205471/500000)⟩, ⟨10,3,true,(573253/1000000)⟩, ⟨11,4,true,(109743/200000)⟩, ⟨11,5,false,(413151/500000)⟩, ⟨11,13,true,(420193/500000)⟩, ⟨13,6,false,(824473/1000000)⟩, ⟨14,8,true,(33547/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((135929/500000),(111099/200000)), ((165293/1000000),(442341/1000000)), ((109743/200000),(173519/200000)), ((573253/1000000),(413151/500000)), ((109743/200000),(54329/62500)), ((573253/1000000),(413151/500000)), ((138013/250000),(824473/1000000)), ((84571/500000),(192939/500000)), ((33547/200000),(56067/125000)), ((228317/500000),(184263/250000)), ((794029/1000000),1), ((132107/1000000),(205471/500000)), ((66771/200000),(31657/55000)), ((420193/500000),1)]
def cutGroup7 : List Cut := [⟨17,9,false,(184263/250000)⟩, ⟨18,7,false,(192939/500000)⟩, ⟨19,7,true,(84571/500000)⟩, ⟨20,8,false,(56067/125000)⟩, ⟨22,6,true,(138013/250000)⟩, ⟨24,3,false,(413151/500000)⟩, ⟨24,5,true,(573253/1000000)⟩, ⟨25,2,true,(109743/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135929/500000),(111099/200000)), ((168061/1000000),(442341/1000000)), ((109743/200000),(216493/250000)), ((573253/1000000),(825227/1000000)), ((275891/500000),(216493/250000)), ((573253/1000000),(825227/1000000)), ((138013/250000),(824473/1000000)), ((84571/500000),(192939/500000)), ((33547/200000),(56067/125000)), ((228317/500000),(184263/250000)), ((794029/1000000),1), ((132421/1000000),(205471/500000)), ((66771/200000),(31657/55000)), ((420193/500000),1)]
def cutGroup8 : List Cut := [⟨25,4,false,(173519/200000)⟩, ⟨26,11,true,(132421/1000000)⟩, ⟨27,2,false,(216493/250000)⟩, ⟨28,4,false,(216493/250000)⟩, ⟨29,3,false,(825227/1000000)⟩, ⟨29,4,true,(275891/500000)⟩, ⟨30,5,false,(825227/1000000)⟩, ⟨31,1,true,(168061/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((30603/100000),(546227/1000000)), ((89561/500000),(434401/1000000)), ((573253/1000000),(216493/250000)), ((573253/1000000),(825227/1000000)), ((573253/1000000),(216493/250000)), ((573253/1000000),(825227/1000000)), ((138013/250000),(824473/1000000)), ((84571/500000),(192939/500000)), ((33547/200000),(56067/125000)), ((23263/50000),(184263/250000)), ((794029/1000000),1), ((28581/200000),(205471/500000)), ((66771/200000),(31657/55000)), ((420193/500000),1)]
def cutGroup9 : List Cut := [⟨32,4,true,(573253/1000000)⟩, ⟨34,1,false,(434401/1000000)⟩, ⟨35,9,true,(23263/50000)⟩, ⟨38,2,true,(573253/1000000)⟩, ⟨0,0,true,(30603/100000)⟩, ⟨1,1,true,(89561/500000)⟩, ⟨39,11,true,(28581/200000)⟩, ⟨36,0,false,(546227/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((30603/100000),(546227/1000000)), ((89561/500000),(434401/1000000)), ((573253/1000000),(863701/1000000)), ((59631/100000),(825227/1000000)), ((573253/1000000),(216493/250000)), ((58503/100000),(822239/1000000)), ((138013/250000),(824473/1000000)), ((84571/500000),(192939/500000)), ((33547/200000),(56067/125000)), ((23263/50000),(184263/250000)), ((165407/200000),1), ((28581/200000),(200837/500000)), ((857/2500),(567003/1000000)), ((420193/500000),1)]
def cutGroup10 : List Cut := [⟨36,5,true,(58503/100000)⟩, ⟨5,12,true,(857/2500)⟩, ⟨6,2,false,(863701/1000000)⟩, ⟨7,10,true,(165407/200000)⟩, ⟨40,12,false,(567003/1000000)⟩, ⟨37,3,true,(59631/100000)⟩, ⟨8,11,false,(200837/500000)⟩, ⟨11,5,false,(822239/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((30603/100000),(546227/1000000)), ((89561/500000),(434401/1000000)), ((573253/1000000),(863701/1000000)), ((59631/100000),(825227/1000000)), ((573253/1000000),(216493/250000)), ((58503/100000),(822239/1000000)), ((116039/200000),(814739/1000000)), ((35643/200000),(373427/1000000)), ((180159/1000000),(219463/500000)), ((23263/50000),(36529/50000)), ((165407/200000),1), ((28581/200000),(200837/500000)), ((857/2500),(567003/1000000)), ((214173/250000),1)]
def cutGroup11 : List Cut := [⟨11,13,true,(214173/250000)⟩, ⟨13,6,false,(814739/1000000)⟩, ⟨14,8,true,(180159/1000000)⟩, ⟨17,9,false,(36529/50000)⟩, ⟨18,7,false,(373427/1000000)⟩, ⟨19,7,true,(35643/200000)⟩, ⟨20,8,false,(219463/500000)⟩, ⟨22,6,true,(116039/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((30603/100000),(546227/1000000)), ((90251/500000),(434401/1000000)), ((573253/1000000),(431551/500000)), ((59631/100000),(410629/500000)), ((573253/1000000),(431551/500000)), ((59631/100000),(410629/500000)), ((116039/200000),(814739/1000000)), ((35643/200000),(373427/1000000)), ((180159/1000000),(219463/500000)), ((23263/50000),(36529/50000)), ((165407/200000),1), ((28581/200000),(200837/500000)), ((857/2500),(567003/1000000)), ((214173/250000),1)]
def cutGroup12 : List Cut := [⟨24,3,false,(822239/1000000)⟩, ⟨24,5,true,(59631/100000)⟩, ⟨25,4,false,(863701/1000000)⟩, ⟨27,2,false,(431551/500000)⟩, ⟨28,4,false,(431551/500000)⟩, ⟨29,3,false,(410629/500000)⟩, ⟨30,5,false,(410629/500000)⟩, ⟨31,1,true,(90251/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨32,4,true,(59631/100000)⟩, ⟨34,1,false,(429457/1000000)⟩, ⟨35,9,true,(59393/125000)⟩, ⟨38,2,true,(59631/100000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state101, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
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
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  exact coordinate_bounds p hbox hs hstate101


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (2,7,9) false] ++ base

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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (2,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((713718959/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-37055830627/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9574643227/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((45040476073/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1107167377/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((2239350283/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-33284451207/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((171015019/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-38886324277/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-92551675063/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-19673/125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((6297465259/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-144746300053/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-14462831567/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((4264834833/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-39082217171/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (1,6,8) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (132154399043/200000000000)⟩, ⟨158, false, (79502476231/100000000000)⟩, ⟨149, false, (40369/100000)⟩, ⟨148, false, (678353/1000000)⟩, ⟨145, false, (40369/100000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨139, false, (68653520531/100000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨345, false, (40369/100000)⟩, ⟨278, false, (299423311511/500000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨127, false, (43012991069/125000000000)⟩, ⟨248, false, (277954463397/500000000000)⟩, ⟨124, false, (410629/500000)⟩, ⟨236, false, (1274506351/5000000000)⟩, ⟨234, false, (1401476777/2500000000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨34, false, (391803403081/500000000000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨24, false, (664340988167/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (39802802501/100000000000)⟩, ⟨156, true, (1147269629/3125000000)⟩, ⟨469, true, (144746300053/1000000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (14087640719/125000000000)⟩, ⟨145, true, (89371/500000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (15132844547/50000000000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (68449/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (33284451207/200000000000)⟩, ⟨258, true, (279/1000)⟩, ⟨125, true, (334728491/781250000)⟩, ⟨249, true, (46977358861/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨245, true, (21440857459/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (12252727587/40000000000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (92296910497/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (1489519999/4000000000)⟩, ⟨35, true, (59631/100000)⟩, ⟨34, true, (1197817167/2500000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (24533205879/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (240431033/781250000)⟩, ⟨24, true, (4480326507/12500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (132154399043/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((132154399043/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (79502476231/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((79502476231/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (40369/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((40369/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (678353/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((678353/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (40369/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((40369/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (25275918787/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((25275918787/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (68653520531/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((68653520531/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (892274789/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((892274789/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (260151/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((260151/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (431551/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((431551/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (30594355779/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((30594355779/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (410629/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((410629/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (40369/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((40369/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (299423311511/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((299423311511/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (135604438217/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((135604438217/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5824392569/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5824392569/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (43012991069/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((43012991069/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (277954463397/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((277954463397/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (410629/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((410629/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (1274506351/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((1274506351/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (1401476777/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((1401476777/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (1258339783/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((1258339783/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (667810811/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((667810811/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (9288469/15625000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((9288469/15625000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (128807/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((128807/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (1302182833/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((1302182833/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (46002860057/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((46002860057/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (431551/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((431551/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (391803403081/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((391803403081/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (252294169471/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((252294169471/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (260067447197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((260067447197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (133265121483/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((133265121483/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (664340988167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((664340988167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (39802802501/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-39802802501/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (1147269629/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-1147269629/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,9) false (144746300053/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-144746300053/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (14087640719/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-14087640719/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (89371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-89371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (15132844547/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-15132844547/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (59631/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-59631/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (68449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-68449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (33284451207/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-33284451207/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (334728491/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-334728491/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (46977358861/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-46977358861/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (59631/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-59631/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (21440857459/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-21440857459/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (12252727587/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-12252727587/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (92296910497/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-92296910497/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (1489519999/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-1489519999/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (59631/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-59631/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (1197817167/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1197817167/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,6) true (24533205879/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-24533205879/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (240431033/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-240431033/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (4480326507/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-4480326507/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,4,5,7⟩
def clause : Clause := [[(-1,[24, 57]), (-1,[25, 47]), (1,[27, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,4,9⟩
def clause : Clause := [[(-1,[23, 349]), (1,[34, 239]), (-1,[39, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (1,[36, 349]), (-1,[39, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(1,[36, 689]), (-1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(1,[28, 568]), (-1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 2 3 6 8 9
def clause : Clause := [[(-1,[368, 29]), (-1,[689, 23]), (1,[389, 26]), (-1,[369, 28])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 4 6 9
def clause : Clause := [[(-1,[346, 89]), (1,[469, 38]), (-1,[369, 48]), (-1,[349, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 3 0 4 5 7
def clause : Clause := [[(1,[45, 237]), (-1,[457, 23]), (-1,[57, 234]), (-1,[47, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 8 0 3 6 9
def clause : Clause := [[(1,[36, 289]), (-1,[369, 28]), (-1,[69, 238]), (-1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (1,[457, 29]), (-1,[57, 249]), (-1,[47, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 2 4 8
def clause : Clause := [[(-1,[24, 178]), (-1,[248, 17]), (1,[48, 127]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 2 4 5
def clause : Clause := [[(-1,[24, 579]), (-1,[245, 79]), (-1,[45, 279]), (1,[25, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 2 5 8
def clause : Clause := [[(1,[25, 789]), (-1,[258, 79]), (-1,[58, 279]), (-1,[28, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (-1,[134, 279]), (1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,0,1,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,6,8,9⟩
def clause : Clause := [[(1,[36, 389]), (-1,[38, 369]), (-1,[39, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,0,2,4,6⟩
def clause : Clause := [[(-1,[12, 146]), (-1,[14, 126]), (1,[16, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,2,4,1,8⟩
def clause : Clause := [[(-1,[246, 168]), (1,[126, 468]), (-1,[268, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(1,[37, 457]), (-1,[47, 357]), (-1,[57, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(1,[28, 168]), (-1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (1,[789, 25]), (-1,[289, 57]), (-1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(-1,[347, 59]), (1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (1,[157, 29]), (-1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(-1,[56, 279]), (1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 1 2 5 7 9
def clause : Clause := [[(1,[257, 139]), (-1,[579, 123]), (-1,[279, 135]), (-1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 8 2 5 7 9
def clause : Clause := [[(1,[257, 189]), (-1,[579, 128]), (-1,[279, 158]), (-1,[259, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(1,[124, 679]), (-1,[146, 279]), (-1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(-1,[123]), (1,[126]), (1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (2,3,6,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C117

namespace C118
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C118

namespace C119
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨5,0,2,4,8⟩
def clause : Clause := [[(-1,[25, 458]), (-1,[45, 258]), (1,[58, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨8,0,2,4,1⟩
def clause : Clause := [[(-1,[28, 148]), (1,[48, 128]), (-1,[18, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨8,2,4,1,6⟩
def clause : Clause := [[(-1,[248, 168]), (1,[128, 468]), (-1,[268, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 0 5 2 3 4 9
def clause : Clause := [[(-1,[234, 59]), (-1,[349, 25]), (1,[249, 35]), (-1,[239, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 5 2 1 7 8
def clause : Clause := [[(1,[127, 58]), (-1,[178, 25]), (-1,[278, 15]), (-1,[128, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 9 0 5 7 8
def clause : Clause := [[(-1,[57, 289]), (1,[578, 29]), (-1,[78, 259]), (-1,[58, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 6 7 2 3 1 8
def clause : Clause := [[(-1,[123, 678]), (1,[138, 267]), (-1,[128, 367]), (-1,[238, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C138

namespace C139
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C139

namespace C140
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (-1,[57, 467]), (1,[67, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (-1,[57, 478]), (1,[78, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(-1,[47, 579]), (-1,[57, 479]), (1,[79, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 1 7 0 2 8 9
def clause : Clause := [[(-1,[28, 179]), (-1,[289, 17]), (1,[89, 127]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨0,2,4,5,8⟩
def clause : Clause := [[(1,[24, 58]), (-1,[25, 48]), (-1,[28, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 2 9 0 3 5 7
def clause : Clause := [[(-1,[35, 279]), (1,[357, 29]), (-1,[57, 239]), (-1,[37, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 3 6 0 2 4 9
def clause : Clause := [[(-1,[24, 369]), (1,[249, 36]), (-1,[49, 236]), (-1,[29, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 3 9 0 4 5 7
def clause : Clause := [[(-1,[45, 379]), (1,[457, 39]), (-1,[57, 349]), (-1,[47, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 4 7 0 2 8 9
def clause : Clause := [[(-1,[28, 479]), (-1,[289, 47]), (1,[89, 247]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(1,[127]), (1,[278]), (-1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨0,2,4,8,9⟩
def clause : Clause := [[(1,[24, 89]), (-1,[28, 49]), (-1,[29, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨8,0,2,4,6⟩
def clause : Clause := [[(1,[28, 468]), (-1,[48, 268]), (-1,[68, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨9,0,2,3,7⟩
def clause : Clause := [[(1,[29, 379]), (-1,[39, 279]), (-1,[79, 239])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(1,[257, 89]), (-1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 0 9 2 1 7 8
def clause : Clause := [[(1,[127, 89]), (-1,[178, 29]), (-1,[278, 19]), (-1,[128, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 2 9 0 1 7 8
def clause : Clause := [[(-1,[17, 289]), (-1,[178, 29]), (1,[78, 129]), (-1,[18, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(-1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(1,[46, 389]), (-1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(-1,[14]), (1,[17]), (1,[47]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.1
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,6,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C139.terms (by
      have h := p.upper_area.2
      norm_num [C139.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [88, 76, 60], ⟨28, true, (154333/500000)⟩⟩, ⟨.polynomial 0, [31, 77, 61], ⟨26, false, (66827/200000)⟩⟩, ⟨.polynomial 1, [28, 78, 53], ⟨36, false, (274029/1000000)⟩⟩, ⟨.polynomial 2, [85, 83, 50], ⟨45, true, (298701/1000000)⟩⟩, ⟨.polynomial 3, [66, 64, 40], ⟨128, true, (176211/500000)⟩⟩, ⟨.polynomial 4, [61, 55, 46], ⟨349, true, (165373/500000)⟩⟩, ⟨.polynomial 5, [97, 86, 96, 88, 31], ⟨27, true, (118943/1000000)⟩⟩, ⟨.polynomial 6, [93, 87, 92, 89, 32], ⟨37, true, (38403/200000)⟩⟩]
def state0 : List Endpoint := [⟨37, true, (38403/200000)⟩, ⟨27, true, (118943/1000000)⟩, ⟨349, true, (165373/500000)⟩, ⟨128, true, (176211/500000)⟩, ⟨45, true, (298701/1000000)⟩, ⟨36, false, (274029/1000000)⟩, ⟨26, false, (66827/200000)⟩, ⟨28, true, (154333/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [100, 76, 97, 80, 40], ⟨123, true, (122533/1000000)⟩⟩, ⟨.polynomial 8, [101, 67, 94, 81, 37], ⟨235, true, (228561/1000000)⟩⟩, ⟨.polynomial 9, [102, 4, 94, 82, 38], ⟨239, true, (171837/1000000)⟩⟩, ⟨.polynomial 10, [97, 61, 95, 67, 21], ⟨36, true, (129419/1000000)⟩⟩, ⟨.polynomial 11, [69, 62, 68, 64, 22], ⟨136, true, (3787/25000)⟩⟩, ⟨.polynomial 12, [104, 56, 96, 79, 31], ⟨48, true, (54137/250000)⟩⟩, ⟨.polynomial 13, [72, 52, 68, 59, 18], ⟨359, true, (10557/62500)⟩⟩, ⟨.polynomial 14, [61, 53, 60, 54, 19], ⟨589, true, (707/6250)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (707/6250)⟩, ⟨359, true, (10557/62500)⟩, ⟨48, true, (54137/250000)⟩, ⟨136, true, (3787/25000)⟩, ⟨36, true, (129419/1000000)⟩, ⟨239, true, (171837/1000000)⟩, ⟨235, true, (228561/1000000)⟩, ⟨123, true, (122533/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [105, 73, 99, 7, 34], ⟨13, true, (15027/125000)⟩⟩, ⟨.polynomial 16, [85, 51, 12, 61, 20], ⟨127, true, (32517/250000)⟩⟩, ⟨.polynomial 17, [75, 56, 70, 66, 27], ⟨149, true, (137457/1000000)⟩⟩, ⟨.polynomial 18, [76, 53, 72, 63, 22], ⟨137, true, (26679/200000)⟩⟩, ⟨.polynomial 19, [96, 70, 95, 71, 17], ⟨689, true, (126249/1000000)⟩⟩, ⟨.polynomial 20, [100, 81, 97, 84, 51], ⟨568, true, (66199/500000)⟩⟩, ⟨.polynomial 21, [87, 60, 83, 67, 24], ⟨259, true, (150853/1000000)⟩⟩, ⟨.polynomial 22, [74, 110, 2, 115, 73, 22, 28], ⟨26, true, (65669/500000)⟩⟩]
def state2 : List Endpoint := [⟨26, true, (65669/500000)⟩, ⟨259, true, (150853/1000000)⟩, ⟨568, true, (66199/500000)⟩, ⟨689, true, (126249/1000000)⟩, ⟨137, true, (26679/200000)⟩, ⟨149, true, (137457/1000000)⟩, ⟨127, true, (32517/250000)⟩, ⟨13, true, (15027/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [80, 97, 74, 10, 18, 100, 50], ⟨469, true, (172567/1000000)⟩⟩, ⟨.polynomial 24, [72, 117, 105, 97, 107, 15, 50], ⟨237, true, (22149/200000)⟩⟩, ⟨.polynomial 25, [84, 2, 22, 97, 111, 93, 54], ⟨256, true, (64583/500000)⟩⟩, ⟨.polynomial 26, [81, 86, 65, 1, 12, 9, 33], ⟨257, true, (127781/1000000)⟩⟩, ⟨.polynomial 27, [86, 27, 24, 98, 113, 94, 56], ⟨258, true, (37711/125000)⟩⟩, ⟨.polynomial 28, [79, 28, 104, 99, 113, 89, 26], ⟨289, true, (16291/50000)⟩⟩, ⟨.polynomial 29, [26, 89, 110, 95, 112, 7, 59], ⟨457, true, (152123/1000000)⟩⟩, ⟨.polynomial 30, [75, 1, 65, 96, 74, 90, 45], ⟨478, true, (33627/200000)⟩⟩]
def state3 : List Endpoint := [⟨478, true, (33627/200000)⟩, ⟨457, true, (152123/1000000)⟩, ⟨289, true, (16291/50000)⟩, ⟨258, true, (37711/125000)⟩, ⟨257, true, (127781/1000000)⟩, ⟨256, true, (64583/500000)⟩, ⟨237, true, (22149/200000)⟩, ⟨469, true, (172567/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [92, 116, 108, 21, 31, 82, 37], ⟨26, true, (19613/125000)⟩⟩, ⟨.polynomial 32, [124, 67, 99, 111, 32, 77, 49], ⟨48, true, (255697/1000000)⟩⟩, ⟨.polynomial 33, [102, 110, 117, 94, 123, 76, 66], ⟨168, true, (2118/15625)⟩⟩, ⟨.polynomial 34, [100, 111, 116, 95, 122, 77, 67], ⟨689, true, (130723/1000000)⟩⟩, ⟨.polynomial 35, [108, 71, 104, 86, 27, 11, 47], ⟨269, true, (23507/125000)⟩⟩, ⟨.polynomial 36, [123, 71, 120, 86, 20, 5, 48], ⟨78, true, (173651/1000000)⟩⟩, ⟨.polynomial 37, [129, 75, 107, 112, 34, 97, 69], ⟨479, true, (121641/1000000)⟩⟩, ⟨.polynomial 38, [10, 113, 118, 98, 38, 76, 70], ⟨789, true, (74799/500000)⟩⟩]
def state4 : List Endpoint := [⟨789, true, (74799/500000)⟩, ⟨479, true, (121641/1000000)⟩, ⟨78, true, (173651/1000000)⟩, ⟨269, true, (23507/125000)⟩, ⟨689, true, (130723/1000000)⟩, ⟨168, true, (2118/15625)⟩, ⟨48, true, (255697/1000000)⟩, ⟨26, true, (19613/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨789, true, (74799/500000)⟩, ⟨479, true, (121641/1000000)⟩, ⟨78, true, (173651/1000000)⟩, ⟨269, true, (23507/125000)⟩, ⟨689, true, (130723/1000000)⟩, ⟨168, true, (2118/15625)⟩, ⟨48, true, (255697/1000000)⟩, ⟨26, true, (19613/125000)⟩, ⟨478, true, (33627/200000)⟩, ⟨457, true, (152123/1000000)⟩, ⟨257, true, (127781/1000000)⟩, ⟨256, true, (64583/500000)⟩, ⟨469, true, (172567/1000000)⟩, ⟨259, true, (150853/1000000)⟩, ⟨568, true, (66199/500000)⟩, ⟨137, true, (26679/200000)⟩, ⟨149, true, (137457/1000000)⟩, ⟨127, true, (32517/250000)⟩, ⟨589, true, (707/6250)⟩, ⟨359, true, (10557/62500)⟩, ⟨136, true, (3787/25000)⟩, ⟨36, true, (129419/1000000)⟩, ⟨235, true, (228561/1000000)⟩, ⟨123, true, (122533/1000000)⟩, ⟨37, true, (38403/200000)⟩, ⟨27, true, (118943/1000000)⟩, ⟨26, false, (66827/200000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨158, false, (79502476231/100000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨139, false, (68653520531/100000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨345, false, (40369/100000)⟩, ⟨278, false, (299423311511/500000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨248, false, (277954463397/500000000000)⟩, ⟨124, false, (410629/500000)⟩, ⟨236, false, (1274506351/5000000000)⟩, ⟨234, false, (1401476777/2500000000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨34, false, (391803403081/500000000000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨24, false, (664340988167/1000000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (1147269629/3125000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (68449/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (334728491/781250000)⟩, ⟨249, true, (46977358861/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨245, true, (21440857459/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (92296910497/200000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (59631/100000)⟩, ⟨34, true, (1197817167/2500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 38, 40, 41, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 78, 80, 84, 85, 86, 88, 90, 91, 94, 95, 96, 97, 98, 99, 100, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 122, 123, 125, 126, 129, 132] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [81, 56, 69, 71, 23, 1, 41], ⟨379, true, (32083/250000)⟩⟩, ⟨.polynomial 40, [26, 88, 11], ⟨25, true, (84931/250000)⟩⟩, ⟨.polynomial 41, [9, 85, 74], ⟨28, true, (42863/125000)⟩⟩, ⟨.polynomial 42, [28, 85, 74], ⟨29, true, (304943/1000000)⟩⟩, ⟨.polynomial 43, [25, 87, 69], ⟨38, true, (315419/1000000)⟩⟩, ⟨.polynomial 44, [29, 87, 4], ⟨39, true, (413347/1000000)⟩⟩, ⟨.polynomial 45, [94, 93, 15], ⟨45, true, (338123/1000000)⟩⟩, ⟨.polynomial 46, [95, 89, 8], ⟨49, true, (307641/1000000)⟩⟩]
def state5 : List Endpoint := [⟨49, true, (307641/1000000)⟩, ⟨45, true, (338123/1000000)⟩, ⟨39, true, (413347/1000000)⟩, ⟨38, true, (315419/1000000)⟩, ⟨29, true, (304943/1000000)⟩, ⟨28, true, (42863/125000)⟩, ⟨25, true, (84931/250000)⟩, ⟨379, true, (32083/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [10, 90, 8], ⟨89, true, (416249/1000000)⟩⟩, ⟨.polynomial 48, [20, 81, 23], ⟨258, true, (88641/250000)⟩⟩, ⟨.polynomial 49, [27, 81, 66], ⟨129, true, (79017/250000)⟩⟩, ⟨.polynomial 50, [83, 14, 15], ⟨289, true, (411779/1000000)⟩⟩, ⟨.polynomial 51, [80, 76, 24], ⟨349, true, (358567/1000000)⟩⟩, ⟨.polynomial 52, [28, 12, 69], ⟨139, true, (354727/1000000)⟩⟩, ⟨.polynomial 53, [79, 78, 18], ⟨389, true, (316723/1000000)⟩⟩, ⟨.polynomial 54, [75, 23, 72], ⟨148, true, (70827/200000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (70827/200000)⟩, ⟨389, true, (316723/1000000)⟩, ⟨139, true, (354727/1000000)⟩, ⟨349, true, (358567/1000000)⟩, ⟨289, true, (411779/1000000)⟩, ⟨129, true, (79017/250000)⟩, ⟨258, true, (88641/250000)⟩, ⟨89, true, (416249/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [13, 53], ⟨27, true, (142173/1000000)⟩⟩, ⟨.polynomial 56, [106, 65], ⟨15, true, (136943/1000000)⟩⟩, ⟨.polynomial 57, [2, 45], ⟨489, true, (125393/1000000)⟩⟩, ⟨.polynomial 58, [100], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 59, [2], ⟨13, true, (136943/1000000)⟩⟩, ⟨.polynomial 60, [90], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [76, 32, 109, 5, 106, 11, 80], ⟨179, true, (124133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [76, 95, 106, 30, 115, 62], ⟨126, false, (57787/125000)⟩⟩]
def state7 : List Endpoint := [⟨126, false, (57787/125000)⟩, ⟨179, true, (124133/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (136943/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (125393/1000000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨27, true, (142173/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 3,1, false⟩, [77, 96, 107, 31, 3, 4, 55], ⟨136, false, (292477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 97, 108, 32, 18, 103, 87], ⟨456, true, (31707/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,8, true⟩, [79, 98, 109, 33, 32, 101], ⟨468, true, (95603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [80, 99, 110, 34, 113, 17], ⟨568, true, (145909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [80, 99, 110, 11, 118, 50, 47], ⟨357, true, (129339/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [81, 100, 111, 12, 22, 107, 90], ⟨457, true, (80277/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,9, false⟩, [82, 101, 112, 13, 22, 104], ⟨479, true, (125967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [83, 102, 113, 14, 117, 21, 49], ⟨578, true, (110913/500000)⟩⟩]
def state8 : List Endpoint := [⟨578, true, (110913/500000)⟩, ⟨479, true, (125967/1000000)⟩, ⟨457, true, (80277/500000)⟩, ⟨357, true, (129339/500000)⟩, ⟨568, true, (145909/1000000)⟩, ⟨468, true, (95603/1000000)⟩, ⟨456, true, (31707/200000)⟩, ⟨136, false, (292477/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [84, 103, 114, 15, 23, 20], ⟨789, true, (38153/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [83, 4, 120, 57, 15, 99], ⟨157, true, (21059/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [83, 99, 117, 55, 123, 103, 18], ⟨146, true, (192017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [84, 100, 118, 56, 27, 22, 16], ⟨469, true, (67/320)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 101, 119, 57, 121, 51, 93], ⟨167, true, (50583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 8,9, false⟩, [86, 102, 120, 58, 28, 22], ⟨689, true, (74089/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, true⟩, [86, 8, 125, 126, 89, 74], ⟨347, false, (71983/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [87, 9, 126, 127, 122, 12, 11], ⟨678, true, (102911/1000000)⟩⟩]
def state9 : List Endpoint := [⟨678, true, (102911/1000000)⟩, ⟨347, false, (71983/125000)⟩, ⟨689, true, (74089/500000)⟩, ⟨167, true, (50583/500000)⟩, ⟨469, true, (67/320)⟩, ⟨146, true, (192017/500000)⟩, ⟨157, true, (21059/200000)⟩, ⟨789, true, (38153/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,8, false⟩, [86, 9, 122, 128, 37, 115, 28], ⟨278, true, (313313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [84, 109, 117, 121, 39, 131, 34], ⟨56, true, (19061/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [85, 110, 118, 122, 55, 61, 103], ⟨569, true, (115191/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 7,9, true⟩, [83, 16, 115, 119, 114, 12, 10], ⟨679, true, (108487/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 2,1, false⟩, [82, 21, 115, 61, 82], ⟨127, false, (65057/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [83, 22, 116, 62, 126, 114, 32], ⟨347, true, (369233/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [84, 23, 117, 63, 126, 66, 110], ⟨367, true, (51513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [85, 24, 118, 64, 123, 12, 11], ⟨467, true, (34161/200000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (34161/200000)⟩, ⟨367, true, (51513/500000)⟩, ⟨347, true, (369233/1000000)⟩, ⟨127, false, (65057/200000)⟩, ⟨679, true, (108487/1000000)⟩, ⟨569, true, (115191/1000000)⟩, ⟨56, true, (19061/50000)⟩, ⟨278, true, (313313/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨467, true, (34161/200000)⟩, ⟨367, true, (51513/500000)⟩, ⟨347, true, (369233/1000000)⟩, ⟨127, false, (65057/200000)⟩, ⟨679, true, (108487/1000000)⟩, ⟨569, true, (115191/1000000)⟩, ⟨56, true, (19061/50000)⟩, ⟨278, true, (313313/1000000)⟩, ⟨678, true, (102911/1000000)⟩, ⟨347, false, (71983/125000)⟩, ⟨689, true, (74089/500000)⟩, ⟨167, true, (50583/500000)⟩, ⟨469, true, (67/320)⟩, ⟨146, true, (192017/500000)⟩, ⟨157, true, (21059/200000)⟩, ⟨789, true, (38153/250000)⟩, ⟨578, true, (110913/500000)⟩, ⟨479, true, (125967/1000000)⟩, ⟨457, true, (80277/500000)⟩, ⟨357, true, (129339/500000)⟩, ⟨568, true, (145909/1000000)⟩, ⟨468, true, (95603/1000000)⟩, ⟨456, true, (31707/200000)⟩, ⟨136, false, (292477/1000000)⟩, ⟨126, false, (57787/125000)⟩, ⟨179, true, (124133/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (136943/1000000)⟩, ⟨123, true, (279/1000)⟩, ⟨489, true, (125393/1000000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨148, true, (70827/200000)⟩, ⟨139, true, (354727/1000000)⟩, ⟨129, true, (79017/250000)⟩, ⟨39, true, (413347/1000000)⟩, ⟨38, true, (315419/1000000)⟩, ⟨29, true, (304943/1000000)⟩, ⟨28, true, (42863/125000)⟩, ⟨379, true, (32083/250000)⟩, ⟨78, true, (173651/1000000)⟩, ⟨269, true, (23507/125000)⟩, ⟨168, true, (2118/15625)⟩, ⟨256, true, (64583/500000)⟩, ⟨137, true, (26679/200000)⟩, ⟨149, true, (137457/1000000)⟩, ⟨127, true, (32517/250000)⟩, ⟨359, true, (10557/62500)⟩, ⟨26, false, (66827/200000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨158, false, (79502476231/100000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨139, false, (68653520531/100000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨345, false, (40369/100000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨236, false, (1274506351/5000000000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨24, false, (664340988167/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (1147269629/3125000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (68449/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (334728491/781250000)⟩, ⟨249, true, (46977358861/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨245, true, (21440857459/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (59631/100000)⟩, ⟨34, true, (1197817167/2500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 37, 42, 43, 44, 45, 47, 50, 51, 53, 59, 63, 64, 65, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [58, 25, 87, 45, 91, 31, 29], ⟨478, true, (39953/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [59, 26, 88, 46, 43, 76, 6], ⟨567, true, (10099/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [58, 78, 45, 4, 99, 30], ⟨237, true, (85377/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [59, 79, 46, 5, 60, 29], ⟨457, false, (294199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 80, 47, 6, 50, 81, 78], ⟨579, true, (25399/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [14, 5, 6, 89, 32, 109, 106], ⟨16, true, (13931/100000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [15, 6, 7, 90, 63, 2], ⟨456, false, (62757/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,3, false⟩, [62, 19, 87, 91, 113, 41], ⟨36, true, (67823/500000)⟩⟩]
def state11 : List Endpoint := [⟨36, true, (67823/500000)⟩, ⟨456, false, (62757/200000)⟩, ⟨16, true, (13931/100000)⟩, ⟨579, true, (25399/250000)⟩, ⟨457, false, (294199/1000000)⟩, ⟨237, true, (85377/500000)⟩, ⟨567, true, (10099/62500)⟩, ⟨478, true, (39953/200000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [63, 20, 88, 92, 36, 101, 41], ⟨126, true, (332861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [64, 21, 89, 93, 94, 41], ⟨136, true, (79697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [65, 22, 90, 94, 66, 54], ⟨146, false, (550723/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,2, false⟩, [61, 21, 91, 92, 119, 48, 47], ⟨26, true, (35593/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [62, 22, 92, 93, 9, 19, 99], ⟨267, true, (78161/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [2, 24, 13, 89, 110, 41, 109], ⟨237, true, (92427/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [3, 25, 14, 90, 107, 5], ⟨127, true, (663/4000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 26, 15, 91, 100, 5], ⟨137, true, (77201/500000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (77201/500000)⟩, ⟨127, true, (663/4000)⟩, ⟨237, true, (92427/500000)⟩, ⟨267, true, (78161/500000)⟩, ⟨26, true, (35593/200000)⟩, ⟨146, false, (550723/1000000)⟩, ⟨136, true, (79697/500000)⟩, ⟨126, true, (332861/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [5, 27, 16, 92, 42, 9], ⟨457, false, (25373/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [66, 90, 33, 31, 122, 44, 52], ⟨37, true, (53579/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [67, 91, 34, 32, 24, 12, 117], ⟨67, true, (34909/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [67, 34, 44, 92, 126, 56, 55], ⟨27, true, (10611/62500)⟩⟩, ⟨.polynomial 0, [8, 119, 108], ⟨28, true, (72793/200000)⟩⟩, ⟨.polynomial 61, [1, 119, 108], ⟨29, true, (5559/15625)⟩⟩, ⟨.polynomial 1, [14, 121, 103], ⟨38, true, (160823/500000)⟩⟩, ⟨.polynomial 62, [5, 121, 61], ⟨39, true, (6807/15625)⟩⟩]
def state13 : List Endpoint := [⟨39, true, (6807/15625)⟩, ⟨38, true, (160823/500000)⟩, ⟨29, true, (5559/15625)⟩, ⟨28, true, (72793/200000)⟩, ⟨27, true, (10611/62500)⟩, ⟨67, true, (34909/250000)⟩, ⟨37, true, (53579/250000)⟩, ⟨457, false, (25373/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 2, [127, 126, 42], ⟨45, true, (173277/500000)⟩⟩, ⟨.polynomial 63, [128, 123, 42], ⟨49, true, (311967/1000000)⟩⟩, ⟨.polynomial 64, [128, 7, 24], ⟨56, true, (19711/50000)⟩⟩, ⟨.polynomial 65, [129, 66, 43], ⟨58, true, (488477/1000000)⟩⟩, ⟨.polynomial 66, [120, 116, 49], ⟨248, true, (281603/1000000)⟩⟩, ⟨.polynomial 67, [71, 117, 49], ⟨258, true, (14723/40000)⟩⟩, ⟨.polynomial 3, [21, 118, 71], ⟨128, true, (561413/1000000)⟩⟩, ⟨.polynomial 68, [16, 118, 56], ⟨129, true, (382883/1000000)⟩⟩]
def state14 : List Endpoint := [⟨129, true, (382883/1000000)⟩, ⟨128, true, (561413/1000000)⟩, ⟨258, true, (14723/40000)⟩, ⟨248, true, (281603/1000000)⟩, ⟨58, true, (488477/1000000)⟩, ⟨56, true, (19711/50000)⟩, ⟨49, true, (311967/1000000)⟩, ⟨45, true, (173277/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨129, true, (382883/1000000)⟩, ⟨128, true, (561413/1000000)⟩, ⟨258, true, (14723/40000)⟩, ⟨248, true, (281603/1000000)⟩, ⟨58, true, (488477/1000000)⟩, ⟨56, true, (19711/50000)⟩, ⟨49, true, (311967/1000000)⟩, ⟨45, true, (173277/500000)⟩, ⟨39, true, (6807/15625)⟩, ⟨38, true, (160823/500000)⟩, ⟨29, true, (5559/15625)⟩, ⟨28, true, (72793/200000)⟩, ⟨67, true, (34909/250000)⟩, ⟨457, false, (25373/100000)⟩, ⟨137, true, (77201/500000)⟩, ⟨127, true, (663/4000)⟩, ⟨237, true, (92427/500000)⟩, ⟨267, true, (78161/500000)⟩, ⟨146, false, (550723/1000000)⟩, ⟨136, true, (79697/500000)⟩, ⟨126, true, (332861/1000000)⟩, ⟨579, true, (25399/250000)⟩, ⟨478, true, (39953/200000)⟩, ⟨367, true, (51513/500000)⟩, ⟨347, true, (369233/1000000)⟩, ⟨127, false, (65057/200000)⟩, ⟨679, true, (108487/1000000)⟩, ⟨678, true, (102911/1000000)⟩, ⟨689, true, (74089/500000)⟩, ⟨167, true, (50583/500000)⟩, ⟨469, true, (67/320)⟩, ⟨146, true, (192017/500000)⟩, ⟨157, true, (21059/200000)⟩, ⟨578, true, (110913/500000)⟩, ⟨357, true, (129339/500000)⟩, ⟨456, true, (31707/200000)⟩, ⟨136, false, (292477/1000000)⟩, ⟨126, false, (57787/125000)⟩, ⟨179, true, (124133/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨379, true, (32083/250000)⟩, ⟨269, true, (23507/125000)⟩, ⟨168, true, (2118/15625)⟩, ⟨149, true, (137457/1000000)⟩, ⟨26, false, (66827/200000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨139, false, (68653520531/100000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨345, false, (40369/100000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨236, false, (1274506351/5000000000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨24, false, (664340988167/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (68449/500000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (334728491/781250000)⟩, ⟨249, true, (46977358861/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨245, true, (21440857459/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (59631/100000)⟩, ⟨34, true, (1197817167/2500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 23, 27, 31, 33, 34, 35, 36, 40, 42, 43, 44, 45, 46, 48, 51, 54, 55, 56, 57, 58, 60, 62, 70, 72, 73, 76, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 69, [17, 85, 27], ⟨278, true, (352233/1000000)⟩⟩, ⟨.polynomial 70, [86, 44, 29], ⟨289, true, (214617/500000)⟩⟩, ⟨.polynomial 4, [83, 79, 32], ⟨349, true, (3163/8000)⟩⟩, ⟨.polynomial 71, [22, 81, 47], ⟨138, true, (193973/500000)⟩⟩, ⟨.polynomial 72, [18, 46, 42], ⟨139, true, (406867/1000000)⟩⟩, ⟨.polynomial 73, [28, 83, 32], ⟨378, true, (298937/1000000)⟩⟩, ⟨.polynomial 74, [79, 28, 77], ⟨148, true, (77153/200000)⟩⟩, ⟨.polynomial 75, [39, 40, 78], ⟨158, true, (420121/1000000)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (420121/1000000)⟩, ⟨148, true, (77153/200000)⟩, ⟨378, true, (298937/1000000)⟩, ⟨139, true, (406867/1000000)⟩, ⟨138, true, (193973/500000)⟩, ⟨349, true, (3163/8000)⟩, ⟨289, true, (214617/500000)⟩, ⟨278, true, (352233/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 76, [37, 46, 34], ⟨169, true, (166893/500000)⟩⟩, ⟨.polynomial 77, [18, 86, 17, 87, 57], ⟨36, true, (139319/1000000)⟩⟩, ⟨.polynomial 78, [103, 5, 50, 7, 64], ⟨239, true, (272539/1000000)⟩⟩, ⟨.polynomial 11, [93, 88, 92, 6, 64], ⟨136, true, (167319/1000000)⟩⟩, ⟨.polynomial 79, [87, 57, 86, 5, 51], ⟨489, true, (79509/500000)⟩⟩, ⟨.polynomial 80, [20, 85, 54, 87, 52], ⟨59, true, (29389/200000)⟩⟩, ⟨.polynomial 81, [104, 86, 100, 88, 53], ⟨259, true, (195379/1000000)⟩⟩, ⟨.polynomial 13, [98, 87, 94, 89, 54], ⟨359, true, (222837/1000000)⟩⟩]
def state16 : List Endpoint := [⟨359, true, (222837/1000000)⟩, ⟨259, true, (195379/1000000)⟩, ⟨59, true, (29389/200000)⟩, ⟨489, true, (79509/500000)⟩, ⟨136, true, (167319/1000000)⟩, ⟨239, true, (272539/1000000)⟩, ⟨36, true, (139319/1000000)⟩, ⟨169, true, (166893/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [91, 88, 90, 8, 55], ⟨589, true, (38987/250000)⟩⟩, ⟨.polynomial 15, [119, 99, 116, 57, 75], ⟨13, true, (173371/1000000)⟩⟩, ⟨.polynomial 82, [120, 49, 117, 38, 76], ⟨16, true, (19571/125000)⟩⟩, ⟨.polynomial 83, [121, 12, 118, 20, 77], ⟨18, true, (234409/1000000)⟩⟩, ⟨.polynomial 17, [102, 92, 15, 96, 72], ⟨149, true, (79519/500000)⟩⟩, ⟨.polynomial 84, [2, 106, 115, 41, 67], ⟨168, true, (136223/1000000)⟩⟩, ⟨.polynomial 85, [110, 0, 107, 53, 59], ⟨468, true, (5233/50000)⟩⟩, ⟨.polynomial 86, [104, 14, 100, 54, 59], ⟨469, true, (228247/1000000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (228247/1000000)⟩, ⟨468, true, (5233/50000)⟩, ⟨168, true, (136223/1000000)⟩, ⟨149, true, (79519/500000)⟩, ⟨18, true, (234409/1000000)⟩, ⟨16, true, (19571/125000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨589, true, (38987/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 87, [122, 58, 121, 48, 37], ⟨37, true, (230149/1000000)⟩⟩, ⟨.polynomial 20, [29, 110, 119, 27, 93], ⟨568, true, (153151/1000000)⟩⟩, ⟨.polynomial 88, [6, 111, 120, 27, 94], ⟨168, true, (35573/250000)⟩⟩, ⟨.polynomial 89, [43, 13, 111, 127, 16, 124, 96], ⟨379, true, (10127/62500)⟩⟩, ⟨.polynomial 90, [27, 14, 26, 125, 112, 32, 97], ⟨789, true, (51441/250000)⟩⟩, ⟨.polynomial 91, [53, 15, 1, 36, 26, 126, 95], ⟨479, true, (42631/250000)⟩⟩, ⟨.polynomial 92, [101, 130, 24, 71, 26, 127, 91], ⟨137, true, (31739/200000)⟩⟩, ⟨.polynomial 93, [113, 125, 24, 21, 111, 12, 81], ⟨46, true, (116317/500000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (116317/500000)⟩, ⟨137, true, (31739/200000)⟩, ⟨479, true, (42631/250000)⟩, ⟨789, true, (51441/250000)⟩, ⟨379, true, (10127/62500)⟩, ⟨168, true, (35573/250000)⟩, ⟨568, true, (153151/1000000)⟩, ⟨37, true, (230149/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 94, [104, 130, 11, 129, 106, 128, 71], ⟨79, true, (3277/31250)⟩⟩, ⟨.polynomial 95, [126, 128, 115, 43, 73, 39, 91], ⟨39, true, (438223/1000000)⟩⟩, ⟨.polynomial 96, [13, 126, 29, 122, 31, 54, 88], ⟨269, true, (224331/1000000)⟩⟩, ⟨.polynomial 29, [42, 119, 132, 122, 133, 20, 102], ⟨457, true, (169149/1000000)⟩⟩, ⟨.polynomial 97, [77, 120, 132, 21, 133, 36, 103], ⟨157, true, (65909/500000)⟩⟩, ⟨.polynomial 98, [42, 121, 49, 22, 134, 2, 104], ⟨567, true, (21009/125000)⟩⟩, ⟨.polynomial 30, [111, 36, 109, 125, 31, 122, 94], ⟨478, true, (204171/1000000)⟩⟩, ⟨.polynomial 99, [129, 27, 74, 79, 127, 118, 93], ⟨256, true, (165067/1000000)⟩⟩]
def state19 : List Endpoint := [⟨256, true, (165067/1000000)⟩, ⟨478, true, (204171/1000000)⟩, ⟨567, true, (21009/125000)⟩, ⟨157, true, (65909/500000)⟩, ⟨457, true, (169149/1000000)⟩, ⟨269, true, (224331/1000000)⟩, ⟨39, true, (438223/1000000)⟩, ⟨79, true, (3277/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨256, true, (165067/1000000)⟩, ⟨478, true, (204171/1000000)⟩, ⟨567, true, (21009/125000)⟩, ⟨157, true, (65909/500000)⟩, ⟨457, true, (169149/1000000)⟩, ⟨39, true, (438223/1000000)⟩, ⟨79, true, (3277/31250)⟩, ⟨46, true, (116317/500000)⟩, ⟨137, true, (31739/200000)⟩, ⟨479, true, (42631/250000)⟩, ⟨789, true, (51441/250000)⟩, ⟨168, true, (35573/250000)⟩, ⟨568, true, (153151/1000000)⟩, ⟨37, true, (230149/1000000)⟩, ⟨469, true, (228247/1000000)⟩, ⟨468, true, (5233/50000)⟩, ⟨18, true, (234409/1000000)⟩, ⟨16, true, (19571/125000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨589, true, (38987/250000)⟩, ⟨359, true, (222837/1000000)⟩, ⟨259, true, (195379/1000000)⟩, ⟨59, true, (29389/200000)⟩, ⟨489, true, (79509/500000)⟩, ⟨136, true, (167319/1000000)⟩, ⟨239, true, (272539/1000000)⟩, ⟨36, true, (139319/1000000)⟩, ⟨169, true, (166893/500000)⟩, ⟨158, true, (420121/1000000)⟩, ⟨148, true, (77153/200000)⟩, ⟨378, true, (298937/1000000)⟩, ⟨129, true, (382883/1000000)⟩, ⟨128, true, (561413/1000000)⟩, ⟨248, true, (281603/1000000)⟩, ⟨49, true, (311967/1000000)⟩, ⟨29, true, (5559/15625)⟩, ⟨28, true, (72793/200000)⟩, ⟨457, false, (25373/100000)⟩, ⟨127, true, (663/4000)⟩, ⟨146, false, (550723/1000000)⟩, ⟨126, true, (332861/1000000)⟩, ⟨579, true, (25399/250000)⟩, ⟨367, true, (51513/500000)⟩, ⟨347, true, (369233/1000000)⟩, ⟨127, false, (65057/200000)⟩, ⟨678, true, (102911/1000000)⟩, ⟨167, true, (50583/500000)⟩, ⟨146, true, (192017/500000)⟩, ⟨456, true, (31707/200000)⟩, ⟨126, false, (57787/125000)⟩, ⟨179, true, (124133/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨139, false, (68653520531/100000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨345, false, (40369/100000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨236, false, (1274506351/5000000000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨24, false, (664340988167/1000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨125, true, (334728491/781250000)⟩, ⟨249, true, (46977358861/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨245, true, (21440857459/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (59631/100000)⟩, ⟨34, true, (1197817167/2500000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 40, 41, 43, 46, 50, 51, 53, 55, 58, 60, 61, 63, 64, 65, 67, 69, 71, 75, 77, 78, 79, 80, 81, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [41, 52, 90, 86, 21, 8, 56], ⟨257, true, (167227/1000000)⟩⟩, ⟨.polynomial 31, [92, 6, 101, 26, 37, 85, 56], ⟨26, true, (197717/1000000)⟩⟩, ⟨.polynomial 101, [88, 96, 94, 90, 54, 50, 41], ⟨235, true, (50673/200000)⟩⟩, ⟨.polynomial 102, [32, 2, 35, 7, 36, 6, 68], ⟨578, true, (11969/50000)⟩⟩, ⟨.polynomial 103, [94, 20, 10, 36, 39, 82, 58], ⟨27, true, (172161/1000000)⟩⟩, ⟨.polynomial 104, [46, 37, 95, 33, 26, 83, 59], ⟨257, true, (172947/1000000)⟩⟩, ⟨.polynomial 105, [94, 84, 48, 35, 49, 17, 63], ⟨467, true, (35349/200000)⟩⟩, ⟨.polynomial 106, [106, 53, 102, 49, 59, 0, 68], ⟨267, true, (169219/1000000)⟩⟩]
def state20 : List Endpoint := [⟨267, true, (169219/1000000)⟩, ⟨467, true, (35349/200000)⟩, ⟨257, true, (172947/1000000)⟩, ⟨27, true, (172161/1000000)⟩, ⟨578, true, (11969/50000)⟩, ⟨235, true, (50673/200000)⟩, ⟨26, true, (197717/1000000)⟩, ⟨257, true, (167227/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [101, 108, 42, 99, 43, 23, 85], ⟨689, true, (15233/100000)⟩⟩, ⟨.polynomial 35, [108, 36, 104, 93, 61, 23, 70], ⟨269, true, (129231/500000)⟩⟩, ⟨.polynomial 36, [117, 88, 115, 40, 28, 11, 71], ⟨78, true, (198913/1000000)⟩⟩, ⟨.polynomial 39, [110, 61, 100, 101, 63, 20, 76], ⟨379, true, (17869/100000)⟩⟩, ⟨.polynomial 107, [59, 102, 52, 21, 106, 62, 77], ⟨679, true, (126659/1000000)⟩⟩, ⟨.polynomial 41, [11, 113, 104], ⟨28, true, (383717/1000000)⟩⟩, ⟨.polynomial 42, [9, 20, 104], ⟨29, true, (14801/40000)⟩⟩, ⟨.polynomial 43, [41, 115, 100], ⟨38, true, (325319/1000000)⟩⟩]
def state21 : List Endpoint := [⟨38, true, (325319/1000000)⟩, ⟨29, true, (14801/40000)⟩, ⟨28, true, (383717/1000000)⟩, ⟨679, true, (126659/1000000)⟩, ⟨379, true, (17869/100000)⟩, ⟨78, true, (198913/1000000)⟩, ⟨269, true, (129231/500000)⟩, ⟨689, true, (15233/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [29, 22, 4], ⟨39, true, (513703/1000000)⟩⟩, ⟨.polynomial 45, [121, 120, 21], ⟨45, true, (355149/1000000)⟩⟩, ⟨.polynomial 46, [122, 24, 27], ⟨49, true, (92097/250000)⟩⟩, ⟨.polynomial 108, [122, 8, 15], ⟨58, true, (531293/1000000)⟩⟩, ⟨.polynomial 47, [9, 26, 30], ⟨89, true, (509541/1000000)⟩⟩, ⟨.polynomial 109, [87, 70, 45], ⟨123, false, (549879/1000000)⟩⟩, ⟨.polynomial 110, [116, 113, 37], ⟨248, true, (14533/50000)⟩⟩, ⟨.polynomial 48, [23, 114, 35], ⟨258, true, (205609/500000)⟩⟩]
def state22 : List Endpoint := [⟨258, true, (205609/500000)⟩, ⟨248, true, (14533/50000)⟩, ⟨123, false, (549879/1000000)⟩, ⟨89, true, (509541/1000000)⟩, ⟨58, true, (531293/1000000)⟩, ⟨49, true, (92097/250000)⟩, ⟨45, true, (355149/1000000)⟩, ⟨39, true, (513703/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 111, [64, 115, 35], ⟨128, true, (568153/1000000)⟩⟩, ⟨.polynomial 112, [17, 116, 70], ⟨278, true, (36513/100000)⟩⟩, ⟨.polynomial 50, [117, 16, 17], ⟨289, true, (31487/62500)⟩⟩, ⟨.polynomial 113, [88, 35, 107], ⟨347, false, (569563/1000000)⟩⟩, ⟨.polynomial 51, [116, 112, 42], ⟨349, true, (414247/1000000)⟩⟩, ⟨.polynomial 52, [37, 17, 79], ⟨139, true, (230759/500000)⟩⟩, ⟨.polynomial 53, [115, 114, 21], ⟨389, true, (33833/100000)⟩⟩, ⟨.polynomial 54, [111, 32, 109], ⟨148, true, (390171/1000000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (390171/1000000)⟩, ⟨389, true, (33833/100000)⟩, ⟨139, true, (230759/500000)⟩, ⟨349, true, (414247/1000000)⟩, ⟨347, false, (569563/1000000)⟩, ⟨289, true, (31487/62500)⟩, ⟨278, true, (36513/100000)⟩, ⟨128, true, (568153/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨148, true, (390171/1000000)⟩, ⟨389, true, (33833/100000)⟩, ⟨139, true, (230759/500000)⟩, ⟨349, true, (414247/1000000)⟩, ⟨347, false, (569563/1000000)⟩, ⟨289, true, (31487/62500)⟩, ⟨278, true, (36513/100000)⟩, ⟨128, true, (568153/1000000)⟩, ⟨258, true, (205609/500000)⟩, ⟨248, true, (14533/50000)⟩, ⟨123, false, (549879/1000000)⟩, ⟨89, true, (509541/1000000)⟩, ⟨58, true, (531293/1000000)⟩, ⟨49, true, (92097/250000)⟩, ⟨45, true, (355149/1000000)⟩, ⟨39, true, (513703/1000000)⟩, ⟨38, true, (325319/1000000)⟩, ⟨29, true, (14801/40000)⟩, ⟨28, true, (383717/1000000)⟩, ⟨679, true, (126659/1000000)⟩, ⟨379, true, (17869/100000)⟩, ⟨78, true, (198913/1000000)⟩, ⟨269, true, (129231/500000)⟩, ⟨257, true, (172947/1000000)⟩, ⟨27, true, (172161/1000000)⟩, ⟨235, true, (50673/200000)⟩, ⟨26, true, (197717/1000000)⟩, ⟨256, true, (165067/1000000)⟩, ⟨567, true, (21009/125000)⟩, ⟨157, true, (65909/500000)⟩, ⟨79, true, (3277/31250)⟩, ⟨46, true, (116317/500000)⟩, ⟨137, true, (31739/200000)⟩, ⟨479, true, (42631/250000)⟩, ⟨789, true, (51441/250000)⟩, ⟨468, true, (5233/50000)⟩, ⟨18, true, (234409/1000000)⟩, ⟨16, true, (19571/125000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨589, true, (38987/250000)⟩, ⟨359, true, (222837/1000000)⟩, ⟨59, true, (29389/200000)⟩, ⟨489, true, (79509/500000)⟩, ⟨136, true, (167319/1000000)⟩, ⟨36, true, (139319/1000000)⟩, ⟨129, true, (382883/1000000)⟩, ⟨457, false, (25373/100000)⟩, ⟨127, true, (663/4000)⟩, ⟨146, false, (550723/1000000)⟩, ⟨127, false, (65057/200000)⟩, ⟨167, true, (50583/500000)⟩, ⟨179, true, (124133/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨345, false, (40369/100000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨245, true, (21440857459/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (59631/100000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 29, 30, 32, 34, 35, 38, 39, 40, 41, 42, 47, 48, 49, 50, 51, 52, 54, 55, 56, 58, 63, 69, 70, 71, 76, 78, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 114, [29, 28, 50], ⟨156, true, (12533/31250)⟩⟩, ⟨.polynomial 115, [51, 52, 20], ⟨169, true, (175979/500000)⟩⟩, ⟨.polynomial 116, [55, 51], ⟨237, true, (38057/200000)⟩⟩, ⟨.polynomial 117, [4, 61], ⟨358, true, (166253/1000000)⟩⟩, ⟨.polynomial 118, [2, 52], ⟨149, true, (40621/250000)⟩⟩, ⟨.polynomial 58, [15], ⟨234, false, (549879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [81, 29, 105, 30, 103, 51, 83], ⟨179, true, (133459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [81, 96, 103, 33, 21, 99, 87], ⟨456, true, (8079/50000)⟩⟩]
def state24 : List Endpoint := [⟨456, true, (8079/50000)⟩, ⟨179, true, (133459/1000000)⟩, ⟨234, false, (549879/1000000)⟩, ⟨149, true, (40621/250000)⟩, ⟨358, true, (166253/1000000)⟩, ⟨237, true, (38057/200000)⟩, ⟨169, true, (175979/500000)⟩, ⟨156, true, (12533/31250)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [82, 97, 104, 34, 20, 16], ⟨568, true, (4213/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [83, 98, 105, 35, 45, 16], ⟨168, true, (143497/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [84, 99, 106, 36, 21, 15], ⟨689, true, (181183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [84, 99, 41, 35, 113, 36, 51], ⟨357, true, (59603/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [85, 100, 42, 36, 24, 20, 51], ⟨578, true, (278177/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [84, 96, 109, 57, 114, 100, 13], ⟨146, true, (99141/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [85, 97, 110, 58, 27, 17, 56], ⟨469, true, (252941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,9, false⟩, [86, 98, 111, 59, 56, 55, 54], ⟨569, true, (165013/1000000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (165013/1000000)⟩, ⟨469, true, (252941/1000000)⟩, ⟨146, true, (99141/250000)⟩, ⟨578, true, (278177/1000000)⟩, ⟨357, true, (59603/200000)⟩, ⟨689, true, (181183/1000000)⟩, ⟨168, true, (143497/1000000)⟩, ⟨568, true, (4213/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 99, 112, 60, 114, 48, 92], ⟨167, true, (2657/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [85, 50, 47, 117, 113, 52, 6], ⟨678, true, (27213/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [12, 104, 108, 112, 35, 33, 31], ⟨69, true, (393241/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [82, 12, 107, 66, 114, 106, 22], ⟨347, true, (391481/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [83, 13, 108, 67, 114, 63, 102], ⟨367, true, (52871/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [84, 14, 109, 68, 111, 7, 6], ⟨467, true, (193921/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [85, 15, 110, 69, 31, 22, 64], ⟨478, true, (722/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [86, 16, 111, 70, 50, 22, 7], ⟨567, true, (25687/125000)⟩⟩]
def state26 : List Endpoint := [⟨567, true, (25687/125000)⟩, ⟨478, true, (722/3125)⟩, ⟨467, true, (193921/1000000)⟩, ⟨367, true, (52871/500000)⟩, ⟨347, true, (391481/1000000)⟩, ⟨69, true, (393241/1000000)⟩, ⟨678, true, (27213/250000)⟩, ⟨167, true, (2657/25000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [85, 102, 56, 4, 64, 103, 101], ⟨579, true, (53851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [29, 3, 4, 111, 87, 71], ⟨456, false, (152129/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [86, 11, 108, 112, 113, 28], ⟨136, true, (281/1600)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [87, 12, 109, 113, 88, 22], ⟨146, false, (546919/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [84, 17, 110, 111, 44, 43], ⟨36, true, (77177/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [85, 18, 111, 112, 82, 36, 74], ⟨126, true, (175653/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [86, 19, 112, 113, 27, 36, 118], ⟨267, true, (177931/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [3, 14, 9, 109, 126, 84, 125], ⟨237, true, (97547/500000)⟩⟩]
def state27 : List Endpoint := [⟨237, true, (97547/500000)⟩, ⟨267, true, (177931/1000000)⟩, ⟨126, true, (175653/500000)⟩, ⟨36, true, (77177/500000)⟩, ⟨146, false, (546919/1000000)⟩, ⟨136, true, (281/1600)⟩, ⟨456, false, (152129/500000)⟩, ⟨579, true, (53851/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨237, true, (97547/500000)⟩, ⟨267, true, (177931/1000000)⟩, ⟨126, true, (175653/500000)⟩, ⟨36, true, (77177/500000)⟩, ⟨146, false, (546919/1000000)⟩, ⟨136, true, (281/1600)⟩, ⟨456, false, (152129/500000)⟩, ⟨579, true, (53851/500000)⟩, ⟨567, true, (25687/125000)⟩, ⟨478, true, (722/3125)⟩, ⟨467, true, (193921/1000000)⟩, ⟨367, true, (52871/500000)⟩, ⟨69, true, (393241/1000000)⟩, ⟨678, true, (27213/250000)⟩, ⟨167, true, (2657/25000)⟩, ⟨469, true, (252941/1000000)⟩, ⟨146, true, (99141/250000)⟩, ⟨578, true, (278177/1000000)⟩, ⟨357, true, (59603/200000)⟩, ⟨689, true, (181183/1000000)⟩, ⟨168, true, (143497/1000000)⟩, ⟨568, true, (4213/25000)⟩, ⟨456, true, (8079/50000)⟩, ⟨179, true, (133459/1000000)⟩, ⟨149, true, (40621/250000)⟩, ⟨358, true, (166253/1000000)⟩, ⟨248, true, (14533/50000)⟩, ⟨89, true, (509541/1000000)⟩, ⟨45, true, (355149/1000000)⟩, ⟨39, true, (513703/1000000)⟩, ⟨38, true, (325319/1000000)⟩, ⟨29, true, (14801/40000)⟩, ⟨28, true, (383717/1000000)⟩, ⟨679, true, (126659/1000000)⟩, ⟨379, true, (17869/100000)⟩, ⟨78, true, (198913/1000000)⟩, ⟨269, true, (129231/500000)⟩, ⟨257, true, (172947/1000000)⟩, ⟨256, true, (165067/1000000)⟩, ⟨157, true, (65909/500000)⟩, ⟨79, true, (3277/31250)⟩, ⟨46, true, (116317/500000)⟩, ⟨789, true, (51441/250000)⟩, ⟨16, true, (19571/125000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 59, 61, 62, 63, 66, 69, 70, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [4, 14, 10, 70, 83, 2], ⟨127, true, (35123/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 15, 11, 71, 80, 6], ⟨137, true, (6589/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [6, 16, 12, 72, 47, 8], ⟨457, false, (246241/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [51, 45, 26, 71, 96, 35, 34], ⟨27, true, (190707/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [52, 46, 27, 72, 48, 34, 33], ⟨37, true, (6299/25000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [53, 47, 28, 73, 48, 92, 17], ⟨67, true, (38763/250000)⟩⟩, ⟨.polynomial 119, [2, 96, 43], ⟨25, true, (228327/500000)⟩⟩, ⟨.polynomial 120, [10, 48, 85], ⟨34, true, (119997/250000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (119997/250000)⟩, ⟨25, true, (228327/500000)⟩, ⟨67, true, (38763/250000)⟩, ⟨37, true, (6299/25000)⟩, ⟨27, true, (190707/1000000)⟩, ⟨457, false, (246241/1000000)⟩, ⟨137, true, (6589/40000)⟩, ⟨127, true, (35123/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 121, [3, 98, 26], ⟨35, true, (25719/40000)⟩⟩, ⟨.polynomial 1, [12, 96, 84], ⟨38, true, (170177/500000)⟩⟩, ⟨.polynomial 62, [5, 50, 44], ⟨39, true, (267757/500000)⟩⟩, ⟨.polynomial 64, [101, 5, 19], ⟨56, true, (113387/250000)⟩⟩, ⟨.polynomial 65, [102, 47, 29], ⟨58, true, (57009/100000)⟩⟩, ⟨.polynomial 122, [50, 12, 52], ⟨125, true, (24019/50000)⟩⟩, ⟨.polynomial 67, [52, 95, 35], ⟨258, true, (426587/1000000)⟩⟩, ⟨.polynomial 3, [17, 96, 35], ⟨128, true, (587803/1000000)⟩⟩]
def state29 : List Endpoint := [⟨128, true, (587803/1000000)⟩, ⟨258, true, (426587/1000000)⟩, ⟨125, true, (24019/50000)⟩, ⟨58, true, (57009/100000)⟩, ⟨56, true, (113387/250000)⟩, ⟨39, true, (267757/500000)⟩, ⟨38, true, (170177/500000)⟩, ⟨35, true, (25719/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 68, [15, 96, 39], ⟨129, true, (201037/500000)⟩⟩, ⟨.polynomial 69, [18, 98, 30], ⟨278, true, (379783/1000000)⟩⟩, ⟨.polynomial 70, [99, 54, 37], ⟨289, true, (106529/200000)⟩⟩, ⟨.polynomial 123, [97, 30, 29], ⟨347, true, (392663/1000000)⟩⟩, ⟨.polynomial 4, [98, 94, 35], ⟨349, true, (438941/1000000)⟩⟩, ⟨.polynomial 71, [26, 96, 41], ⟨138, true, (206061/500000)⟩⟩, ⟨.polynomial 72, [20, 56, 45], ⟨139, true, (238437/500000)⟩⟩, ⟨.polynomial 73, [34, 98, 36], ⟨378, true, (153797/500000)⟩⟩]
def state30 : List Endpoint := [⟨378, true, (153797/500000)⟩, ⟨139, true, (238437/500000)⟩, ⟨138, true, (206061/500000)⟩, ⟨349, true, (438941/1000000)⟩, ⟨347, true, (392663/1000000)⟩, ⟨289, true, (106529/200000)⟩, ⟨278, true, (379783/1000000)⟩, ⟨129, true, (201037/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 74, [94, 33, 92], ⟨148, true, (5213/12500)⟩⟩, ⟨.polynomial 124, [64, 33, 39], ⟨156, true, (221797/500000)⟩⟩, ⟨.polynomial 75, [65, 43, 94], ⟨158, true, (100599/200000)⟩⟩, ⟨.polynomial 76, [41, 50, 60], ⟨169, true, (183199/500000)⟩⟩, ⟨.polynomial 77, [18, 102, 17, 103, 77], ⟨36, true, (161133/1000000)⟩⟩, ⟨.polynomial 78, [115, 6, 75, 8, 83], ⟨239, true, (311123/1000000)⟩⟩, ⟨.polynomial 11, [109, 104, 108, 7, 83], ⟨136, true, (177959/1000000)⟩⟩, ⟨.polynomial 79, [103, 55, 102, 6, 76], ⟨489, true, (176129/1000000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (176129/1000000)⟩, ⟨136, true, (177959/1000000)⟩, ⟨239, true, (311123/1000000)⟩, ⟨36, true, (161133/1000000)⟩, ⟨169, true, (183199/500000)⟩, ⟨158, true, (100599/200000)⟩, ⟨156, true, (221797/500000)⟩, ⟨148, true, (5213/12500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 125, [25, 104, 60, 17, 91], ⟨245, true, (116183/500000)⟩⟩, ⟨.polynomial 126, [24, 105, 61, 58, 92], ⟨345, true, (28473/200000)⟩⟩, ⟨.polynomial 80, [62, 103, 81, 105, 79], ⟨59, true, (149557/1000000)⟩⟩, ⟨.polynomial 81, [2, 104, 21, 106, 80], ⟨259, true, (108309/500000)⟩⟩, ⟨.polynomial 13, [2, 105, 112, 107, 81], ⟨359, true, (224499/1000000)⟩⟩, ⟨.polynomial 127, [59, 106, 108, 11, 82], ⟨569, true, (7357/40000)⟩⟩, ⟨.polynomial 14, [110, 107, 109, 11, 83], ⟨589, true, (36227/200000)⟩⟩, ⟨.polynomial 82, [132, 55, 131, 41, 96], ⟨16, true, (164253/1000000)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (164253/1000000)⟩, ⟨589, true, (36227/200000)⟩, ⟨569, true, (7357/40000)⟩, ⟨359, true, (224499/1000000)⟩, ⟨259, true, (108309/500000)⟩, ⟨59, true, (149557/1000000)⟩, ⟨345, true, (28473/200000)⟩, ⟨245, true, (116183/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨16, true, (164253/1000000)⟩, ⟨589, true, (36227/200000)⟩, ⟨569, true, (7357/40000)⟩, ⟨359, true, (224499/1000000)⟩, ⟨259, true, (108309/500000)⟩, ⟨59, true, (149557/1000000)⟩, ⟨245, true, (116183/500000)⟩, ⟨489, true, (176129/1000000)⟩, ⟨136, true, (177959/1000000)⟩, ⟨239, true, (311123/1000000)⟩, ⟨36, true, (161133/1000000)⟩, ⟨169, true, (183199/500000)⟩, ⟨158, true, (100599/200000)⟩, ⟨156, true, (221797/500000)⟩, ⟨148, true, (5213/12500)⟩, ⟨378, true, (153797/500000)⟩, ⟨139, true, (238437/500000)⟩, ⟨138, true, (206061/500000)⟩, ⟨349, true, (438941/1000000)⟩, ⟨347, true, (392663/1000000)⟩, ⟨289, true, (106529/200000)⟩, ⟨278, true, (379783/1000000)⟩, ⟨129, true, (201037/500000)⟩, ⟨128, true, (587803/1000000)⟩, ⟨258, true, (426587/1000000)⟩, ⟨125, true, (24019/50000)⟩, ⟨58, true, (57009/100000)⟩, ⟨56, true, (113387/250000)⟩, ⟨39, true, (267757/500000)⟩, ⟨35, true, (25719/40000)⟩, ⟨34, true, (119997/250000)⟩, ⟨25, true, (228327/500000)⟩, ⟨27, true, (190707/1000000)⟩, ⟨457, false, (246241/1000000)⟩, ⟨237, true, (97547/500000)⟩, ⟨126, true, (175653/500000)⟩, ⟨146, false, (546919/1000000)⟩, ⟨579, true, (53851/500000)⟩, ⟨367, true, (52871/500000)⟩, ⟨678, true, (27213/250000)⟩, ⟨167, true, (2657/25000)⟩, ⟨146, true, (99141/250000)⟩, ⟨357, true, (59603/200000)⟩, ⟨456, true, (8079/50000)⟩, ⟨179, true, (133459/1000000)⟩, ⟨248, true, (14533/50000)⟩, ⟨89, true, (509541/1000000)⟩, ⟨45, true, (355149/1000000)⟩, ⟨28, true, (383717/1000000)⟩, ⟨379, true, (17869/100000)⟩, ⟨78, true, (198913/1000000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨135, false, (431551/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (89371/500000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (59631/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 37, 40, 42, 44, 47, 51, 53, 54, 56, 58, 62, 63, 66, 67, 68, 72, 74, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 83, [100, 14, 99, 23, 64], ⟨18, true, (61729/250000)⟩⟩, ⟨.polynomial 17, [87, 77, 17, 81, 60], ⟨149, true, (5423/31250)⟩⟩, ⟨.polynomial 128, [91, 15, 37, 45, 38], ⟨256, true, (89609/500000)⟩⟩, ⟨.polynomial 87, [101, 45, 100, 22, 36], ⟨37, true, (130427/500000)⟩⟩, ⟨.polynomial 129, [52, 18, 3, 49, 67], ⟨48, true, (155457/500000)⟩⟩, ⟨.polynomial 20, [31, 93, 99, 29, 78], ⟨568, true, (35641/200000)⟩⟩, ⟨.polynomial 88, [5, 94, 100, 29, 79], ⟨168, true, (149247/1000000)⟩⟩, ⟨.polynomial 130, [101, 27, 53, 95, 80], ⟨689, true, (93171/500000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (93171/500000)⟩, ⟨168, true, (149247/1000000)⟩, ⟨568, true, (35641/200000)⟩, ⟨48, true, (155457/500000)⟩, ⟨37, true, (130427/500000)⟩, ⟨256, true, (89609/500000)⟩, ⟨149, true, (5423/31250)⟩, ⟨18, true, (61729/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 131, [53, 1, 96, 22, 71], ⟨468, true, (110211/1000000)⟩⟩, ⟨.polynomial 132, [102, 14, 27, 40, 18, 56, 80], ⟨249, true, (204301/500000)⟩⟩, ⟨.polynomial 133, [85, 41, 31, 64, 33, 107, 76], ⟨127, true, (35733/200000)⟩⟩, ⟨.polynomial 90, [32, 16, 31, 108, 98, 37, 85], ⟨789, true, (14947/62500)⟩⟩, ⟨.polynomial 91, [31, 17, 61, 59, 30, 109, 83], ⟨479, true, (188863/1000000)⟩⟩, ⟨.polynomial 92, [88, 42, 28, 67, 30, 110, 79], ⟨137, true, (168007/1000000)⟩⟩, ⟨.polynomial 93, [100, 108, 28, 24, 98, 14, 71], ⟨46, true, (128723/500000)⟩⟩, ⟨.polynomial 94, [91, 113, 13, 112, 93, 111, 67], ⟨79, true, (10927/100000)⟩⟩]
def state34 : List Endpoint := [⟨79, true, (10927/100000)⟩, ⟨46, true, (128723/500000)⟩, ⟨137, true, (168007/1000000)⟩, ⟨479, true, (188863/1000000)⟩, ⟨789, true, (14947/62500)⟩, ⟨127, true, (35733/200000)⟩, ⟨249, true, (204301/500000)⟩, ⟨468, true, (110211/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 23, [101, 62, 97, 11, 34, 110, 86], ⟨469, true, (254601/1000000)⟩⟩, ⟨.polynomial 29, [64, 104, 114, 7, 115, 21, 89], ⟨457, true, (18069/100000)⟩⟩, ⟨.polynomial 97, [72, 105, 114, 22, 115, 40, 90], ⟨157, true, (13927/100000)⟩⟩, ⟨.polynomial 134, [116, 39, 69, 23, 45, 106, 91], ⟨578, true, (72159/250000)⟩⟩, ⟨.polynomial 30, [97, 40, 95, 10, 34, 107, 82], ⟨478, true, (58221/250000)⟩⟩, ⟨.polynomial 31, [109, 49, 115, 30, 69, 102, 77], ⟨26, true, (226347/1000000)⟩⟩, ⟨.polynomial 101, [105, 111, 47, 107, 75, 65, 58], ⟨235, true, (26551/100000)⟩⟩, ⟨.polynomial 104, [60, 46, 110, 35, 27, 98, 78], ⟨257, true, (19709/100000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (19709/100000)⟩, ⟨235, true, (26551/100000)⟩, ⟨26, true, (226347/1000000)⟩, ⟨478, true, (58221/250000)⟩, ⟨578, true, (72159/250000)⟩, ⟨157, true, (13927/100000)⟩, ⟨457, true, (18069/100000)⟩, ⟨469, true, (254601/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨257, true, (19709/100000)⟩, ⟨235, true, (26551/100000)⟩, ⟨26, true, (226347/1000000)⟩, ⟨478, true, (58221/250000)⟩, ⟨578, true, (72159/250000)⟩, ⟨157, true, (13927/100000)⟩, ⟨457, true, (18069/100000)⟩, ⟨469, true, (254601/1000000)⟩, ⟨79, true, (10927/100000)⟩, ⟨46, true, (128723/500000)⟩, ⟨137, true, (168007/1000000)⟩, ⟨479, true, (188863/1000000)⟩, ⟨789, true, (14947/62500)⟩, ⟨127, true, (35733/200000)⟩, ⟨468, true, (110211/1000000)⟩, ⟨689, true, (93171/500000)⟩, ⟨168, true, (149247/1000000)⟩, ⟨568, true, (35641/200000)⟩, ⟨37, true, (130427/500000)⟩, ⟨256, true, (89609/500000)⟩, ⟨18, true, (61729/250000)⟩, ⟨589, true, (36227/200000)⟩, ⟨569, true, (7357/40000)⟩, ⟨359, true, (224499/1000000)⟩, ⟨245, true, (116183/500000)⟩, ⟨489, true, (176129/1000000)⟩, ⟨136, true, (177959/1000000)⟩, ⟨36, true, (161133/1000000)⟩, ⟨169, true, (183199/500000)⟩, ⟨378, true, (153797/500000)⟩, ⟨128, true, (587803/1000000)⟩, ⟨56, true, (113387/250000)⟩, ⟨34, true, (119997/250000)⟩, ⟨27, true, (190707/1000000)⟩, ⟨457, false, (246241/1000000)⟩, ⟨237, true, (97547/500000)⟩, ⟨126, true, (175653/500000)⟩, ⟨146, false, (546919/1000000)⟩, ⟨367, true, (52871/500000)⟩, ⟨678, true, (27213/250000)⟩, ⟨167, true, (2657/25000)⟩, ⟨146, true, (99141/250000)⟩, ⟨357, true, (59603/200000)⟩, ⟨179, true, (133459/1000000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨134, false, (410629/500000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 25, 26, 27, 30, 31, 32, 34, 35, 39, 47, 51, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 135, [46, 39, 30, 38, 80, 40, 50], ⟨267, true, (179333/1000000)⟩⟩, ⟨.polynomial 35, [83, 29, 80, 73, 47, 8, 54], ⟨269, true, (139247/500000)⟩⟩, ⟨.polynomial 36, [34, 69, 90, 31, 46, 5, 55], ⟨78, true, (208013/1000000)⟩⟩, ⟨.polynomial 39, [85, 46, 78, 79, 49, 14, 59], ⟨379, true, (188089/1000000)⟩⟩, ⟨.polynomial 107, [45, 80, 40, 15, 82, 47, 60], ⟨679, true, (140809/1000000)⟩⟩, ⟨.polynomial 41, [7, 88, 82], ⟨28, true, (412347/1000000)⟩⟩, ⟨.polynomial 42, [39, 14, 82], ⟨29, true, (392977/1000000)⟩⟩, ⟨.polynomial 136, [25, 93, 49], ⟨35, true, (651869/1000000)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (651869/1000000)⟩, ⟨29, true, (392977/1000000)⟩, ⟨28, true, (412347/1000000)⟩, ⟨679, true, (140809/1000000)⟩, ⟨379, true, (188089/1000000)⟩, ⟨78, true, (208013/1000000)⟩, ⟨269, true, (139247/500000)⟩, ⟨267, true, (179333/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [35, 91, 81], ⟨38, true, (347133/1000000)⟩⟩, ⟨.polynomial 44, [27, 17, 5], ⟨39, true, (558213/1000000)⟩⟩, ⟨.polynomial 45, [97, 96, 16], ⟨45, true, (36669/100000)⟩⟩, ⟨.polynomial 46, [98, 19, 22], ⟨49, true, (391133/1000000)⟩⟩, ⟨.polynomial 108, [98, 9, 16], ⟨58, true, (589649/1000000)⟩⟩, ⟨.polynomial 47, [10, 21, 25], ⟨89, true, (111287/200000)⟩⟩, ⟨.polynomial 110, [92, 91, 28], ⟨248, true, (296211/1000000)⟩⟩, ⟨.polynomial 48, [34, 92, 32], ⟨258, true, (450423/1000000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (450423/1000000)⟩, ⟨248, true, (296211/1000000)⟩, ⟨89, true, (111287/200000)⟩, ⟨58, true, (589649/1000000)⟩, ⟨49, true, (391133/1000000)⟩, ⟨45, true, (36669/100000)⟩, ⟨39, true, (558213/1000000)⟩, ⟨38, true, (347133/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 111, [52, 93, 32], ⟨128, true, (593553/1000000)⟩⟩, ⟨.polynomial 49, [30, 93, 60], ⟨129, true, (101281/250000)⟩⟩, ⟨.polynomial 112, [17, 95, 57], ⟨278, true, (76237/200000)⟩⟩, ⟨.polynomial 50, [96, 17, 34], ⟨289, true, (139459/250000)⟩⟩, ⟨.polynomial 51, [94, 92, 27], ⟨349, true, (440601/1000000)⟩⟩, ⟨.polynomial 137, [63, 31, 26], ⟨135, true, (151323/250000)⟩⟩, ⟨.polynomial 52, [32, 18, 65], ⟨139, true, (97911/200000)⟩⟩, ⟨.polynomial 53, [96, 95, 38], ⟨389, true, (186171/500000)⟩⟩]
def state38 : List Endpoint := [⟨389, true, (186171/500000)⟩, ⟨139, true, (97911/200000)⟩, ⟨135, true, (151323/250000)⟩, ⟨349, true, (440601/1000000)⟩, ⟨289, true, (139459/250000)⟩, ⟨278, true, (76237/200000)⟩, ⟨129, true, (101281/250000)⟩, ⟨128, true, (593553/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [93, 27, 91], ⟨148, true, (104721/250000)⟩⟩, ⟨.polynomial 115, [65, 68, 20], ⟨169, true, (95137/250000)⟩⟩, ⟨.polynomial 138, [15, 86], ⟨145, true, (22751/125000)⟩⟩, ⟨.polynomial 117, [3, 78], ⟨358, true, (182967/1000000)⟩⟩, ⟨.polynomial 118, [2, 65], ⟨149, true, (88549/500000)⟩⟩, ⟨.polynomial 60, [2], ⟨134, false, (102249/125000)⟩⟩, ⟨.polynomial 139, [8], ⟨345, false, (98677/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [97, 31, 117, 64, 115, 13, 99], ⟨179, true, (136563/1000000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (136563/1000000)⟩, ⟨345, false, (98677/250000)⟩, ⟨134, false, (102249/125000)⟩, ⟨149, true, (88549/500000)⟩, ⟨358, true, (182967/1000000)⟩, ⟨145, true, (22751/125000)⟩, ⟨169, true, (95137/250000)⟩, ⟨148, true, (104721/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [97, 109, 115, 34, 21, 56, 103], ⟨456, true, (83427/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [98, 110, 116, 35, 20, 17], ⟨568, true, (46491/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [99, 111, 117, 36, 119, 47, 101], ⟨167, true, (27079/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [100, 112, 118, 37, 55, 18], ⟨168, true, (6011/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [101, 113, 119, 38, 22, 16], ⟨689, true, (199231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [101, 113, 45, 70, 29, 38, 60], ⟨357, true, (78037/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [102, 114, 46, 71, 69, 57, 60], ⟨567, true, (115779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [103, 115, 47, 72, 26, 23, 60], ⟨578, true, (157371/500000)⟩⟩]
def state40 : List Endpoint := [⟨578, true, (157371/500000)⟩, ⟨567, true, (115779/500000)⟩, ⟨357, true, (78037/250000)⟩, ⟨689, true, (199231/1000000)⟩, ⟨168, true, (6011/40000)⟩, ⟨167, true, (27079/250000)⟩, ⟨568, true, (46491/250000)⟩, ⟨456, true, (83427/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨578, true, (157371/500000)⟩, ⟨567, true, (115779/500000)⟩, ⟨357, true, (78037/250000)⟩, ⟨689, true, (199231/1000000)⟩, ⟨168, true, (6011/40000)⟩, ⟨167, true, (27079/250000)⟩, ⟨568, true, (46491/250000)⟩, ⟨456, true, (83427/500000)⟩, ⟨179, true, (136563/1000000)⟩, ⟨345, false, (98677/250000)⟩, ⟨134, false, (102249/125000)⟩, ⟨149, true, (88549/500000)⟩, ⟨358, true, (182967/1000000)⟩, ⟨148, true, (104721/250000)⟩, ⟨139, true, (97911/200000)⟩, ⟨349, true, (440601/1000000)⟩, ⟨278, true, (76237/200000)⟩, ⟨129, true, (101281/250000)⟩, ⟨128, true, (593553/1000000)⟩, ⟨248, true, (296211/1000000)⟩, ⟨89, true, (111287/200000)⟩, ⟨49, true, (391133/1000000)⟩, ⟨45, true, (36669/100000)⟩, ⟨39, true, (558213/1000000)⟩, ⟨38, true, (347133/1000000)⟩, ⟨29, true, (392977/1000000)⟩, ⟨28, true, (412347/1000000)⟩, ⟨679, true, (140809/1000000)⟩, ⟨379, true, (188089/1000000)⟩, ⟨78, true, (208013/1000000)⟩, ⟨269, true, (139247/500000)⟩, ⟨257, true, (19709/100000)⟩, ⟨157, true, (13927/100000)⟩, ⟨79, true, (10927/100000)⟩, ⟨46, true, (128723/500000)⟩, ⟨137, true, (168007/1000000)⟩, ⟨479, true, (188863/1000000)⟩, ⟨789, true, (14947/62500)⟩, ⟨127, true, (35733/200000)⟩, ⟨468, true, (110211/1000000)⟩, ⟨256, true, (89609/500000)⟩, ⟨569, true, (7357/40000)⟩, ⟨489, true, (176129/1000000)⟩, ⟨136, true, (177959/1000000)⟩, ⟨36, true, (161133/1000000)⟩, ⟨457, false, (246241/1000000)⟩, ⟨237, true, (97547/500000)⟩, ⟨126, true, (175653/500000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨49, false, (9288469/15625000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 45, 48, 49, 50, 51, 52, 53, 54, 59, 62, 65, 66, 67, 74, 75, 76, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 76, 86, 44, 91, 78, 13], ⟨146, true, (411893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [66, 77, 87, 45, 22, 16, 43], ⟨469, true, (13653/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [64, 38, 35, 92, 88, 41, 5], ⟨678, true, (56391/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [61, 7, 83, 50, 22, 16], ⟨468, true, (2799/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [61, 12, 83, 42, 89, 82, 19], ⟨347, true, (201691/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [62, 13, 84, 43, 89, 48, 80], ⟨367, true, (53783/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [63, 14, 85, 44, 87, 5, 4], ⟨467, true, (25873/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [64, 15, 86, 45, 26, 20, 49], ⟨478, true, (247983/1000000)⟩⟩]
def state41 : List Endpoint := [⟨478, true, (247983/1000000)⟩, ⟨467, true, (25873/125000)⟩, ⟨367, true, (53783/500000)⟩, ⟨347, true, (201691/500000)⟩, ⟨468, true, (2799/25000)⟩, ⟨678, true, (56391/500000)⟩, ⟨469, true, (13653/50000)⟩, ⟨146, true, (411893/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [18, 80, 43, 3, 18], ⟨347, false, (111397/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [0, 2, 3, 86, 18, 54], ⟨456, false, (73423/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [66, 8, 85, 87, 88, 24], ⟨136, true, (179887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [67, 9, 86, 88, 21, 22], ⟨146, false, (67803/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [65, 15, 87, 88, 36, 35], ⟨36, true, (41639/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [66, 16, 88, 89, 63, 31, 30], ⟨126, true, (360071/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [67, 17, 89, 90, 60, 30, 93], ⟨267, true, (186253/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [3, 20, 8, 87, 97, 1], ⟨127, true, (180811/1000000)⟩⟩]
def state42 : List Endpoint := [⟨127, true, (180811/1000000)⟩, ⟨267, true, (186253/1000000)⟩, ⟨126, true, (360071/1000000)⟩, ⟨36, true, (41639/250000)⟩, ⟨146, false, (67803/125000)⟩, ⟨136, true, (179887/1000000)⟩, ⟨456, false, (73423/250000)⟩, ⟨347, false, (111397/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 21, 9, 88, 94, 5], ⟨137, true, (84713/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [5, 22, 10, 89, 66, 7], ⟨457, false, (48557/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 23, 11, 90, 91, 89, 59], ⟨579, true, (108589/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [71, 56, 27, 89, 111, 45, 44], ⟨27, true, (10061/50000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [72, 57, 28, 90, 68, 44, 43], ⟨37, true, (263447/1000000)⟩⟩, ⟨.polynomial 119, [1, 110, 52], ⟨25, true, (49131/100000)⟩⟩, ⟨.polynomial 61, [2, 55, 101], ⟨29, true, (40349/100000)⟩⟩, ⟨.polynomial 120, [10, 57, 100], ⟨34, true, (258501/500000)⟩⟩]
def state43 : List Endpoint := [⟨34, true, (258501/500000)⟩, ⟨29, true, (40349/100000)⟩, ⟨25, true, (49131/100000)⟩, ⟨37, true, (263447/1000000)⟩, ⟨27, true, (10061/50000)⟩, ⟨579, true, (108589/1000000)⟩, ⟨457, false, (48557/200000)⟩, ⟨137, true, (84713/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 121, [3, 113, 26], ⟨35, true, (133719/200000)⟩⟩, ⟨.polynomial 1, [12, 111, 101], ⟨38, true, (88139/250000)⟩⟩, ⟨.polynomial 62, [5, 59, 54], ⟨39, true, (280403/500000)⟩⟩, ⟨.polynomial 65, [116, 56, 27], ⟨58, true, (123151/200000)⟩⟩, ⟨.polynomial 66, [109, 108, 24], ⟨248, true, (7449/25000)⟩⟩, ⟨.polynomial 122, [60, 13, 61], ⟨125, true, (517171/1000000)⟩⟩, ⟨.polynomial 67, [70, 110, 36], ⟨258, true, (229091/500000)⟩⟩, ⟨.polynomial 3, [17, 111, 35], ⟨128, true, (301673/500000)⟩⟩]
def state44 : List Endpoint := [⟨128, true, (301673/500000)⟩, ⟨258, true, (229091/500000)⟩, ⟨125, true, (517171/1000000)⟩, ⟨248, true, (7449/25000)⟩, ⟨58, true, (123151/200000)⟩, ⟨39, true, (280403/500000)⟩, ⟨38, true, (88139/250000)⟩, ⟨35, true, (133719/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨128, true, (301673/500000)⟩, ⟨258, true, (229091/500000)⟩, ⟨125, true, (517171/1000000)⟩, ⟨248, true, (7449/25000)⟩, ⟨58, true, (123151/200000)⟩, ⟨39, true, (280403/500000)⟩, ⟨38, true, (88139/250000)⟩, ⟨35, true, (133719/200000)⟩, ⟨34, true, (258501/500000)⟩, ⟨29, true, (40349/100000)⟩, ⟨25, true, (49131/100000)⟩, ⟨27, true, (10061/50000)⟩, ⟨579, true, (108589/1000000)⟩, ⟨457, false, (48557/200000)⟩, ⟨137, true, (84713/500000)⟩, ⟨127, true, (180811/1000000)⟩, ⟨267, true, (186253/1000000)⟩, ⟨126, true, (360071/1000000)⟩, ⟨146, false, (67803/125000)⟩, ⟨136, true, (179887/1000000)⟩, ⟨478, true, (247983/1000000)⟩, ⟨467, true, (25873/125000)⟩, ⟨367, true, (53783/500000)⟩, ⟨678, true, (56391/500000)⟩, ⟨469, true, (13653/50000)⟩, ⟨146, true, (411893/1000000)⟩, ⟨578, true, (157371/500000)⟩, ⟨567, true, (115779/500000)⟩, ⟨357, true, (78037/250000)⟩, ⟨689, true, (199231/1000000)⟩, ⟨167, true, (27079/250000)⟩, ⟨456, true, (83427/500000)⟩, ⟨179, true, (136563/1000000)⟩, ⟨134, false, (102249/125000)⟩, ⟨149, true, (88549/500000)⟩, ⟨358, true, (182967/1000000)⟩, ⟨89, true, (111287/200000)⟩, ⟨45, true, (36669/100000)⟩, ⟨28, true, (412347/1000000)⟩, ⟨679, true, (140809/1000000)⟩, ⟨379, true, (188089/1000000)⟩, ⟨269, true, (139247/500000)⟩, ⟨157, true, (13927/100000)⟩, ⟨479, true, (188863/1000000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 37, 39, 40, 42, 43, 44, 52, 54, 58, 59, 60, 62, 64, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 68, [15, 74, 32], ⟨129, true, (205187/500000)⟩⟩, ⟨.polynomial 69, [17, 76, 24], ⟨278, true, (78407/200000)⟩⟩, ⟨.polynomial 70, [77, 43, 31], ⟨289, true, (22829/40000)⟩⟩, ⟨.polynomial 123, [75, 25, 24], ⟨347, true, (8151/20000)⟩⟩, ⟨.polynomial 4, [76, 74, 28], ⟨349, true, (22953/50000)⟩⟩, ⟨.polynomial 140, [33, 19, 47], ⟨135, true, (155211/250000)⟩⟩, ⟨.polynomial 72, [20, 46, 38], ⟨139, true, (247039/500000)⟩⟩, ⟨.polynomial 73, [29, 78, 30], ⟨378, true, (78337/250000)⟩⟩]
def state45 : List Endpoint := [⟨378, true, (78337/250000)⟩, ⟨139, true, (247039/500000)⟩, ⟨135, true, (155211/250000)⟩, ⟨349, true, (22953/50000)⟩, ⟨347, true, (8151/20000)⟩, ⟨289, true, (22829/40000)⟩, ⟨278, true, (78407/200000)⟩, ⟨129, true, (205187/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 141, [79, 78, 37], ⟨389, true, (385231/1000000)⟩⟩, ⟨.polynomial 74, [76, 29, 74], ⟨148, true, (433983/1000000)⟩⟩, ⟨.polynomial 124, [52, 37, 40], ⟨156, true, (59893/125000)⟩⟩, ⟨.polynomial 75, [53, 37, 76], ⟨158, true, (136753/250000)⟩⟩, ⟨.polynomial 76, [42, 44, 51], ⟨169, true, (48211/125000)⟩⟩, ⟨.polynomial 77, [19, 83, 18, 84, 62], ⟨36, true, (16803/100000)⟩⟩, ⟨.polynomial 142, [93, 33, 60, 86, 47], ⟨236, true, (23269/250000)⟩⟩, ⟨.polynomial 78, [94, 8, 61, 10, 48], ⟨239, true, (65019/200000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (65019/200000)⟩, ⟨236, true, (23269/250000)⟩, ⟨36, true, (16803/100000)⟩, ⟨169, true, (48211/125000)⟩, ⟨158, true, (136753/250000)⟩, ⟨156, true, (59893/125000)⟩, ⟨148, true, (433983/1000000)⟩, ⟨389, true, (385231/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 11, [89, 86, 88, 9, 68], ⟨136, true, (90287/500000)⟩⟩, ⟨.polynomial 79, [86, 51, 85, 7, 62], ⟨489, true, (4643/25000)⟩⟩, ⟨.polynomial 125, [28, 87, 55, 19, 75], ⟨245, true, (256003/1000000)⟩⟩, ⟨.polynomial 126, [26, 88, 56, 54, 76], ⟨345, true, (7743/50000)⟩⟩, ⟨.polynomial 80, [57, 86, 67, 88, 65], ⟨59, true, (19133/125000)⟩⟩, ⟨.polynomial 81, [2, 87, 23, 89, 66], ⟨259, true, (29373/125000)⟩⟩, ⟨.polynomial 13, [2, 88, 16, 90, 67], ⟨359, true, (235753/1000000)⟩⟩, ⟨.polynomial 127, [54, 89, 91, 12, 68], ⟨569, true, (49083/250000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (49083/250000)⟩, ⟨359, true, (235753/1000000)⟩, ⟨259, true, (29373/125000)⟩, ⟨59, true, (19133/125000)⟩, ⟨345, true, (7743/50000)⟩, ⟨245, true, (256003/1000000)⟩, ⟨489, true, (4643/25000)⟩, ⟨136, true, (90287/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 14, [93, 90, 92, 12, 69], ⟨589, true, (194513/1000000)⟩⟩, ⟨.polynomial 83, [111, 15, 110, 25, 80], ⟨18, true, (127057/500000)⟩⟩, ⟨.polynomial 128, [102, 15, 43, 57, 44], ⟨256, true, (192911/1000000)⟩⟩, ⟨.polynomial 87, [111, 55, 110, 23, 40], ⟨37, true, (275683/1000000)⟩⟩, ⟨.polynomial 143, [112, 55, 111, 49, 41], ⟨67, true, (33597/200000)⟩⟩, ⟨.polynomial 144, [113, 55, 112, 49, 42], ⟨78, true, (107777/500000)⟩⟩, ⟨.polynomial 145, [114, 42, 113, 73, 43], ⟨79, true, (5697/50000)⟩⟩, ⟨.polynomial 129, [69, 21, 5, 34, 85], ⟨48, true, (68319/200000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (68319/200000)⟩, ⟨79, true, (5697/50000)⟩, ⟨78, true, (107777/500000)⟩, ⟨67, true, (33597/200000)⟩, ⟨37, true, (275683/1000000)⟩, ⟨256, true, (192911/1000000)⟩, ⟨18, true, (127057/500000)⟩, ⟨589, true, (194513/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [36, 107, 112, 33, 95], ⟨568, true, (192019/1000000)⟩⟩, ⟨.polynomial 88, [7, 108, 113, 33, 96], ⟨168, true, (153313/1000000)⟩⟩, ⟨.polynomial 130, [114, 31, 70, 109, 97], ⟨689, true, (40307/200000)⟩⟩, ⟨.polynomial 131, [38, 1, 110, 25, 89], ⟨468, true, (115411/1000000)⟩⟩, ⟨.polynomial 132, [115, 15, 31, 46, 20, 73, 97], ⟨249, true, (448909/1000000)⟩⟩, ⟨.polynomial 90, [35, 16, 34, 120, 111, 41, 101], ⟨789, true, (127827/500000)⟩⟩, ⟨.polynomial 91, [34, 17, 78, 75, 33, 121, 99], ⟨479, true, (201649/1000000)⟩⟩, ⟨.polynomial 23, [111, 75, 109, 7, 34, 119, 99], ⟨469, true, (274351/1000000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (274351/1000000)⟩, ⟨479, true, (201649/1000000)⟩, ⟨789, true, (127827/500000)⟩, ⟨249, true, (448909/1000000)⟩, ⟨468, true, (115411/1000000)⟩, ⟨689, true, (40307/200000)⟩, ⟨168, true, (153313/1000000)⟩, ⟨568, true, (192019/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 29, [77, 114, 123, 3, 124, 18, 102], ⟨457, true, (193631/1000000)⟩⟩, ⟨.polynomial 97, [88, 115, 123, 19, 124, 40, 103], ⟨157, true, (18023/125000)⟩⟩, ⟨.polynomial 134, [125, 39, 12, 20, 46, 116, 104], ⟨578, true, (15953/50000)⟩⟩, ⟨.polynomial 30, [110, 40, 108, 6, 33, 117, 96], ⟨478, true, (249229/1000000)⟩⟩, ⟨.polynomial 31, [119, 49, 124, 28, 82, 114, 93], ⟨26, true, (119419/500000)⟩⟩, ⟨.polynomial 101, [39, 121, 47, 117, 91, 76, 63], ⟨235, true, (140469/500000)⟩⟩, ⟨.polynomial 146, [84, 78, 43, 128, 55, 111, 102], ⟨127, true, (93401/500000)⟩⟩, ⟨.polynomial 147, [53, 79, 38, 129, 52, 112, 103], ⟨137, true, (5409/31250)⟩⟩]
def state50 : List Endpoint := [⟨137, true, (5409/31250)⟩, ⟨127, true, (93401/500000)⟩, ⟨235, true, (140469/500000)⟩, ⟨26, true, (119419/500000)⟩, ⟨478, true, (249229/1000000)⟩, ⟨578, true, (15953/50000)⟩, ⟨157, true, (18023/125000)⟩, ⟨457, true, (193631/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨137, true, (5409/31250)⟩, ⟨127, true, (93401/500000)⟩, ⟨235, true, (140469/500000)⟩, ⟨26, true, (119419/500000)⟩, ⟨478, true, (249229/1000000)⟩, ⟨578, true, (15953/50000)⟩, ⟨157, true, (18023/125000)⟩, ⟨457, true, (193631/1000000)⟩, ⟨469, true, (274351/1000000)⟩, ⟨479, true, (201649/1000000)⟩, ⟨789, true, (127827/500000)⟩, ⟨468, true, (115411/1000000)⟩, ⟨689, true, (40307/200000)⟩, ⟨168, true, (153313/1000000)⟩, ⟨568, true, (192019/1000000)⟩, ⟨48, true, (68319/200000)⟩, ⟨79, true, (5697/50000)⟩, ⟨67, true, (33597/200000)⟩, ⟨37, true, (275683/1000000)⟩, ⟨256, true, (192911/1000000)⟩, ⟨18, true, (127057/500000)⟩, ⟨589, true, (194513/1000000)⟩, ⟨569, true, (49083/250000)⟩, ⟨359, true, (235753/1000000)⟩, ⟨259, true, (29373/125000)⟩, ⟨245, true, (256003/1000000)⟩, ⟨489, true, (4643/25000)⟩, ⟨136, true, (90287/500000)⟩, ⟨236, true, (23269/250000)⟩, ⟨36, true, (16803/100000)⟩, ⟨169, true, (48211/125000)⟩, ⟨158, true, (136753/250000)⟩, ⟨378, true, (78337/250000)⟩, ⟨128, true, (301673/500000)⟩, ⟨34, true, (258501/500000)⟩, ⟨27, true, (10061/50000)⟩, ⟨579, true, (108589/1000000)⟩, ⟨457, false, (48557/200000)⟩, ⟨126, true, (360071/1000000)⟩, ⟨146, false, (67803/125000)⟩, ⟨367, true, (53783/500000)⟩, ⟨678, true, (56391/500000)⟩, ⟨146, true, (411893/1000000)⟩, ⟨567, true, (115779/500000)⟩, ⟨357, true, (78037/250000)⟩, ⟨167, true, (27079/250000)⟩, ⟨179, true, (136563/1000000)⟩, ⟨134, false, (102249/125000)⟩, ⟨13, true, (173371/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨138, false, (892274789/1562500000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (59631/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 35, 36, 40, 48, 56, 59, 60, 61, 65, 66, 70, 71, 73, 75, 76, 78, 80, 81, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 104, [36, 33, 78, 31, 24, 69, 52], ⟨257, true, (209213/1000000)⟩⟩, ⟨.polynomial 135, [51, 42, 34, 41, 83, 46, 55], ⟨267, true, (186389/1000000)⟩⟩, ⟨.polynomial 35, [85, 32, 83, 76, 52, 10, 49], ⟨269, true, (292921/1000000)⟩⟩, ⟨.polynomial 36, [37, 72, 92, 35, 51, 7, 50], ⟨78, true, (218479/1000000)⟩⟩, ⟨.polynomial 39, [87, 50, 81, 82, 54, 13, 63], ⟨379, true, (193487/1000000)⟩⟩, ⟨.polynomial 107, [47, 83, 43, 14, 85, 51, 64], ⟨679, true, (75259/500000)⟩⟩, ⟨.polynomial 41, [9, 90, 85], ⟨28, true, (212419/500000)⟩⟩, ⟨.polynomial 42, [42, 23, 85], ⟨29, true, (2551/6250)⟩⟩]
def state51 : List Endpoint := [⟨29, true, (2551/6250)⟩, ⟨28, true, (212419/500000)⟩, ⟨679, true, (75259/500000)⟩, ⟨379, true, (193487/1000000)⟩, ⟨78, true, (218479/1000000)⟩, ⟨269, true, (292921/1000000)⟩, ⟨267, true, (186389/1000000)⟩, ⟨257, true, (209213/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 136, [26, 95, 52], ⟨35, true, (680831/1000000)⟩⟩, ⟨.polynomial 43, [38, 93, 84], ⟨38, true, (35403/100000)⟩⟩, ⟨.polynomial 44, [28, 26, 5], ⟨39, true, (58311/100000)⟩⟩, ⟨.polynomial 45, [99, 98, 18], ⟨45, true, (379631/1000000)⟩⟩, ⟨.polynomial 46, [100, 28, 21], ⟨49, true, (408589/1000000)⟩⟩, ⟨.polynomial 148, [100, 30, 56], ⟨56, true, (492543/1000000)⟩⟩, ⟨.polynomial 108, [101, 10, 19], ⟨58, true, (630539/1000000)⟩⟩, ⟨.polynomial 47, [11, 31, 25], ⟨89, true, (588073/1000000)⟩⟩]
def state52 : List Endpoint := [⟨89, true, (588073/1000000)⟩, ⟨58, true, (630539/1000000)⟩, ⟨56, true, (492543/1000000)⟩, ⟨49, true, (408589/1000000)⟩, ⟨45, true, (379631/1000000)⟩, ⟨39, true, (58311/100000)⟩, ⟨38, true, (35403/100000)⟩, ⟨35, true, (680831/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 149, [44, 96, 92], ⟨234, true, (69769/250000)⟩⟩, ⟨.polynomial 110, [97, 96, 28], ⟨248, true, (301411/1000000)⟩⟩, ⟨.polynomial 150, [17, 19, 24], ⟨125, true, (540199/1000000)⟩⟩, ⟨.polynomial 48, [38, 98, 33], ⟨258, true, (47793/100000)⟩⟩, ⟨.polynomial 111, [58, 99, 33], ⟨128, true, (37899/62500)⟩⟩, ⟨.polynomial 49, [22, 99, 67], ⟨129, true, (83273/200000)⟩⟩, ⟨.polynomial 112, [20, 101, 63], ⟨278, true, (392171/1000000)⟩⟩, ⟨.polynomial 50, [102, 20, 35], ⟨289, true, (9179/15625)⟩⟩]
def state53 : List Endpoint := [⟨289, true, (9179/15625)⟩, ⟨278, true, (392171/1000000)⟩, ⟨129, true, (83273/200000)⟩, ⟨128, true, (37899/62500)⟩, ⟨258, true, (47793/100000)⟩, ⟨125, true, (540199/1000000)⟩, ⟨248, true, (301411/1000000)⟩, ⟨234, true, (69769/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 51, [100, 98, 32], ⟨349, true, (460351/1000000)⟩⟩, ⟨.polynomial 137, [69, 25, 31], ⟨135, true, (31471/50000)⟩⟩, ⟨.polynomial 52, [26, 21, 72], ⟨139, true, (251569/500000)⟩⟩, ⟨.polynomial 53, [102, 101, 39], ⟨389, true, (77507/200000)⟩⟩, ⟨.polynomial 54, [99, 32, 97], ⟨148, true, (435229/1000000)⟩⟩, ⟨.polynomial 115, [74, 75, 23], ⟨169, true, (395397/1000000)⟩⟩, ⟨.polynomial 138, [18, 92], ⟨145, true, (11777/62500)⟩⟩, ⟨.polynomial 117, [3, 86], ⟨358, true, (190433/1000000)⟩⟩]
def state54 : List Endpoint := [⟨358, true, (190433/1000000)⟩, ⟨145, true, (11777/62500)⟩, ⟨169, true, (395397/1000000)⟩, ⟨148, true, (435229/1000000)⟩, ⟨389, true, (77507/200000)⟩, ⟨139, true, (251569/500000)⟩, ⟨135, true, (31471/50000)⟩, ⟨349, true, (460351/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 118, [2, 71], ⟨149, true, (92873/500000)⟩⟩, ⟨.polynomial 58, [16], ⟨123, true, (69769/250000)⟩⟩, ⟨.polynomial 60, [3], ⟨134, false, (50723/62500)⟩⟩, ⟨.polynomial 139, [9], ⟨345, false, (18529/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [104, 35, 123, 71, 121, 14, 106], ⟨179, true, (34533/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [104, 116, 121, 40, 25, 62, 110], ⟨456, true, (86697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [105, 117, 122, 41, 23, 18], ⟨568, true, (99097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [106, 118, 123, 42, 125, 40, 108], ⟨167, true, (109771/1000000)⟩⟩]
def state55 : List Endpoint := [⟨167, true, (109771/1000000)⟩, ⟨568, true, (99097/500000)⟩, ⟨456, true, (86697/500000)⟩, ⟨179, true, (34533/250000)⟩, ⟨345, false, (18529/50000)⟩, ⟨134, false, (50723/62500)⟩, ⟨123, true, (69769/250000)⟩, ⟨149, true, (92873/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨167, true, (109771/1000000)⟩, ⟨568, true, (99097/500000)⟩, ⟨456, true, (86697/500000)⟩, ⟨179, true, (34533/250000)⟩, ⟨345, false, (18529/50000)⟩, ⟨134, false, (50723/62500)⟩, ⟨123, true, (69769/250000)⟩, ⟨149, true, (92873/500000)⟩, ⟨358, true, (190433/1000000)⟩, ⟨148, true, (435229/1000000)⟩, ⟨139, true, (251569/500000)⟩, ⟨349, true, (460351/1000000)⟩, ⟨289, true, (9179/15625)⟩, ⟨278, true, (392171/1000000)⟩, ⟨129, true, (83273/200000)⟩, ⟨128, true, (37899/62500)⟩, ⟨258, true, (47793/100000)⟩, ⟨125, true, (540199/1000000)⟩, ⟨248, true, (301411/1000000)⟩, ⟨234, true, (69769/250000)⟩, ⟨89, true, (588073/1000000)⟩, ⟨58, true, (630539/1000000)⟩, ⟨56, true, (492543/1000000)⟩, ⟨49, true, (408589/1000000)⟩, ⟨45, true, (379631/1000000)⟩, ⟨39, true, (58311/100000)⟩, ⟨38, true, (35403/100000)⟩, ⟨35, true, (680831/1000000)⟩, ⟨29, true, (2551/6250)⟩, ⟨28, true, (212419/500000)⟩, ⟨679, true, (75259/500000)⟩, ⟨379, true, (193487/1000000)⟩, ⟨78, true, (218479/1000000)⟩, ⟨269, true, (292921/1000000)⟩, ⟨257, true, (209213/1000000)⟩, ⟨137, true, (5409/31250)⟩, ⟨127, true, (93401/500000)⟩, ⟨235, true, (140469/500000)⟩, ⟨26, true, (119419/500000)⟩, ⟨157, true, (18023/125000)⟩, ⟨457, true, (193631/1000000)⟩, ⟨479, true, (201649/1000000)⟩, ⟨789, true, (127827/500000)⟩, ⟨468, true, (115411/1000000)⟩, ⟨48, true, (68319/200000)⟩, ⟨79, true, (5697/50000)⟩, ⟨37, true, (275683/1000000)⟩, ⟨256, true, (192911/1000000)⟩, ⟨18, true, (127057/500000)⟩, ⟨589, true, (194513/1000000)⟩, ⟨569, true, (49083/250000)⟩, ⟨359, true, (235753/1000000)⟩, ⟨489, true, (4643/25000)⟩, ⟨136, true, (90287/500000)⟩, ⟨236, true, (23269/250000)⟩, ⟨36, true, (16803/100000)⟩, ⟨27, true, (10061/50000)⟩, ⟨457, false, (48557/200000)⟩, ⟨126, true, (360071/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 46, 47, 49, 50, 51, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 75, 77, 78, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 124, 125, 126, 127, 128, 129, 130] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [75, 87, 89, 38, 48, 15], ⟨168, true, (2404/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [76, 88, 90, 39, 21, 13], ⟨689, true, (26273/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [76, 88, 47, 58, 97, 67], ⟨127, false, (302823/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [77, 89, 48, 59, 30, 40, 54], ⟨357, true, (327987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [78, 90, 49, 60, 26, 51, 54], ⟨567, true, (499/2000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [79, 91, 50, 61, 26, 21, 54], ⟨578, true, (169437/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 89, 95, 61, 100, 91, 15], ⟨146, true, (419961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [79, 90, 96, 62, 30, 18, 59], ⟨469, true, (57259/200000)⟩⟩]
def state56 : List Endpoint := [⟨469, true, (57259/200000)⟩, ⟨146, true, (419961/1000000)⟩, ⟨578, true, (169437/500000)⟩, ⟨567, true, (499/2000)⟩, ⟨357, true, (327987/1000000)⟩, ⟨127, false, (302823/1000000)⟩, ⟨689, true, (26273/125000)⟩, ⟨168, true, (2404/15625)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [79, 48, 100, 101, 97, 51, 9], ⟨678, true, (115783/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [75, 8, 96, 67, 27, 18], ⟨468, true, (23299/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [75, 13, 96, 46, 29, 95, 21], ⟨347, true, (82529/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [76, 14, 97, 47, 65, 64, 93], ⟨367, true, (54017/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [77, 15, 98, 48, 100, 5, 4], ⟨467, true, (215627/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [78, 16, 99, 49, 31, 22, 65], ⟨478, true, (257961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [19, 7, 67, 98, 33, 20], ⟨236, true, (47037/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [20, 94, 50, 4, 34, 21], ⟨237, true, (201417/1000000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (201417/1000000)⟩, ⟨236, true, (47037/500000)⟩, ⟨478, true, (257961/1000000)⟩, ⟨467, true, (215627/1000000)⟩, ⟨367, true, (54017/500000)⟩, ⟨347, true, (82529/200000)⟩, ⟨468, true, (23299/200000)⟩, ⟨678, true, (115783/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [21, 95, 51, 5, 21], ⟨347, false, (13637/25000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [0, 4, 5, 101, 21, 74], ⟨456, false, (137699/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [82, 10, 100, 102, 103, 28], ⟨136, true, (181951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 4,1, true⟩, [83, 11, 101, 103, 24, 26], ⟨146, false, (536639/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [82, 18, 102, 103, 46, 45], ⟨36, true, (34481/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [83, 19, 103, 104, 27, 36, 35], ⟨126, true, (364547/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [84, 20, 104, 105, 6, 35, 108], ⟨267, true, (38623/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [3, 23, 10, 102, 108, 4], ⟨137, true, (173491/1000000)⟩⟩]
def state58 : List Endpoint := [⟨137, true, (173491/1000000)⟩, ⟨267, true, (38623/200000)⟩, ⟨126, true, (364547/1000000)⟩, ⟨36, true, (34481/200000)⟩, ⟨146, false, (536639/1000000)⟩, ⟨136, true, (181951/1000000)⟩, ⟨456, false, (137699/500000)⟩, ⟨347, false, (13637/25000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨137, true, (173491/1000000)⟩, ⟨267, true, (38623/200000)⟩, ⟨126, true, (364547/1000000)⟩, ⟨36, true, (34481/200000)⟩, ⟨146, false, (536639/1000000)⟩, ⟨136, true, (181951/1000000)⟩, ⟨456, false, (137699/500000)⟩, ⟨236, true, (47037/500000)⟩, ⟨478, true, (257961/1000000)⟩, ⟨467, true, (215627/1000000)⟩, ⟨367, true, (54017/500000)⟩, ⟨468, true, (23299/200000)⟩, ⟨678, true, (115783/1000000)⟩, ⟨469, true, (57259/200000)⟩, ⟨146, true, (419961/1000000)⟩, ⟨578, true, (169437/500000)⟩, ⟨567, true, (499/2000)⟩, ⟨357, true, (327987/1000000)⟩, ⟨127, false, (302823/1000000)⟩, ⟨689, true, (26273/125000)⟩, ⟨168, true, (2404/15625)⟩, ⟨167, true, (109771/1000000)⟩, ⟨568, true, (99097/500000)⟩, ⟨456, true, (86697/500000)⟩, ⟨179, true, (34533/250000)⟩, ⟨134, false, (50723/62500)⟩, ⟨123, true, (69769/250000)⟩, ⟨149, true, (92873/500000)⟩, ⟨358, true, (190433/1000000)⟩, ⟨125, true, (540199/1000000)⟩, ⟨89, true, (588073/1000000)⟩, ⟨49, true, (408589/1000000)⟩, ⟨45, true, (379631/1000000)⟩, ⟨39, true, (58311/100000)⟩, ⟨29, true, (2551/6250)⟩, ⟨28, true, (212419/500000)⟩, ⟨679, true, (75259/500000)⟩, ⟨379, true, (193487/1000000)⟩, ⟨78, true, (218479/1000000)⟩, ⟨269, true, (292921/1000000)⟩, ⟨257, true, (209213/1000000)⟩, ⟨127, true, (93401/500000)⟩, ⟨157, true, (18023/125000)⟩, ⟨479, true, (201649/1000000)⟩, ⟨789, true, (127827/500000)⟩, ⟨48, true, (68319/200000)⟩, ⟨37, true, (275683/1000000)⟩, ⟨256, true, (192911/1000000)⟩, ⟨569, true, (49083/250000)⟩, ⟨145, false, (153/500)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 41, 44, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 60, 63, 65, 66, 68, 70, 71, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [4, 21, 9, 69, 49, 6], ⟨457, false, (29763/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 22, 10, 70, 71, 69, 49], ⟨579, true, (110907/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [53, 46, 26, 69, 86, 37, 36], ⟨27, true, (103363/500000)⟩⟩, ⟨.polynomial 119, [0, 84, 43], ⟨25, true, (508939/1000000)⟩⟩, ⟨.polynomial 121, [50, 85, 21], ⟨35, true, (69667/100000)⟩⟩, ⟨.polynomial 1, [8, 83, 78], ⟨38, true, (71681/200000)⟩⟩, ⟨.polynomial 65, [87, 44, 21], ⟨58, true, (650353/1000000)⟩⟩, ⟨.polynomial 151, [14, 84, 81], ⟨234, true, (140037/500000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (140037/500000)⟩, ⟨58, true, (650353/1000000)⟩, ⟨38, true, (71681/200000)⟩, ⟨35, true, (69667/100000)⟩, ⟨25, true, (508939/1000000)⟩, ⟨27, true, (103363/500000)⟩, ⟨579, true, (110907/1000000)⟩, ⟨457, false, (29763/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [85, 84, 19], ⟨248, true, (60499/200000)⟩⟩, ⟨.polynomial 67, [56, 85, 31], ⟨258, true, (96821/200000)⟩⟩, ⟨.polynomial 3, [12, 86, 30], ⟨128, true, (611403/1000000)⟩⟩, ⟨.polynomial 68, [52, 86, 35], ⟨129, true, (208967/500000)⟩⟩, ⟨.polynomial 69, [13, 88, 24], ⟨278, true, (200949/500000)⟩⟩, ⟨.polynomial 70, [89, 52, 32], ⟨289, true, (119221/200000)⟩⟩, ⟨.polynomial 152, [88, 19, 28], ⟨134, true, (10858/15625)⟩⟩, ⟨.polynomial 152, [40, 89, 20], ⟨146, false, (536617/1000000)⟩⟩]
def state60 : List Endpoint := [⟨146, false, (536617/1000000)⟩, ⟨134, true, (10858/15625)⟩, ⟨289, true, (119221/200000)⟩, ⟨278, true, (200949/500000)⟩, ⟨129, true, (208967/500000)⟩, ⟨128, true, (611403/1000000)⟩, ⟨258, true, (96821/200000)⟩, ⟨248, true, (60499/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 123, [90, 26, 25], ⟨347, true, (416661/1000000)⟩⟩, ⟨.polynomial 4, [91, 89, 30], ⟨349, true, (94459/200000)⟩⟩, ⟨.polynomial 140, [35, 18, 60], ⟨135, true, (322831/500000)⟩⟩, ⟨.polynomial 72, [19, 56, 43], ⟨139, true, (50511/100000)⟩⟩, ⟨.polynomial 141, [93, 92, 39], ⟨389, true, (49523/125000)⟩⟩, ⟨.polynomial 74, [90, 29, 88], ⟨148, true, (443961/1000000)⟩⟩, ⟨.polynomial 124, [64, 38, 43], ⟨156, true, (100691/200000)⟩⟩, ⟨.polynomial 75, [65, 38, 90], ⟨158, true, (288029/500000)⟩⟩]
def state61 : List Endpoint := [⟨158, true, (288029/500000)⟩, ⟨156, true, (100691/200000)⟩, ⟨148, true, (443961/1000000)⟩, ⟨389, true, (49523/125000)⟩, ⟨139, true, (50511/100000)⟩, ⟨135, true, (322831/500000)⟩, ⟨349, true, (94459/200000)⟩, ⟨347, true, (416661/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 76, [45, 48, 60], ⟨169, true, (398421/1000000)⟩⟩, ⟨.polynomial 153, [21, 70, 60, 57, 84], ⟨24, true, (40147/100000)⟩⟩, ⟨.polynomial 78, [18, 6, 52, 8, 51], ⟨239, true, (336723/1000000)⟩⟩, ⟨.polynomial 11, [12, 99, 101, 7, 81], ⟨136, true, (182389/1000000)⟩⟩, ⟨.polynomial 79, [99, 55, 98, 6, 77], ⟨489, true, (191381/1000000)⟩⟩, ⟨.polynomial 125, [25, 100, 61, 19, 88], ⟨245, true, (276859/1000000)⟩⟩, ⟨.polynomial 126, [25, 101, 62, 58, 89], ⟨345, true, (164219/1000000)⟩⟩, ⟨.polynomial 80, [63, 99, 81, 101, 80], ⟨59, true, (156997/1000000)⟩⟩]
def state62 : List Endpoint := [⟨59, true, (156997/1000000)⟩, ⟨345, true, (164219/1000000)⟩, ⟨245, true, (276859/1000000)⟩, ⟨489, true, (191381/1000000)⟩, ⟨136, true, (182389/1000000)⟩, ⟨239, true, (336723/1000000)⟩, ⟨24, true, (40147/100000)⟩, ⟨169, true, (398421/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 81, [2, 100, 61, 102, 81], ⟨259, true, (248321/1000000)⟩⟩, ⟨.polynomial 13, [2, 101, 14, 103, 82], ⟨359, true, (12307/50000)⟩⟩, ⟨.polynomial 127, [57, 102, 104, 11, 83], ⟨569, true, (205709/1000000)⟩⟩, ⟨.polynomial 14, [106, 103, 105, 11, 84], ⟨589, true, (203341/1000000)⟩⟩, ⟨.polynomial 83, [120, 14, 119, 25, 93], ⟨18, true, (128991/500000)⟩⟩, ⟨.polynomial 154, [114, 9, 39, 111, 21], ⟨236, true, (23697/250000)⟩⟩, ⟨.polynomial 128, [115, 15, 40, 61, 22], ⟨256, true, (102523/500000)⟩⟩, ⟨.polynomial 87, [121, 56, 120, 22, 38], ⟨37, true, (9089/31250)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (9089/31250)⟩, ⟨256, true, (102523/500000)⟩, ⟨236, true, (23697/250000)⟩, ⟨18, true, (128991/500000)⟩, ⟨589, true, (203341/1000000)⟩, ⟨569, true, (205709/1000000)⟩, ⟨359, true, (12307/50000)⟩, ⟨259, true, (248321/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨37, true, (9089/31250)⟩, ⟨256, true, (102523/500000)⟩, ⟨236, true, (23697/250000)⟩, ⟨18, true, (128991/500000)⟩, ⟨589, true, (203341/1000000)⟩, ⟨569, true, (205709/1000000)⟩, ⟨359, true, (12307/50000)⟩, ⟨259, true, (248321/1000000)⟩, ⟨59, true, (156997/1000000)⟩, ⟨345, true, (164219/1000000)⟩, ⟨245, true, (276859/1000000)⟩, ⟨489, true, (191381/1000000)⟩, ⟨136, true, (182389/1000000)⟩, ⟨239, true, (336723/1000000)⟩, ⟨24, true, (40147/100000)⟩, ⟨169, true, (398421/1000000)⟩, ⟨158, true, (288029/500000)⟩, ⟨148, true, (443961/1000000)⟩, ⟨389, true, (49523/125000)⟩, ⟨135, true, (322831/500000)⟩, ⟨349, true, (94459/200000)⟩, ⟨347, true, (416661/1000000)⟩, ⟨146, false, (536617/1000000)⟩, ⟨134, true, (10858/15625)⟩, ⟨289, true, (119221/200000)⟩, ⟨278, true, (200949/500000)⟩, ⟨129, true, (208967/500000)⟩, ⟨128, true, (611403/1000000)⟩, ⟨258, true, (96821/200000)⟩, ⟨248, true, (60499/200000)⟩, ⟨234, true, (140037/500000)⟩, ⟨58, true, (650353/1000000)⟩, ⟨38, true, (71681/200000)⟩, ⟨35, true, (69667/100000)⟩, ⟨25, true, (508939/1000000)⟩, ⟨579, true, (110907/1000000)⟩, ⟨457, false, (29763/125000)⟩, ⟨126, true, (364547/1000000)⟩, ⟨478, true, (257961/1000000)⟩, ⟨467, true, (215627/1000000)⟩, ⟨146, true, (419961/1000000)⟩, ⟨578, true, (169437/500000)⟩, ⟨567, true, (499/2000)⟩, ⟨127, false, (302823/1000000)⟩, ⟨456, true, (86697/500000)⟩, ⟨179, true, (34533/250000)⟩, ⟨134, false, (50723/62500)⟩, ⟨123, true, (69769/250000)⟩, ⟨125, true, (540199/1000000)⟩, ⟨89, true, (588073/1000000)⟩, ⟨49, true, (408589/1000000)⟩, ⟨45, true, (379631/1000000)⟩, ⟨39, true, (58311/100000)⟩, ⟨28, true, (212419/500000)⟩, ⟨379, true, (193487/1000000)⟩, ⟨479, true, (201649/1000000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 42, 48, 49, 54, 55, 56, 58, 63, 64, 65, 66, 69, 70, 71, 72, 73, 75, 77, 83, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 143, [88, 42, 87, 39, 36], ⟨67, true, (181671/1000000)⟩⟩, ⟨.polynomial 144, [89, 42, 88, 39, 37], ⟨78, true, (46623/200000)⟩⟩, ⟨.polynomial 145, [90, 37, 89, 57, 38], ⟨79, true, (122079/1000000)⟩⟩, ⟨.polynomial 129, [56, 20, 6, 32, 65], ⟨48, true, (89417/250000)⟩⟩, ⟨.polynomial 20, [35, 86, 88, 32, 75], ⟨568, true, (5071/25000)⟩⟩, ⟨.polynomial 88, [8, 87, 89, 32, 76], ⟨168, true, (31089/200000)⟩⟩, ⟨.polynomial 130, [90, 30, 55, 88, 77], ⟨689, true, (21173/100000)⟩⟩, ⟨.polynomial 131, [36, 1, 89, 24, 69], ⟨468, true, (118453/1000000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (118453/1000000)⟩, ⟨689, true, (21173/100000)⟩, ⟨168, true, (31089/200000)⟩, ⟨568, true, (5071/25000)⟩, ⟨48, true, (89417/250000)⟩, ⟨79, true, (122079/1000000)⟩, ⟨78, true, (46623/200000)⟩, ⟨67, true, (181671/1000000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 132, [38, 16, 28, 42, 21, 59, 77], ⟨249, true, (95509/200000)⟩⟩, ⟨.polynomial 155, [26, 43, 36, 60, 38, 65, 74], ⟨124, true, (11967/20000)⟩⟩, ⟨.polynomial 90, [35, 18, 34, 97, 91, 41, 82], ⟨789, true, (268663/1000000)⟩⟩, ⟨.polynomial 91, [32, 19, 65, 62, 31, 98, 80], ⟨479, true, (26473/125000)⟩⟩, ⟨.polynomial 23, [92, 61, 90, 8, 32, 96, 80], ⟨469, true, (17917/62500)⟩⟩, ⟨.polynomial 156, [46, 94, 100, 26, 13, 20, 83], ⟨357, true, (333597/1000000)⟩⟩, ⟨.polynomial 29, [65, 95, 101, 5, 102, 21, 84], ⟨457, true, (25469/125000)⟩⟩, ⟨.polynomial 29, [66, 96, 102, 6, 103, 22, 51], ⟨29, true, (431791/1000000)⟩⟩]
def state65 : List Endpoint := [⟨29, true, (431791/1000000)⟩, ⟨457, true, (25469/125000)⟩, ⟨357, true, (333597/1000000)⟩, ⟨469, true, (17917/62500)⟩, ⟨479, true, (26473/125000)⟩, ⟨789, true, (268663/1000000)⟩, ⟨124, true, (11967/20000)⟩, ⟨249, true, (95509/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 29, [52, 86, 67, 97, 104, 23, 103], ⟨249, false, (26557/40000)⟩⟩, ⟨.polynomial 97, [73, 98, 103, 24, 104, 43, 87], ⟨157, true, (37009/250000)⟩⟩, ⟨.polynomial 134, [105, 42, 16, 25, 49, 99, 88], ⟨578, true, (172227/500000)⟩⟩, ⟨.polynomial 30, [94, 43, 92, 10, 36, 100, 80], ⟨478, true, (260201/1000000)⟩⟩, ⟨.polynomial 157, [34, 98, 70, 22, 4, 100, 3], ⟨36, true, (175053/1000000)⟩⟩, ⟨.polynomial 31, [103, 73, 105, 34, 74, 99, 79], ⟨26, true, (123689/500000)⟩⟩, ⟨.polynomial 158, [73, 76, 109, 42, 110, 28, 58], ⟨39, true, (36819/62500)⟩⟩, ⟨.polynomial 101, [42, 106, 71, 103, 70, 67, 45], ⟨235, true, (59139/200000)⟩⟩]
def state66 : List Endpoint := [⟨235, true, (59139/200000)⟩, ⟨39, true, (36819/62500)⟩, ⟨26, true, (123689/500000)⟩, ⟨36, true, (175053/1000000)⟩, ⟨478, true, (260201/1000000)⟩, ⟨578, true, (172227/500000)⟩, ⟨157, true, (37009/250000)⟩, ⟨249, false, (26557/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 159, [77, 12, 48, 112, 8, 4, 88], ⟨247, true, (327751/1000000)⟩⟩, ⟨.polynomial 146, [78, 70, 49, 111, 9, 98, 89], ⟨127, true, (196167/1000000)⟩⟩, ⟨.polynomial 147, [58, 71, 44, 112, 3, 99, 90], ⟨137, true, (8973/50000)⟩⟩, ⟨.polynomial 103, [108, 30, 24, 54, 11, 100, 84], ⟨27, true, (210039/1000000)⟩⟩, ⟨.polynomial 104, [63, 55, 109, 44, 35, 101, 85], ⟨257, true, (218647/1000000)⟩⟩, ⟨.polynomial 35, [59, 44, 19, 107, 76, 16, 75], ⟨269, true, (304641/1000000)⟩⟩, ⟨.polynomial 39, [60, 75, 53, 111, 77, 18, 93], ⟨379, true, (197767/1000000)⟩⟩, ⟨.polynomial 41, [9, 115, 113], ⟨28, true, (216689/500000)⟩⟩]
def state67 : List Endpoint := [⟨28, true, (216689/500000)⟩, ⟨379, true, (197767/1000000)⟩, ⟨269, true, (304641/1000000)⟩, ⟨257, true, (218647/1000000)⟩, ⟨27, true, (210039/1000000)⟩, ⟨137, true, (8973/50000)⟩, ⟨127, true, (196167/1000000)⟩, ⟨247, true, (327751/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨28, true, (216689/500000)⟩, ⟨379, true, (197767/1000000)⟩, ⟨269, true, (304641/1000000)⟩, ⟨257, true, (218647/1000000)⟩, ⟨27, true, (210039/1000000)⟩, ⟨137, true, (8973/50000)⟩, ⟨127, true, (196167/1000000)⟩, ⟨247, true, (327751/1000000)⟩, ⟨235, true, (59139/200000)⟩, ⟨26, true, (123689/500000)⟩, ⟨36, true, (175053/1000000)⟩, ⟨478, true, (260201/1000000)⟩, ⟨578, true, (172227/500000)⟩, ⟨157, true, (37009/250000)⟩, ⟨29, true, (431791/1000000)⟩, ⟨457, true, (25469/125000)⟩, ⟨357, true, (333597/1000000)⟩, ⟨469, true, (17917/62500)⟩, ⟨479, true, (26473/125000)⟩, ⟨789, true, (268663/1000000)⟩, ⟨468, true, (118453/1000000)⟩, ⟨689, true, (21173/100000)⟩, ⟨168, true, (31089/200000)⟩, ⟨568, true, (5071/25000)⟩, ⟨48, true, (89417/250000)⟩, ⟨79, true, (122079/1000000)⟩, ⟨78, true, (46623/200000)⟩, ⟨67, true, (181671/1000000)⟩, ⟨37, true, (9089/31250)⟩, ⟨256, true, (102523/500000)⟩, ⟨236, true, (23697/250000)⟩, ⟨18, true, (128991/500000)⟩, ⟨589, true, (203341/1000000)⟩, ⟨569, true, (205709/1000000)⟩, ⟨359, true, (12307/50000)⟩, ⟨345, true, (164219/1000000)⟩, ⟨245, true, (276859/1000000)⟩, ⟨489, true, (191381/1000000)⟩, ⟨136, true, (182389/1000000)⟩, ⟨457, false, (29763/125000)⟩, ⟨126, true, (364547/1000000)⟩, ⟨146, true, (419961/1000000)⟩, ⟨567, true, (499/2000)⟩, ⟨127, false, (302823/1000000)⟩, ⟨179, true, (34533/250000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨359, false, (260151/500000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨14, false, (128807/250000)⟩, ⟨45, false, (1302182833/2500000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 68, 69, 72, 74, 75, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 136, [28, 76, 16], ⟨35, true, (143489/200000)⟩⟩, ⟨.polynomial 43, [11, 74, 69], ⟨38, true, (361053/1000000)⟩⟩, ⟨.polynomial 44, [30, 27, 3], ⟨39, true, (305347/500000)⟩⟩, ⟨.polynomial 45, [80, 79, 18], ⟨45, true, (48719/125000)⟩⟩, ⟨.polynomial 46, [81, 29, 22], ⟨49, true, (426863/1000000)⟩⟩, ⟨.polynomial 148, [81, 32, 47], ⟨56, true, (524171/1000000)⟩⟩, ⟨.polynomial 108, [82, 32, 18], ⟨58, true, (670569/1000000)⟩⟩, ⟨.polynomial 47, [33, 32, 26], ⟨89, true, (623857/1000000)⟩⟩]
def state68 : List Endpoint := [⟨89, true, (623857/1000000)⟩, ⟨58, true, (670569/1000000)⟩, ⟨56, true, (524171/1000000)⟩, ⟨49, true, (426863/1000000)⟩, ⟨45, true, (48719/125000)⟩, ⟨39, true, (305347/500000)⟩, ⟨38, true, (361053/1000000)⟩, ⟨35, true, (143489/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 149, [38, 80, 77], ⟨234, true, (70197/250000)⟩⟩, ⟨.polynomial 110, [81, 80, 29], ⟨248, true, (304453/1000000)⟩⟩, ⟨.polynomial 150, [13, 16, 23], ⟨125, true, (11257/20000)⟩⟩, ⟨.polynomial 48, [40, 82, 34], ⟨258, true, (250443/500000)⟩⟩, ⟨.polynomial 111, [52, 83, 34], ⟨128, true, (9578/15625)⟩⟩, ⟨.polynomial 160, [56, 0, 75], ⟨278, true, (403169/1000000)⟩⟩, ⟨.polynomial 49, [20, 84, 58], ⟨129, true, (427299/1000000)⟩⟩, ⟨.polynomial 50, [86, 17, 36], ⟨289, true, (609371/1000000)⟩⟩]
def state69 : List Endpoint := [⟨289, true, (609371/1000000)⟩, ⟨129, true, (427299/1000000)⟩, ⟨278, true, (403169/1000000)⟩, ⟨128, true, (9578/15625)⟩, ⟨258, true, (250443/500000)⟩, ⟨125, true, (11257/20000)⟩, ⟨248, true, (304453/1000000)⟩, ⟨234, true, (70197/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 161, [85, 54, 57], ⟨134, true, (13907/20000)⟩⟩, ⟨.polynomial 51, [86, 84, 34], ⟨349, true, (14771/31250)⟩⟩, ⟨.polynomial 137, [34, 23, 31], ⟨135, true, (661093/1000000)⟩⟩, ⟨.polynomial 52, [24, 20, 63], ⟨139, true, (515359/1000000)⟩⟩, ⟨.polynomial 53, [88, 87, 41], ⟨389, true, (39773/100000)⟩⟩, ⟨.polynomial 54, [85, 32, 83], ⟨148, true, (446201/1000000)⟩⟩, ⟨.polynomial 138, [18, 77], ⟨145, true, (38691/200000)⟩⟩, ⟨.polynomial 117, [2, 71], ⟨358, true, (97721/500000)⟩⟩]
def state70 : List Endpoint := [⟨358, true, (97721/500000)⟩, ⟨145, true, (38691/200000)⟩, ⟨148, true, (446201/1000000)⟩, ⟨389, true, (39773/100000)⟩, ⟨139, true, (515359/1000000)⟩, ⟨135, true, (661093/1000000)⟩, ⟨349, true, (14771/31250)⟩, ⟨134, true, (13907/20000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 58, [15], ⟨123, true, (70197/250000)⟩⟩, ⟨.polynomial 60, [2], ⟨134, false, (161309/200000)⟩⟩, ⟨.polynomial 60, [9], ⟨145, false, (6093/20000)⟩⟩, ⟨.polynomial 139, [62], ⟨135, false, (835781/1000000)⟩⟩, ⟨.polynomial 139, [9], ⟨345, false, (338907/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [90, 32, 105, 33, 103, 14, 92], ⟨179, true, (69829/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [90, 101, 103, 39, 23, 18], ⟨568, true, (41891/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [91, 102, 104, 40, 106, 37, 93], ⟨167, true, (55723/500000)⟩⟩]
def state71 : List Endpoint := [⟨167, true, (55723/500000)⟩, ⟨568, true, (41891/200000)⟩, ⟨179, true, (69829/500000)⟩, ⟨345, false, (338907/1000000)⟩, ⟨135, false, (835781/1000000)⟩, ⟨145, false, (6093/20000)⟩, ⟨134, false, (161309/200000)⟩, ⟨123, true, (70197/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [92, 103, 105, 41, 63, 19], ⟨168, true, (155729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [93, 104, 106, 42, 25, 17], ⟨689, true, (441/2000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [93, 104, 59, 38, 34, 87], ⟨78, false, (173193/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,5, false⟩, [94, 105, 60, 39, 34, 43, 69], ⟨357, true, (172497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,6, true⟩, [95, 106, 61, 40, 30, 65, 69], ⟨567, true, (264139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 5,8, true⟩, [96, 107, 62, 41, 30, 25, 69], ⟨578, true, (180721/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [95, 106, 111, 48, 116, 21, 16], ⟨146, true, (213397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [96, 107, 112, 49, 34, 21, 76], ⟨469, true, (73963/250000)⟩⟩]
def state72 : List Endpoint := [⟨469, true, (73963/250000)⟩, ⟨146, true, (213397/500000)⟩, ⟨578, true, (180721/500000)⟩, ⟨567, true, (264139/1000000)⟩, ⟨357, true, (172497/500000)⟩, ⟨78, false, (173193/500000)⟩, ⟨689, true, (441/2000)⟩, ⟨168, true, (155729/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [96, 55, 116, 117, 113, 60, 9], ⟨678, true, (118337/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,8, true⟩, [92, 8, 112, 81, 31, 19], ⟨468, true, (119257/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [92, 12, 112, 48, 33, 25, 24], ⟨347, true, (421261/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [93, 13, 113, 49, 73, 81, 110], ⟨367, true, (54393/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,6, true⟩, [94, 14, 114, 50, 116, 5, 4], ⟨467, true, (27949/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 4,8, true⟩, [95, 15, 115, 51, 35, 23, 82], ⟨478, true, (33023/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [20, 7, 84, 115, 37, 21], ⟨236, true, (95873/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [21, 8, 85, 116, 21], ⟨146, false, (132789/250000)⟩⟩]
def state73 : List Endpoint := [⟨146, false, (132789/250000)⟩, ⟨236, true, (95873/1000000)⟩, ⟨478, true, (33023/125000)⟩, ⟨467, true, (27949/125000)⟩, ⟨367, true, (54393/500000)⟩, ⟨347, true, (421261/1000000)⟩, ⟨468, true, (119257/1000000)⟩, ⟨678, true, (118337/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨146, false, (132789/250000)⟩, ⟨236, true, (95873/1000000)⟩, ⟨478, true, (33023/125000)⟩, ⟨467, true, (27949/125000)⟩, ⟨367, true, (54393/500000)⟩, ⟨347, true, (421261/1000000)⟩, ⟨468, true, (119257/1000000)⟩, ⟨678, true, (118337/1000000)⟩, ⟨469, true, (73963/250000)⟩, ⟨146, true, (213397/500000)⟩, ⟨578, true, (180721/500000)⟩, ⟨567, true, (264139/1000000)⟩, ⟨357, true, (172497/500000)⟩, ⟨78, false, (173193/500000)⟩, ⟨689, true, (441/2000)⟩, ⟨168, true, (155729/1000000)⟩, ⟨167, true, (55723/500000)⟩, ⟨568, true, (41891/200000)⟩, ⟨179, true, (69829/500000)⟩, ⟨345, false, (338907/1000000)⟩, ⟨135, false, (835781/1000000)⟩, ⟨145, false, (6093/20000)⟩, ⟨134, false, (161309/200000)⟩, ⟨123, true, (70197/250000)⟩, ⟨358, true, (97721/500000)⟩, ⟨145, true, (38691/200000)⟩, ⟨139, true, (515359/1000000)⟩, ⟨134, true, (13907/20000)⟩, ⟨129, true, (427299/1000000)⟩, ⟨278, true, (403169/1000000)⟩, ⟨128, true, (9578/15625)⟩, ⟨125, true, (11257/20000)⟩, ⟨234, true, (70197/250000)⟩, ⟨89, true, (623857/1000000)⟩, ⟨49, true, (426863/1000000)⟩, ⟨45, true, (48719/125000)⟩, ⟨39, true, (305347/500000)⟩, ⟨38, true, (361053/1000000)⟩, ⟨28, true, (216689/500000)⟩, ⟨379, true, (197767/1000000)⟩, ⟨269, true, (304641/1000000)⟩, ⟨257, true, (218647/1000000)⟩, ⟨137, true, (8973/50000)⟩, ⟨127, true, (196167/1000000)⟩, ⟨247, true, (327751/1000000)⟩, ⟨157, true, (37009/250000)⟩, ⟨29, true, (431791/1000000)⟩, ⟨479, true, (26473/125000)⟩, ⟨789, true, (268663/1000000)⟩, ⟨48, true, (89417/250000)⟩, ⟨78, true, (46623/200000)⟩, ⟨37, true, (9089/31250)⟩, ⟨256, true, (102523/500000)⟩, ⟨569, true, (205709/1000000)⟩, ⟨245, true, (276859/1000000)⟩, ⟨457, false, (29763/125000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 33, 34, 35, 37, 39, 40, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 61, 62, 66, 67, 72, 74, 76, 77, 81, 84, 87, 93, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [22, 72, 42, 5, 32, 23], ⟨237, true, (209133/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [23, 73, 43, 6, 23], ⟨347, false, (106817/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [0, 5, 6, 79, 21, 57], ⟨456, false, (63081/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 3,1, true⟩, [62, 11, 78, 80, 30, 29], ⟨136, true, (92007/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 5,1, true⟩, [63, 12, 79, 81, 24, 25, 75], ⟨156, false, (613891/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,3, false⟩, [63, 19, 80, 81, 42, 41], ⟨36, true, (178771/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,1, true⟩, [64, 20, 81, 82, 29, 36, 34], ⟨126, true, (46107/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [65, 21, 82, 83, 6, 36, 85], ⟨267, true, (200717/1000000)⟩⟩]
def state74 : List Endpoint := [⟨267, true, (200717/1000000)⟩, ⟨126, true, (46107/125000)⟩, ⟨36, true, (178771/1000000)⟩, ⟨156, false, (613891/1000000)⟩, ⟨136, true, (92007/500000)⟩, ⟨456, false, (63081/250000)⟩, ⟨347, false, (106817/200000)⟩, ⟨237, true, (209133/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [8, 24, 11, 80, 29, 5], ⟨457, false, (14473/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 25, 12, 81, 82, 80, 62], ⟨579, true, (56367/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,1, true⟩, [5, 26, 21, 55, 35, 10], ⟨147, false, (17107/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,2, false⟩, [68, 59, 29, 81, 97, 49, 57], ⟨27, true, (212623/1000000)⟩⟩, ⟨.polynomial 119, [0, 95, 53], ⟨25, true, (52427/100000)⟩⟩, ⟨.polynomial 121, [64, 96, 25], ⟨35, true, (364421/500000)⟩⟩, ⟨.polynomial 1, [8, 95, 90], ⟨38, true, (364771/1000000)⟩⟩, ⟨.polynomial 65, [98, 65, 25], ⟨58, true, (687557/1000000)⟩⟩]
def state75 : List Endpoint := [⟨58, true, (687557/1000000)⟩, ⟨38, true, (364771/1000000)⟩, ⟨35, true, (364421/500000)⟩, ⟨25, true, (52427/100000)⟩, ⟨27, true, (212623/1000000)⟩, ⟨147, false, (17107/100000)⟩, ⟨579, true, (56367/500000)⟩, ⟨457, false, (14473/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 151, [17, 96, 93], ⟨234, true, (281873/1000000)⟩⟩, ⟨.polynomial 66, [97, 96, 23], ⟨248, true, (305257/1000000)⟩⟩, ⟨.polynomial 67, [70, 97, 35], ⟨258, true, (507501/1000000)⟩⟩, ⟨.polynomial 3, [12, 98, 34], ⟨128, true, (123517/200000)⟩⟩, ⟨.polynomial 68, [63, 98, 38], ⟨129, true, (17153/40000)⟩⟩, ⟨.polynomial 69, [13, 100, 28], ⟨278, true, (206027/500000)⟩⟩, ⟨.polynomial 70, [101, 62, 36], ⟨289, true, (618141/1000000)⟩⟩, ⟨.polynomial 152, [100, 19, 32], ⟨134, true, (10997/15625)⟩⟩]
def state76 : List Endpoint := [⟨134, true, (10997/15625)⟩, ⟨289, true, (618141/1000000)⟩, ⟨278, true, (206027/500000)⟩, ⟨129, true, (17153/40000)⟩, ⟨128, true, (123517/200000)⟩, ⟨258, true, (507501/1000000)⟩, ⟨248, true, (305257/1000000)⟩, ⟨234, true, (281873/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨134, true, (10997/15625)⟩, ⟨289, true, (618141/1000000)⟩, ⟨278, true, (206027/500000)⟩, ⟨129, true, (17153/40000)⟩, ⟨128, true, (123517/200000)⟩, ⟨258, true, (507501/1000000)⟩, ⟨248, true, (305257/1000000)⟩, ⟨234, true, (281873/1000000)⟩, ⟨58, true, (687557/1000000)⟩, ⟨38, true, (364771/1000000)⟩, ⟨35, true, (364421/500000)⟩, ⟨25, true, (52427/100000)⟩, ⟨147, false, (17107/100000)⟩, ⟨579, true, (56367/500000)⟩, ⟨457, false, (14473/62500)⟩, ⟨126, true, (46107/125000)⟩, ⟨136, true, (92007/500000)⟩, ⟨478, true, (33023/125000)⟩, ⟨467, true, (27949/125000)⟩, ⟨367, true, (54393/500000)⟩, ⟨469, true, (73963/250000)⟩, ⟨578, true, (180721/500000)⟩, ⟨357, true, (172497/500000)⟩, ⟨78, false, (173193/500000)⟩, ⟨689, true, (441/2000)⟩, ⟨167, true, (55723/500000)⟩, ⟨179, true, (69829/500000)⟩, ⟨145, false, (6093/20000)⟩, ⟨134, false, (161309/200000)⟩, ⟨123, true, (70197/250000)⟩, ⟨358, true, (97721/500000)⟩, ⟨145, true, (38691/200000)⟩, ⟨125, true, (11257/20000)⟩, ⟨89, true, (623857/1000000)⟩, ⟨49, true, (426863/1000000)⟩, ⟨45, true, (48719/125000)⟩, ⟨39, true, (305347/500000)⟩, ⟨28, true, (216689/500000)⟩, ⟨379, true, (197767/1000000)⟩, ⟨137, true, (8973/50000)⟩, ⟨247, true, (327751/1000000)⟩, ⟨157, true, (37009/250000)⟩, ⟨29, true, (431791/1000000)⟩, ⟨479, true, (26473/125000)⟩, ⟨48, true, (89417/250000)⟩, ⟨245, true, (276859/1000000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨349, false, (30594355779/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨128, false, (5824392569/7812500000)⟩, ⟨124, false, (410629/500000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 20, 26, 27, 28, 32, 34, 36, 37, 38, 40, 42, 45, 46, 47, 48, 49, 55, 57, 58, 59, 60, 62, 63, 66, 68, 69, 70, 71, 73, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 152, [28, 67, 16], ⟨146, false, (529531/1000000)⟩⟩, ⟨.polynomial 123, [68, 20, 19], ⟨347, true, (212689/500000)⟩⟩, ⟨.polynomial 4, [69, 67, 22], ⟨349, true, (120463/250000)⟩⟩, ⟨.polynomial 140, [25, 42, 44], ⟨135, true, (67249/100000)⟩⟩, ⟨.polynomial 72, [43, 42, 30], ⟨139, true, (103377/200000)⟩⟩, ⟨.polynomial 141, [71, 70, 29], ⟨389, true, (813/2000)⟩⟩, ⟨.polynomial 162, [68, 24, 31], ⟨146, true, (214019/500000)⟩⟩, ⟨.polynomial 74, [69, 24, 67], ⟨148, true, (56273/125000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (56273/125000)⟩, ⟨146, true, (214019/500000)⟩, ⟨389, true, (813/2000)⟩, ⟨139, true, (103377/200000)⟩, ⟨135, true, (67249/100000)⟩, ⟨349, true, (120463/250000)⟩, ⟨347, true, (212689/500000)⟩, ⟨146, false, (529531/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 163, [45, 42, 50, 52, 61], ⟨24, true, (431591/1000000)⟩⟩, ⟨.polynomial 78, [16, 4, 38, 6, 37], ⟨239, true, (43549/125000)⟩⟩, ⟨.polynomial 11, [10, 75, 77, 5, 59], ⟨136, true, (185531/1000000)⟩⟩, ⟨.polynomial 164, [70, 25, 84, 56, 46], ⟨257, false, (32983/100000)⟩⟩, ⟨.polynomial 125, [23, 76, 47, 17, 66], ⟨245, true, (295361/1000000)⟩⟩, ⟨.polynomial 126, [23, 77, 48, 43, 67], ⟨345, true, (172451/1000000)⟩⟩, ⟨.polynomial 80, [49, 75, 60, 77, 41], ⟨59, true, (160783/1000000)⟩⟩, ⟨.polynomial 81, [2, 76, 47, 78, 42], ⟨259, true, (8187/31250)⟩⟩]
def state78 : List Endpoint := [⟨259, true, (8187/31250)⟩, ⟨59, true, (160783/1000000)⟩, ⟨345, true, (172451/1000000)⟩, ⟨245, true, (295361/1000000)⟩, ⟨257, false, (32983/100000)⟩, ⟨136, true, (185531/1000000)⟩, ⟨239, true, (43549/125000)⟩, ⟨24, true, (431591/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 13, [2, 77, 12, 79, 43], ⟨359, true, (257933/1000000)⟩⟩, ⟨.polynomial 83, [93, 9, 92, 21, 69], ⟨18, true, (130393/500000)⟩⟩, ⟨.polynomial 154, [88, 7, 33, 85, 17], ⟨236, true, (19473/200000)⟩⟩, ⟨.polynomial 87, [93, 41, 92, 17, 33], ⟨37, true, (309389/1000000)⟩⟩, ⟨.polynomial 165, [94, 61, 93, 82, 34], ⟨17, true, (48401/500000)⟩⟩, ⟨.polynomial 144, [95, 42, 94, 38, 35], ⟨78, true, (251257/1000000)⟩⟩, ⟨.polynomial 145, [96, 35, 95, 65, 36], ⟨79, true, (130329/1000000)⟩⟩, ⟨.polynomial 129, [60, 15, 5, 29, 74], ⟨48, true, (14739/40000)⟩⟩]
def state79 : List Endpoint := [⟨48, true, (14739/40000)⟩, ⟨79, true, (130329/1000000)⟩, ⟨78, true, (251257/1000000)⟩, ⟨17, true, (48401/500000)⟩, ⟨37, true, (309389/1000000)⟩, ⟨236, true, (19473/200000)⟩, ⟨18, true, (130393/500000)⟩, ⟨359, true, (257933/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨48, true, (14739/40000)⟩, ⟨79, true, (130329/1000000)⟩, ⟨78, true, (251257/1000000)⟩, ⟨17, true, (48401/500000)⟩, ⟨37, true, (309389/1000000)⟩, ⟨236, true, (19473/200000)⟩, ⟨18, true, (130393/500000)⟩, ⟨359, true, (257933/1000000)⟩, ⟨259, true, (8187/31250)⟩, ⟨59, true, (160783/1000000)⟩, ⟨257, false, (32983/100000)⟩, ⟨239, true, (43549/125000)⟩, ⟨24, true, (431591/1000000)⟩, ⟨148, true, (56273/125000)⟩, ⟨146, true, (214019/500000)⟩, ⟨389, true, (813/2000)⟩, ⟨349, true, (120463/250000)⟩, ⟨289, true, (618141/1000000)⟩, ⟨278, true, (206027/500000)⟩, ⟨129, true, (17153/40000)⟩, ⟨128, true, (123517/200000)⟩, ⟨248, true, (305257/1000000)⟩, ⟨234, true, (281873/1000000)⟩, ⟨58, true, (687557/1000000)⟩, ⟨38, true, (364771/1000000)⟩, ⟨35, true, (364421/500000)⟩, ⟨25, true, (52427/100000)⟩, ⟨147, false, (17107/100000)⟩, ⟨579, true, (56367/500000)⟩, ⟨457, false, (14473/62500)⟩, ⟨78, false, (173193/500000)⟩, ⟨179, true, (69829/500000)⟩, ⟨145, true, (38691/200000)⟩, ⟨89, true, (623857/1000000)⟩, ⟨49, true, (426863/1000000)⟩, ⟨45, true, (48719/125000)⟩, ⟨39, true, (305347/500000)⟩, ⟨28, true, (216689/500000)⟩, ⟨247, true, (327751/1000000)⟩, ⟨29, true, (431791/1000000)⟩, ⟨15, true, (136943/1000000)⟩, ⟨189, false, (132154399043/200000000000)⟩, ⟨389, false, (25275918787/50000000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨89, false, (1258339783/1600000000)⟩, ⟨58, false, (667810811/800000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨35, false, (431551/500000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 21, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 47, 50, 55, 57, 58, 59, 60, 61, 64, 66, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 166, [0, 59, 61, 21, 49], ⟨468, true, (120463/1000000)⟩⟩, ⟨.polynomial 167, [37, 59, 2, 12, 49], ⟨379, true, (202541/1000000)⟩⟩, ⟨.polynomial 132, [24, 11, 18, 28, 13, 37, 49], ⟨249, true, (502521/1000000)⟩⟩, ⟨.polynomial 155, [16, 29, 23, 38, 24, 43, 48], ⟨124, true, (155291/250000)⟩⟩, ⟨.polynomial 168, [32, 41, 62, 27, 12, 6, 48], ⟨257, true, (56781/250000)⟩⟩, ⟨.polynomial 23, [62, 38, 60, 5, 21, 66, 51], ⟨469, true, (298023/1000000)⟩⟩, ⟨.polynomial 169, [57, 45, 24, 68, 26, 7, 50], ⟨127, true, (12633/62500)⟩⟩, ⟨.polynomial 170, [39, 65, 59, 45, 61, 0, 17], ⟨149, true, (203953/1000000)⟩⟩]
def state80 : List Endpoint := [⟨149, true, (203953/1000000)⟩, ⟨127, true, (12633/62500)⟩, ⟨469, true, (298023/1000000)⟩, ⟨257, true, (56781/250000)⟩, ⟨124, true, (155291/250000)⟩, ⟨249, true, (502521/1000000)⟩, ⟨379, true, (202541/1000000)⟩, ⟨468, true, (120463/1000000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 156, [33, 66, 71, 19, 12, 16, 56], ⟨357, true, (359179/1000000)⟩⟩, ⟨.polynomial 29, [44, 67, 72, 6, 73, 17, 57], ⟨457, true, (212739/1000000)⟩⟩, ⟨.polynomial 29, [45, 68, 73, 7, 74, 18, 39], ⟨29, true, (463561/1000000)⟩⟩, ⟨.polynomial 29, [40, 59, 46, 69, 75, 19, 74], ⟨249, false, (604679/1000000)⟩⟩, ⟨.polynomial 29, [41, 60, 47, 70, 75, 9, 20], ⟨47, false, (25853/200000)⟩⟩, ⟨.polynomial 97, [53, 71, 16, 21, 76, 32, 61], ⟨157, true, (30907/200000)⟩⟩, ⟨.polynomial 171, [44, 57, 65, 3, 20, 72, 31], ⟨17, false, (7799/40000)⟩⟩, ⟨.polynomial 30, [68, 32, 66, 12, 28, 73, 58], ⟨478, true, (16833/62500)⟩⟩]
def state81 : List Endpoint := [⟨478, true, (16833/62500)⟩, ⟨17, false, (7799/40000)⟩, ⟨157, true, (30907/200000)⟩, ⟨47, false, (25853/200000)⟩, ⟨249, false, (604679/1000000)⟩, ⟨29, true, (463561/1000000)⟩, ⟨457, true, (212739/1000000)⟩, ⟨357, true, (359179/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 157, [28, 71, 50, 21, 5, 73, 4], ⟨36, true, (25801/125000)⟩⟩, ⟨.polynomial 172, [13, 72, 9, 22, 36, 74, 5], ⟨136, true, (194329/1000000)⟩⟩, ⟨.polynomial 31, [77, 54, 79, 29, 55, 73, 60], ⟨26, true, (256171/1000000)⟩⟩, ⟨.polynomial 158, [54, 17, 82, 35, 83, 26, 48], ⟨39, true, (638001/1000000)⟩⟩, ⟨.polynomial 173, [19, 0, 81, 36, 20, 75, 62], ⟨46, true, (308467/1000000)⟩⟩, ⟨.polynomial 146, [58, 52, 38, 24, 10, 72, 65], ⟨127, true, (103929/500000)⟩⟩, ⟨.polynomial 147, [46, 53, 37, 25, 2, 73, 66], ⟨137, true, (190253/1000000)⟩⟩, ⟨.polynomial 103, [81, 29, 24, 43, 12, 74, 64], ⟨27, true, (111879/500000)⟩⟩]
def state82 : List Endpoint := [⟨27, true, (111879/500000)⟩, ⟨137, true, (190253/1000000)⟩, ⟨127, true, (103929/500000)⟩, ⟨46, true, (308467/1000000)⟩, ⟨39, true, (638001/1000000)⟩, ⟨26, true, (256171/1000000)⟩, ⟨136, true, (194329/1000000)⟩, ⟨36, true, (25801/125000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨27, true, (111879/500000)⟩, ⟨137, true, (190253/1000000)⟩, ⟨127, true, (103929/500000)⟩, ⟨46, true, (308467/1000000)⟩, ⟨26, true, (256171/1000000)⟩, ⟨136, true, (194329/1000000)⟩, ⟨36, true, (25801/125000)⟩, ⟨478, true, (16833/62500)⟩, ⟨17, false, (7799/40000)⟩, ⟨157, true, (30907/200000)⟩, ⟨47, false, (25853/200000)⟩, ⟨457, true, (212739/1000000)⟩, ⟨357, true, (359179/1000000)⟩, ⟨469, true, (298023/1000000)⟩, ⟨257, true, (56781/250000)⟩, ⟨79, true, (130329/1000000)⟩, ⟨17, true, (48401/500000)⟩, ⟨236, true, (19473/200000)⟩, ⟨146, true, (214019/500000)⟩, ⟨147, false, (17107/100000)⟩, ⟨179, true, (69829/500000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨29, false, (252294169471/500000000000)⟩, ⟨28, false, (260067447197/500000000000)⟩, ⟨25, false, (133265121483/200000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15, 18, 19, 25, 27, 29, 38, 51, 55, 67, 70, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 174, [6, 3, 31], ⟨34, true, (4863/8000)⟩⟩, ⟨.polynomial 45, [39, 38, 12], ⟨45, true, (398739/1000000)⟩⟩, ⟨.polynomial 175, [12, 10, 21], ⟨14, false, (49531/100000)⟩⟩, ⟨.polynomial 149, [20, 37, 34], ⟨234, true, (56673/200000)⟩⟩, ⟨.polynomial 49, [6, 36, 24], ⟨129, true, (110129/250000)⟩⟩, ⟨.polynomial 161, [36, 10, 23], ⟨134, true, (715367/1000000)⟩⟩, ⟨.polynomial 51, [37, 35, 19], ⟨349, true, (484023/1000000)⟩⟩, ⟨.polynomial 137, [19, 8, 16], ⟨135, true, (703967/1000000)⟩⟩]
def state83 : List Endpoint := [⟨135, true, (703967/1000000)⟩, ⟨349, true, (484023/1000000)⟩, ⟨134, true, (715367/1000000)⟩, ⟨129, true, (110129/250000)⟩, ⟨234, true, (56673/200000)⟩, ⟨14, false, (49531/100000)⟩, ⟨45, true, (398739/1000000)⟩, ⟨34, true, (4863/8000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 138, [6, 5], ⟨145, true, (205679/1000000)⟩⟩, ⟨.polynomial 60, [0], ⟨134, false, (794321/1000000)⟩⟩, ⟨.polynomial 60, [4], ⟨145, false, (284633/1000000)⟩⟩, ⟨.polynomial 139, [3], ⟨345, false, (296033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [37, 26, 49, 12, 48, 7, 39], ⟨179, true, (141503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [37, 46, 48, 17, 29, 15, 39], ⟨167, true, (14277/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,4, false⟩, [37, 46, 29, 14, 13, 10, 7], ⟨347, true, (108039/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 3,6, false⟩, [38, 47, 30, 15, 21, 32, 44], ⟨367, true, (115029/1000000)⟩⟩]
def state84 : List Endpoint := [⟨367, true, (115029/1000000)⟩, ⟨347, true, (108039/250000)⟩, ⟨167, true, (14277/125000)⟩, ⟨179, true, (141503/1000000)⟩, ⟨345, false, (296033/1000000)⟩, ⟨145, false, (284633/1000000)⟩, ⟨134, false, (794321/1000000)⟩, ⟨145, true, (205679/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨367, true, (115029/1000000)⟩, ⟨347, true, (108039/250000)⟩, ⟨167, true, (14277/125000)⟩, ⟨179, true, (141503/1000000)⟩, ⟨345, false, (296033/1000000)⟩, ⟨145, false, (284633/1000000)⟩, ⟨134, false, (794321/1000000)⟩, ⟨349, true, (484023/1000000)⟩, ⟨134, true, (715367/1000000)⟩, ⟨234, true, (56673/200000)⟩, ⟨137, true, (190253/1000000)⟩, ⟨127, true, (103929/500000)⟩, ⟨36, true, (25801/125000)⟩, ⟨478, true, (16833/62500)⟩, ⟨457, true, (212739/1000000)⟩, ⟨129, false, (135604438217/250000000000)⟩, ⟨38, false, (46002860057/100000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 17, 18, 22, 23, 27, 37, 38, 44, 46, 47, 48, 51, 54] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [16, 18, 21, 12, 22, 1, 13], ⟨467, true, (240679/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,4, false⟩, [16, 4, 21, 12, 10, 9, 8], ⟨347, true, (434327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [8, 19, 12, 0, 8], ⟨347, false, (127767/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 20, 13, 1, 7, 8], ⟨457, false, (43779/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [10, 21, 14, 2, 10], ⟨147, false, (169741/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [2, 4, 5, 24, 9, 1], ⟨456, false, (215367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,1, true⟩, [3, 5, 6, 25, 12, 1], ⟨146, false, (501883/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [0, 9, 6, 24, 12, 1], ⟨457, false, (207023/1000000)⟩⟩]
def state85 : List Endpoint := [⟨457, false, (207023/1000000)⟩, ⟨146, false, (501883/1000000)⟩, ⟨456, false, (215367/1000000)⟩, ⟨147, false, (169741/1000000)⟩, ⟨457, false, (43779/200000)⟩, ⟨347, false, (127767/250000)⟩, ⟨347, true, (434327/1000000)⟩, ⟨467, true, (240679/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  exact false_of_endpoints (index := areaIndex (4,5,7))
    (l := 22) (u := 0) (low := (212739/1000000)) (high := (207023/1000000))
    hstate85 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmmmppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmppmpmm
