module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmmpmpm

/-! The scalar contradiction of the CR/FS route Rpmmmpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmpmm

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

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,5) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((84118721543/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-194851886949/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-39697408933/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5646576407/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-80812812561/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-84717504149/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17129639563/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-22545161889/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5052078903/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-28109251909/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨179, false, (147803307513/500000000000)⟩, ⟨158, false, (82338669241/100000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨145, false, (462959/1000000)⟩, ⟨359, false, (740913/1000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨135, false, (87583/100000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨347, false, (311383039693/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨128, false, (830982148267/1000000000000)⟩, ⟨127, false, (145504413811/250000000000)⟩, ⟨259, false, (740913/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨125, false, (51545859541/62500000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨248, false, (161980736169/250000000000)⟩, ⟨124, false, (437243/500000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨58, false, (86707764529/100000000000)⟩, ⟨15, false, (60371750147/100000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨35, false, (87583/100000)⟩, ⟨34, false, (3349324927/4000000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537041/1000000)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21922245379/62500000000)⟩, ⟨249, true, (374645484079/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨34, true, (11684417737/31250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (113293048821/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (29081179411/125000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (147803307513/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((147803307513/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (82338669241/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((82338669241/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (378482122917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((378482122917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (462959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((462959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (740913/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((740913/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (46358563599/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((46358563599/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (87583/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((87583/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (407348392677/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((407348392677/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (311383039693/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((311383039693/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92678855187/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92678855187/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (865083/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((865083/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (438890094589/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((438890094589/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (830982148267/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((830982148267/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (145504413811/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((145504413811/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (740913/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((740913/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25457450667/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25457450667/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51545859541/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51545859541/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (865083/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((865083/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (161980736169/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((161980736169/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (437243/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((437243/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (40577754621/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((40577754621/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (323959022859/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((323959022859/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (86707764529/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((86707764529/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (60371750147/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((60371750147/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (78241876957/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((78241876957/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (17587645883/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((17587645883/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (87583/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((87583/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3349324927/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3349324927/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (458443528933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((458443528933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (71515960949/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((71515960949/125000000000))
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
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (107321144813/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107321144813/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (537041/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-537041/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21922245379/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21922245379/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (374645484079/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-374645484079/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (537041/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-537041/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107288421461/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107288421461/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (11684417737/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-11684417737/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (113293048821/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-113293048821/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (29081179411/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-29081179411/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,5,9⟩
def clause : Clause := [[(-1,[12, 159]), (1,[15, 129]), (-1,[19, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,7,9⟩
def clause : Clause := [[(-1,[124, 179]), (1,[127, 149]), (-1,[129, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 2 6 8
def clause : Clause := [[(1,[26, 358]), (-1,[268, 35]), (-1,[68, 235]), (-1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(1,[46, 358]), (-1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 4 1 6 8
def clause : Clause := [[(1,[146, 358]), (-1,[168, 345]), (-1,[468, 135]), (-1,[148, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 5 0 3 6 8
def clause : Clause := [[(-1,[36, 458]), (-1,[368, 45]), (-1,[68, 345]), (1,[38, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 2 4 8
def clause : Clause := [[(1,[24, 578]), (-1,[248, 57]), (-1,[48, 257]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 4 5
def clause : Clause := [[(1,[34, 568]), (-1,[345, 68]), (-1,[45, 368]), (-1,[35, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 2 5 1 8
def clause : Clause := [[(-1,[125, 789]), (1,[158, 279]), (-1,[128, 579]), (-1,[258, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (8,4,5,0,2) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (124609/62500)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(1,[137, 189]), (-1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,3,4,5,9⟩
def clause : Clause := [[(-1,[346, 569]), (-1,[356, 469]), (1,[369, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,0,2,1,6⟩
def clause : Clause := [[(1,[28, 168]), (-1,[18, 268]), (-1,[68, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [[(1,[156, 79]), (-1,[169, 57]), (-1,[569, 17]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 9 3 4 1 7
def clause : Clause := [[(-1,[134, 79]), (-1,[147, 39]), (1,[137, 49]), (-1,[347, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 8 3 4 5 1
def clause : Clause := [[(-1,[345, 128]), (-1,[145, 238]), (-1,[135, 248]), (1,[134, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 5 6 2 4 1 9
def clause : Clause := [[(-1,[124, 569]), (-1,[149, 256]), (-1,[129, 456]), (1,[249, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(1,[245, 178]), (-1,[458, 127]), (-1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 6 8 0 2 4 5
def clause : Clause := [[(1,[24, 568]), (-1,[245, 68]), (-1,[45, 268]), (-1,[25, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 9 2 5 1 6
def clause : Clause := [[(-1,[125, 679]), (1,[156, 279]), (-1,[126, 579]), (-1,[256, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 3 5 1 6
def clause : Clause := [[(-1,[135, 679]), (1,[156, 379]), (-1,[136, 579]), (-1,[356, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(1,[56]), (-1,[68]), (-1,[58]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(-1,[124]), (1,[126]), (-1,[246]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(1,[156]), (1,[568]), (-1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (5,6,8,9)
def clause : Clause := [[(1,[568]), (-1,[589]), (1,[569]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.supportPent (2,0,1,9,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C101

namespace C102
def rel : Relation := Relation.supportPent (2,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def rel : Relation := Relation.supportPent (3,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (-1,[14, 347]), (1,[47, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 9 3 1 7 8
def clause : Clause := [[(1,[137, 89]), (-1,[178, 39]), (-1,[378, 19]), (-1,[138, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 2 1 0 3 4 9
def clause : Clause := [[(-1,[34, 129]), (-1,[349, 12]), (-1,[49, 123]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 4 9 0 2 6 8
def clause : Clause := [[(-1,[26, 489]), (-1,[268, 49]), (-1,[68, 249]), (1,[28, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 7 8 0 3 4 9
def clause : Clause := [[(-1,[34, 789]), (1,[349, 78]), (-1,[49, 378]), (-1,[39, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [[(1,[345, 369]), (-1,[346, 359]), (-1,[349, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 6 1 7 8 9
def clause : Clause := [[(1,[178, 269]), (-1,[789, 126]), (-1,[189, 267]), (-1,[179, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 5 2 1 8 9
def clause : Clause := [[(-1,[128, 359]), (-1,[189, 235]), (1,[289, 135]), (-1,[129, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 1 2 5 8 9
def clause : Clause := [[(-1,[258, 139]), (-1,[589, 123]), (1,[289, 135]), (-1,[259, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 5 7 0 2 1 9
def clause : Clause := [[(-1,[12, 579]), (-1,[129, 57]), (-1,[19, 257]), (1,[29, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 1 6 0 2 5 7
def clause : Clause := [[(-1,[25, 167]), (-1,[257, 16]), (-1,[57, 126]), (1,[27, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 6 7 0 5 1 9
def clause : Clause := [[(-1,[15, 679]), (-1,[159, 67]), (-1,[19, 567]), (1,[59, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 7 8 0 2 4 9
def clause : Clause := [[(-1,[24, 789]), (1,[249, 78]), (-1,[49, 278]), (-1,[29, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(-1,[25]), (1,[56]), (1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(-1,[125]), (1,[126]), (-1,[256]), (1,[156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨2,1,7,8,9⟩
def clause : Clause := [[(1,[127, 289]), (-1,[128, 279]), (-1,[129, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨1,0,3,7,8⟩
def clause : Clause := [[(-1,[13, 178]), (-1,[17, 138]), (1,[18, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨1,2,3,4,5⟩
def clause : Clause := [[(-1,[123, 145]), (1,[124, 135]), (-1,[125, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨6,0,2,5,8⟩
def clause : Clause := [[(1,[26, 568]), (-1,[56, 268]), (-1,[68, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(-1,[346, 568]), (-1,[356, 468]), (1,[368, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (-1,[567, 179]), (1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 4 3 1 7 9
def clause : Clause := [[(1,[137, 49]), (-1,[179, 34]), (-1,[379, 14]), (-1,[139, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 7 2 3 4 5
def clause : Clause := [[(-1,[234, 57]), (-1,[345, 27]), (1,[245, 37]), (-1,[235, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 2 6 4 5 1 8
def clause : Clause := [[(-1,[145, 268]), (-1,[158, 246]), (1,[148, 256]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (1,[135, 247]), (-1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 3 4 2 1 7 8
def clause : Clause := [[(-1,[127, 348]), (-1,[178, 234]), (1,[278, 134]), (-1,[128, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (1,[678, 134]), (-1,[178, 346]), (-1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 3 6 0 2 4 5
def clause : Clause := [[(-1,[24, 356]), (1,[245, 36]), (-1,[45, 236]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 3 6 2 4 5 1
def clause : Clause := [[(1,[245, 136]), (-1,[145, 236]), (-1,[125, 346]), (-1,[124, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 3 7 0 2 4 9
def clause : Clause := [[(-1,[24, 379]), (1,[249, 37]), (-1,[49, 237]), (-1,[29, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 3 7 2 1 8 9
def clause : Clause := [[(-1,[128, 379]), (-1,[189, 237]), (1,[289, 137]), (-1,[129, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 5 6 2 1 8 9
def clause : Clause := [[(-1,[128, 569]), (-1,[189, 256]), (1,[289, 156]), (-1,[129, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 5 7 2 4 1 6
def clause : Clause := [[(1,[124, 567]), (-1,[146, 257]), (-1,[126, 457]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 5 7 2 4 1 8
def clause : Clause := [[(1,[124, 578]), (-1,[148, 257]), (-1,[128, 457]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 6 7 0 2 4 9
def clause : Clause := [[(-1,[24, 679]), (1,[249, 67]), (-1,[49, 267]), (-1,[29, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 6 7 2 1 8 9
def clause : Clause := [[(-1,[128, 679]), (-1,[189, 267]), (1,[289, 167]), (-1,[129, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (1,[269]), (-1,[259]), (1,[569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨2,5,1,8,9⟩
def clause : Clause := [[(1,[125, 289]), (-1,[258, 129]), (-1,[259, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨5,2,3,4,7⟩
def clause : Clause := [[(-1,[235, 457]), (1,[245, 357]), (-1,[257, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨1,2,6,7,9⟩
def clause : Clause := [[(-1,[126, 179]), (1,[127, 169]), (-1,[129, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨6,0,5,1,9⟩
def clause : Clause := [[(-1,[56, 169]), (-1,[16, 569]), (1,[69, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (1,[256, 136]), (-1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨6,2,5,1,9⟩
def clause : Clause := [[(-1,[256, 169]), (-1,[126, 569]), (1,[269, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (-1,[267, 169]), (1,[269, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (-1,[467, 169]), (1,[469, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (-1,[17, 378]), (1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (1,[247, 137]), (-1,[127, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(-1,[237, 167]), (-1,[127, 367]), (1,[267, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (-1,[267, 179]), (1,[279, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.plucker ⟨8,0,2,6,7⟩
def clause : Clause := [[(1,[28, 678]), (-1,[68, 278]), (-1,[78, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.plucker ⟨9,0,5,1,6⟩
def clause : Clause := [[(1,[59, 169]), (-1,[19, 569]), (-1,[69, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.plucker ⟨9,2,3,4,1⟩
def clause : Clause := [[(-1,[239, 149]), (1,[249, 139]), (-1,[129, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.plucker ⟨9,2,4,1,6⟩
def clause : Clause := [[(1,[249, 169]), (-1,[129, 469]), (-1,[269, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

namespace C206
def rel : Relation := Relation.six 2 5 1 6 7 9
def clause : Clause := [[(1,[167, 259]), (-1,[679, 125]), (-1,[179, 256]), (-1,[169, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C206

namespace C207
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C207

namespace C208
def rel : Relation := Relation.six 2 6 3 1 7 9
def clause : Clause := [[(1,[137, 269]), (-1,[179, 236]), (-1,[379, 126]), (-1,[139, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C208

namespace C209
def rel : Relation := Relation.six 2 6 5 1 8 9
def clause : Clause := [[(1,[158, 269]), (-1,[189, 256]), (-1,[589, 126]), (-1,[159, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C209

namespace C210
def rel : Relation := Relation.six 2 9 0 3 4 5
def clause : Clause := [[(-1,[34, 259]), (-1,[345, 29]), (-1,[45, 239]), (1,[35, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C210

namespace C211
def rel : Relation := Relation.six 2 9 1 6 7 8
def clause : Clause := [[(1,[167, 289]), (-1,[678, 129]), (-1,[178, 269]), (-1,[168, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C211

namespace C212
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C212

namespace C213
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C213

namespace C214
def rel : Relation := Relation.six 3 1 5 6 7 9
def clause : Clause := [[(-1,[567, 139]), (-1,[679, 135]), (-1,[579, 136]), (1,[569, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C214

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause, C206.clause, C207.clause, C208.clause, C209.clause, C210.clause, C211.clause, C212.clause, C213.clause, C214.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.1
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 4 5 0 2 true (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (29/50) (38/125) (124609/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (29/50) (337171366997/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (337171366997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-337171366997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel true (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel true (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel true (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel true (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel true (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel false (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel false (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel false (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel false (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel false (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel false (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel true (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    (by rw [← C206.index_eq]; exact equation_clause hs C206.rel true (by decide) (by decide +kernel)),
    (by rw [← C207.index_eq]; exact equation_clause hs C207.rel true (by decide) (by decide +kernel)),
    (by rw [← C208.index_eq]; exact equation_clause hs C208.rel false (by decide) (by decide +kernel)),
    (by rw [← C209.index_eq]; exact equation_clause hs C209.rel true (by decide) (by decide +kernel)),
    (by rw [← C210.index_eq]; exact equation_clause hs C210.rel true (by decide) (by decide +kernel)),
    (by rw [← C211.index_eq]; exact equation_clause hs C211.rel false (by decide) (by decide +kernel)),
    (by rw [← C212.index_eq]; exact equation_clause hs C212.rel true (by decide) (by decide +kernel)),
    (by rw [← C213.index_eq]; exact equation_clause hs C213.rel false (by decide) (by decide +kernel)),
    (by rw [← C214.index_eq]; exact equation_clause hs C214.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 75, 62], ⟨25, true, (299293/1000000)⟩⟩, ⟨.polynomial 1, [30, 73, 60], ⟨26, false, (24133/62500)⟩⟩, ⟨.polynomial 2, [11, 57, 54], ⟨456, false, (55479/200000)⟩⟩, ⟨.polynomial 3, [88, 60, 82, 73, 30], ⟨235, true, (209731/1000000)⟩⟩, ⟨.polynomial 4, [84, 56, 83, 59, 13], ⟨36, true, (182699/1000000)⟩⟩, ⟨.polynomial 5, [75, 57, 1, 60, 14], ⟨236, true, (24521/250000)⟩⟩, ⟨.polynomial 6, [62, 58, 61, 59, 15], ⟨136, true, (215473/1000000)⟩⟩, ⟨.polynomial 7, [91, 52, 84, 72, 27], ⟨48, true, (7661/50000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (7661/50000)⟩, ⟨136, true, (215473/1000000)⟩, ⟨236, true, (24521/250000)⟩, ⟨36, true, (182699/1000000)⟩, ⟨235, true, (209731/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨25, true, (299293/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 53, 73, 55, 28], ⟨148, true, (98411/500000)⟩⟩, ⟨.polynomial 9, [88, 71, 84, 5, 39], ⟨357, true, (100571/1000000)⟩⟩, ⟨.polynomial 10, [93, 53, 83, 77, 21], ⟨14, true, (2086/15625)⟩⟩, ⟨.polynomial 11, [94, 51, 84, 74, 22], ⟨15, true, (94031/1000000)⟩⟩, ⟨.polynomial 12, [90, 52, 85, 65, 35], ⟨139, true, (96987/1000000)⟩⟩, ⟨.polynomial 13, [80, 54, 76, 57, 16], ⟨127, true, (89171/500000)⟩⟩, ⟨.polynomial 14, [81, 49, 74, 58, 27], ⟨149, true, (100673/1000000)⟩⟩, ⟨.polynomial 15, [71, 56, 68, 59, 18], ⟨137, true, (53919/250000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (53919/250000)⟩, ⟨149, true, (100673/1000000)⟩, ⟨127, true, (89171/500000)⟩, ⟨139, true, (96987/1000000)⟩, ⟨15, true, (94031/1000000)⟩, ⟨14, true, (2086/15625)⟩, ⟨357, true, (100571/1000000)⟩, ⟨148, true, (98411/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 53, 74, 61, 31], ⟨489, true, (127403/1000000)⟩⟩, ⟨.polynomial 17, [74, 98, 94, 86, 96, 82, 44], ⟨258, true, (151347/500000)⟩⟩, ⟨.polynomial 18, [77, 97, 90, 14, 99, 70, 23], ⟨26, true, (10283/50000)⟩⟩, ⟨.polynomial 19, [8, 9, 63, 98, 93, 76, 25], ⟨47, true, (101917/1000000)⟩⟩, ⟨.polynomial 20, [62, 99, 92, 77, 12, 72, 25], ⟨46, true, (194323/1000000)⟩⟩, ⟨.polynomial 21, [57, 78, 63, 74, 12, 73, 26], ⟨146, true, (203103/1000000)⟩⟩, ⟨.polynomial 22, [17, 67, 72, 99, 94, 79, 47], ⟨456, true, (24479/200000)⟩⟩, ⟨.polynomial 23, [22, 67, 85, 12, 98, 90, 26], ⟨27, true, (97411/500000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (97411/500000)⟩, ⟨456, true, (24479/200000)⟩, ⟨146, true, (203103/1000000)⟩, ⟨46, true, (194323/1000000)⟩, ⟨47, true, (101917/1000000)⟩, ⟨26, true, (10283/50000)⟩, ⟨258, true, (151347/500000)⟩, ⟨489, true, (127403/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [103, 68, 14, 13, 99, 80, 27], ⟨37, true, (61161/250000)⟩⟩, ⟨.polynomial 25, [101, 69, 64, 14, 100, 3, 28], ⟨67, true, (7729/62500)⟩⟩, ⟨.polynomial 26, [75, 66, 58, 79, 74, 67, 27], ⟨379, true, (123633/1000000)⟩⟩, ⟨.polynomial 27, [92, 102, 19, 89, 108, 73, 58], ⟨578, true, (4793/50000)⟩⟩, ⟨.polynomial 28, [73, 12, 79, 72, 82, 69, 37], ⟨178, true, (58971/500000)⟩⟩, ⟨.polynomial 29, [96, 101, 18, 88, 112, 71, 60], ⟨168, true, (1608/15625)⟩⟩, ⟨.polynomial 30, [87, 102, 107, 80, 109, 72, 57], ⟨568, true, (30389/250000)⟩⟩, ⟨.polynomial 31, [94, 63, 92, 69, 13, 66, 32], ⟨279, true, (52659/500000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (52659/500000)⟩, ⟨568, true, (30389/250000)⟩, ⟨168, true, (1608/15625)⟩, ⟨178, true, (58971/500000)⟩, ⟨578, true, (4793/50000)⟩, ⟨379, true, (123633/1000000)⟩, ⟨67, true, (7729/62500)⟩, ⟨37, true, (61161/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [8, 107, 94], ⟨25, true, (190411/500000)⟩⟩, ⟨.polynomial 33, [14, 105, 92], ⟨28, true, (19583/50000)⟩⟩, ⟨.polynomial 34, [29, 13, 89], ⟨34, true, (235011/500000)⟩⟩, ⟨.polynomial 35, [15, 110, 81], ⟨45, true, (287917/1000000)⟩⟩, ⟨.polynomial 36, [30, 102, 91], ⟨234, true, (71021/250000)⟩⟩, ⟨.polynomial 37, [99, 23, 78], ⟨125, true, (182171/500000)⟩⟩, ⟨.polynomial 38, [100, 6, 76], ⟨259, true, (145659/500000)⟩⟩, ⟨.polynomial 39, [94, 91, 16], ⟨345, true, (61679/200000)⟩⟩]
def state4 : List Endpoint := [⟨345, true, (61679/200000)⟩, ⟨259, true, (145659/500000)⟩, ⟨125, true, (182171/500000)⟩, ⟨234, true, (71021/250000)⟩, ⟨45, true, (287917/1000000)⟩, ⟨34, true, (235011/500000)⟩, ⟨28, true, (19583/50000)⟩, ⟨25, true, (190411/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [33, 90, 10], ⟨138, true, (82277/200000)⟩⟩, ⟨.polynomial 41, [13, 79, 73], ⟨589, true, (14093/50000)⟩⟩, ⟨.polynomial 42, [9, 56], ⟨29, true, (105009/1000000)⟩⟩, ⟨.polynomial 43, [7, 45], ⟨49, true, (36279/200000)⟩⟩, ⟨.polynomial 44, [7], ⟨123, true, (71021/250000)⟩⟩, ⟨.polynomial 45, [33], ⟨13, true, (94031/1000000)⟩⟩, ⟨.polynomial 46, [93], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 47, [7], ⟨135, false, (138321/200000)⟩⟩]
def state5 : List Endpoint := [⟨135, false, (138321/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (94031/1000000)⟩, ⟨123, true, (71021/250000)⟩, ⟨49, true, (36279/200000)⟩, ⟨29, true, (105009/1000000)⟩, ⟨589, true, (14093/50000)⟩, ⟨138, true, (82277/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨135, false, (138321/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (94031/1000000)⟩, ⟨123, true, (71021/250000)⟩, ⟨49, true, (36279/200000)⟩, ⟨29, true, (105009/1000000)⟩, ⟨589, true, (14093/50000)⟩, ⟨138, true, (82277/200000)⟩, ⟨345, true, (61679/200000)⟩, ⟨259, true, (145659/500000)⟩, ⟨125, true, (182171/500000)⟩, ⟨234, true, (71021/250000)⟩, ⟨45, true, (287917/1000000)⟩, ⟨34, true, (235011/500000)⟩, ⟨28, true, (19583/50000)⟩, ⟨25, true, (190411/500000)⟩, ⟨568, true, (30389/250000)⟩, ⟨168, true, (1608/15625)⟩, ⟨178, true, (58971/500000)⟩, ⟨379, true, (123633/1000000)⟩, ⟨67, true, (7729/62500)⟩, ⟨37, true, (61161/250000)⟩, ⟨27, true, (97411/500000)⟩, ⟨46, true, (194323/1000000)⟩, ⟨47, true, (101917/1000000)⟩, ⟨26, true, (10283/50000)⟩, ⟨489, true, (127403/1000000)⟩, ⟨149, true, (100673/1000000)⟩, ⟨127, true, (89171/500000)⟩, ⟨139, true, (96987/1000000)⟩, ⟨15, true, (94031/1000000)⟩, ⟨14, true, (2086/15625)⟩, ⟨357, true, (100571/1000000)⟩, ⟨148, true, (98411/500000)⟩, ⟨48, true, (7661/50000)⟩, ⟨136, true, (215473/1000000)⟩, ⟨236, true, (24521/250000)⟩, ⟨36, true, (182699/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨145, false, (462959/1000000)⟩, ⟨359, false, (740913/1000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨347, false, (311383039693/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨128, false, (830982148267/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨125, false, (51545859541/62500000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨248, false, (161980736169/250000000000)⟩, ⟨124, false, (437243/500000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨58, false, (86707764529/100000000000)⟩, ⟨15, false, (60371750147/100000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨35, false, (87583/100000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537041/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (374645484079/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 86, 87, 88, 89, 90, 92, 93, 94, 95, 98, 100, 101, 102, 103, 104, 107, 108, 110, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 127, 131, 133] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [65, 87, 97, 22, 13, 11, 8], ⟨347, true, (316009/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [66, 88, 98, 23, 3, 4, 1], ⟨137, false, (45421/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 89, 99, 24, 36, 91, 78], ⟨478, true, (63093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 0,5, false⟩, [67, 88, 98, 28, 68, 61], ⟨56, false, (13947/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [68, 89, 99, 29, 19, 55], ⟨256, false, (97579/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,1, false⟩, [69, 90, 100, 30, 104, 55], ⟨126, false, (545711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [70, 91, 101, 31, 11, 54], ⟨269, false, (283387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [71, 92, 102, 32, 38, 98, 40], ⟨146, true, (11093/50000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (11093/50000)⟩, ⟨269, false, (283387/500000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨256, false, (97579/200000)⟩, ⟨56, false, (13947/20000)⟩, ⟨478, true, (63093/500000)⟩, ⟨137, false, (45421/100000)⟩, ⟨347, true, (316009/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 93, 103, 33, 12, 96, 34], ⟨469, true, (176369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [71, 41, 106, 30, 70, 53], ⟨378, false, (475329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,5, false⟩, [71, 89, 105, 47, 22, 18, 86], ⟨456, true, (160801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [72, 90, 106, 48, 35, 10, 8], ⟨467, true, (36293/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 7,9, false⟩, [73, 91, 107, 49, 106, 31, 79], ⟨679, true, (98061/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [73, 90, 110, 37, 109, 40, 85], ⟨179, true, (4707/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [10, 85, 34, 111, 53, 9], ⟨267, false, (409257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 98, 105, 51, 30, 113, 27], ⟨56, true, (84231/250000)⟩⟩]
def state7 : List Endpoint := [⟨56, true, (84231/250000)⟩, ⟨267, false, (409257/1000000)⟩, ⟨179, true, (4707/50000)⟩, ⟨679, true, (98061/1000000)⟩, ⟨467, true, (36293/250000)⟩, ⟨456, true, (160801/1000000)⟩, ⟨378, false, (475329/1000000)⟩, ⟨469, true, (176369/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 99, 106, 52, 103, 48, 93], ⟨567, true, (47043/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [69, 90, 45, 104, 53, 97, 52], ⟨367, true, (107383/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [65, 7, 98, 101, 31, 116], ⟨36, true, (20199/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,5, false⟩, [66, 8, 99, 102, 81, 79], ⟨56, false, (129981/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [67, 9, 100, 103, 22, 51, 50], ⟨16, true, (1593/15625)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,1, true⟩, [68, 10, 101, 104, 24, 112, 31], ⟨126, true, (350957/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,9, true⟩, [69, 11, 102, 105, 114, 110, 31], ⟨269, true, (7573/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [70, 12, 103, 106, 24, 101], ⟨146, false, (46951/125000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (46951/125000)⟩, ⟨269, true, (7573/40000)⟩, ⟨126, true, (350957/1000000)⟩, ⟨16, true, (1593/15625)⟩, ⟨56, false, (129981/200000)⟩, ⟨36, true, (20199/100000)⟩, ⟨367, true, (107383/1000000)⟩, ⟨567, true, (47043/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [71, 13, 104, 107, 24, 66], ⟨156, false, (253459/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [72, 14, 105, 108, 69, 101], ⟨568, false, (51769/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [73, 15, 106, 109, 69, 67], ⟨569, false, (12987/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [28, 19, 62, 110, 38, 30], ⟨236, true, (60771/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [74, 16, 10, 111, 57, 55, 14], ⟨169, true, (9593/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,2, false⟩, [73, 45, 108, 109, 129, 44, 43], ⟨26, true, (105327/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 103, 105, 107, 43, 128, 32], ⟨37, true, (258433/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 104, 106, 108, 54, 15, 10], ⟨67, true, (167709/1000000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (167709/1000000)⟩, ⟨37, true, (258433/1000000)⟩, ⟨26, true, (105327/500000)⟩, ⟨169, true, (9593/100000)⟩, ⟨236, true, (60771/500000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨156, false, (253459/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨67, true, (167709/1000000)⟩, ⟨37, true, (258433/1000000)⟩, ⟨26, true, (105327/500000)⟩, ⟨169, true, (9593/100000)⟩, ⟨236, true, (60771/500000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨156, false, (253459/500000)⟩, ⟨146, false, (46951/125000)⟩, ⟨269, true, (7573/40000)⟩, ⟨126, true, (350957/1000000)⟩, ⟨16, true, (1593/15625)⟩, ⟨56, false, (129981/200000)⟩, ⟨36, true, (20199/100000)⟩, ⟨367, true, (107383/1000000)⟩, ⟨567, true, (47043/500000)⟩, ⟨267, false, (409257/1000000)⟩, ⟨179, true, (4707/50000)⟩, ⟨679, true, (98061/1000000)⟩, ⟨467, true, (36293/250000)⟩, ⟨456, true, (160801/1000000)⟩, ⟨378, false, (475329/1000000)⟩, ⟨469, true, (176369/1000000)⟩, ⟨269, false, (283387/500000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨137, false, (45421/100000)⟩, ⟨135, false, (138321/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (71021/250000)⟩, ⟨49, true, (36279/200000)⟩, ⟨29, true, (105009/1000000)⟩, ⟨589, true, (14093/50000)⟩, ⟨138, true, (82277/200000)⟩, ⟨125, true, (182171/500000)⟩, ⟨25, true, (190411/500000)⟩, ⟨568, true, (30389/250000)⟩, ⟨168, true, (1608/15625)⟩, ⟨178, true, (58971/500000)⟩, ⟨46, true, (194323/1000000)⟩, ⟨149, true, (100673/1000000)⟩, ⟨15, true, (94031/1000000)⟩, ⟨14, true, (2086/15625)⟩, ⟨148, true, (98411/500000)⟩, ⟨136, true, (215473/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨145, false, (462959/1000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨248, false, (161980736169/250000000000)⟩, ⟨124, false, (437243/500000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨15, false, (60371750147/100000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨35, false, (87583/100000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (537041/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30, 32, 33, 35, 36, 37, 38, 39, 42, 47, 48, 49, 50, 55, 59, 62, 63, 65, 67, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 127, 128, 129, 130, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 73, 75, 77, 51, 27], ⟨347, false, (8194/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [49, 74, 76, 78, 75, 36, 37], ⟨678, true, (100727/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [7, 20, 73, 17, 42, 13, 95], ⟨17, true, (94797/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [8, 21, 74, 18, 36, 13, 89], ⟨127, true, (190401/1000000)⟩⟩, ⟨.polynomial 48, [92, 69], ⟨48, true, (96349/500000)⟩⟩, ⟨.polynomial 49, [33, 58], ⟨239, true, (221547/1000000)⟩⟩, ⟨.polynomial 1, [8, 98, 91], ⟨28, true, (198327/500000)⟩⟩, ⟨.polynomial 50, [20, 45, 90], ⟨34, true, (489313/1000000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (489313/1000000)⟩, ⟨28, true, (198327/500000)⟩, ⟨239, true, (221547/1000000)⟩, ⟨48, true, (96349/500000)⟩, ⟨127, true, (190401/1000000)⟩, ⟨17, true, (94797/1000000)⟩, ⟨678, true, (100727/1000000)⟩, ⟨347, false, (8194/15625)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 51, [21, 100, 87], ⟨38, true, (38799/100000)⟩⟩, ⟨.polynomial 52, [13, 98, 92], ⟨234, true, (153771/500000)⟩⟩, ⟨.polynomial 53, [97, 6, 83], ⟨125, true, (376401/1000000)⟩⟩, ⟨.polynomial 54, [21, 96, 47], ⟨128, true, (546869/1000000)⟩⟩, ⟨.polynomial 55, [97, 21, 81], ⟨289, true, (15013/40000)⟩⟩, ⟨.polynomial 2, [96, 93, 33], ⟨345, true, (346801/1000000)⟩⟩, ⟨.polynomial 56, [97, 28, 33], ⟨347, true, (69111/200000)⟩⟩, ⟨.polynomial 57, [29, 94, 13], ⟨378, true, (30111/100000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (30111/100000)⟩, ⟨347, true, (69111/200000)⟩, ⟨345, true, (346801/1000000)⟩, ⟨289, true, (15013/40000)⟩, ⟨128, true, (546869/1000000)⟩, ⟨125, true, (376401/1000000)⟩, ⟨234, true, (153771/500000)⟩, ⟨38, true, (38799/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [31, 87, 34], ⟨569, true, (285147/1000000)⟩⟩, ⟨.polynomial 4, [9, 97, 112, 100, 68], ⟨36, true, (205861/1000000)⟩⟩, ⟨.polynomial 59, [8, 99, 46, 4, 45], ⟨235, true, (365533/1000000)⟩⟩, ⟨.polynomial 60, [9, 97, 109, 5, 46], ⟨245, true, (377323/1000000)⟩⟩, ⟨.polynomial 9, [115, 107, 114, 1, 86], ⟨357, true, (12157/100000)⟩⟩, ⟨.polynomial 61, [7, 94, 0, 99, 47], ⟨457, true, (23919/250000)⟩⟩, ⟨.polynomial 62, [118, 106, 63, 50, 79], ⟨13, true, (100483/1000000)⟩⟩, ⟨.polynomial 10, [119, 62, 116, 113, 76], ⟨14, true, (13513/100000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (13513/100000)⟩, ⟨13, true, (100483/1000000)⟩, ⟨457, true, (23919/250000)⟩, ⟨357, true, (12157/100000)⟩, ⟨245, true, (377323/1000000)⟩, ⟨235, true, (365533/1000000)⟩, ⟨36, true, (205861/1000000)⟩, ⟨569, true, (285147/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [120, 96, 117, 13, 77], ⟨15, true, (19893/200000)⟩⟩, ⟨.polynomial 63, [121, 95, 118, 13, 78], ⟨18, true, (135587/1000000)⟩⟩, ⟨.polynomial 12, [3, 98, 119, 107, 86], ⟨139, true, (4907/50000)⟩⟩, ⟨.polynomial 64, [111, 44, 0, 102, 52], ⟨149, true, (131401/1000000)⟩⟩, ⟨.polynomial 65, [60, 45, 1, 65, 53], ⟨189, true, (110747/1000000)⟩⟩, ⟨.polynomial 66, [118, 72, 39, 112, 37], ⟨236, true, (140247/1000000)⟩⟩, ⟨.polynomial 67, [113, 13, 110, 52, 74], ⟨369, true, (19341/125000)⟩⟩, ⟨.polynomial 68, [5, 116, 123, 19, 96], ⟨168, true, (110933/1000000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (110933/1000000)⟩, ⟨369, true, (19341/125000)⟩, ⟨236, true, (140247/1000000)⟩, ⟨189, true, (110747/1000000)⟩, ⟨149, true, (131401/1000000)⟩, ⟨139, true, (4907/50000)⟩, ⟨18, true, (135587/1000000)⟩, ⟨15, true, (19893/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [120, 63, 19, 108, 86], ⟨489, true, (139379/1000000)⟩⟩, ⟨.polynomial 69, [117, 127, 108, 128, 18, 8, 58], ⟨45, true, (73867/250000)⟩⟩, ⟨.polynomial 70, [37, 128, 17, 31, 106, 34, 41], ⟨79, true, (25423/250000)⟩⟩, ⟨.polynomial 71, [25, 128, 119, 65, 63, 64, 92], ⟨39, true, (78061/500000)⟩⟩, ⟨.polynomial 72, [120, 1, 111, 0, 21, 129, 61], ⟨49, true, (44591/200000)⟩⟩, ⟨.polynomial 73, [23, 47, 115, 7, 118, 126, 64], ⟨256, true, (36537/125000)⟩⟩, ⟨.polynomial 74, [24, 26, 116, 129, 119, 126, 65], ⟨258, true, (506677/1000000)⟩⟩, ⟨.polynomial 18, [124, 134, 131, 20, 32, 119, 88], ⟨26, true, (130259/500000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (130259/500000)⟩, ⟨258, true, (506677/1000000)⟩, ⟨256, true, (36537/125000)⟩, ⟨49, true, (44591/200000)⟩, ⟨39, true, (78061/500000)⟩, ⟨79, true, (25423/250000)⟩, ⟨45, true, (73867/250000)⟩, ⟨489, true, (139379/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨26, true, (130259/500000)⟩, ⟨258, true, (506677/1000000)⟩, ⟨256, true, (36537/125000)⟩, ⟨49, true, (44591/200000)⟩, ⟨45, true, (73867/250000)⟩, ⟨489, true, (139379/1000000)⟩, ⟨168, true, (110933/1000000)⟩, ⟨369, true, (19341/125000)⟩, ⟨236, true, (140247/1000000)⟩, ⟨189, true, (110747/1000000)⟩, ⟨149, true, (131401/1000000)⟩, ⟨139, true, (4907/50000)⟩, ⟨18, true, (135587/1000000)⟩, ⟨15, true, (19893/200000)⟩, ⟨14, true, (13513/100000)⟩, ⟨13, true, (100483/1000000)⟩, ⟨457, true, (23919/250000)⟩, ⟨357, true, (12157/100000)⟩, ⟨245, true, (377323/1000000)⟩, ⟨235, true, (365533/1000000)⟩, ⟨36, true, (205861/1000000)⟩, ⟨569, true, (285147/1000000)⟩, ⟨378, true, (30111/100000)⟩, ⟨345, true, (346801/1000000)⟩, ⟨125, true, (376401/1000000)⟩, ⟨38, true, (38799/100000)⟩, ⟨28, true, (198327/500000)⟩, ⟨239, true, (221547/1000000)⟩, ⟨48, true, (96349/500000)⟩, ⟨127, true, (190401/1000000)⟩, ⟨17, true, (94797/1000000)⟩, ⟨347, false, (8194/15625)⟩, ⟨67, true, (167709/1000000)⟩, ⟨37, true, (258433/1000000)⟩, ⟨169, true, (9593/100000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨156, false, (253459/500000)⟩, ⟨146, false, (46951/125000)⟩, ⟨126, true, (350957/1000000)⟩, ⟨56, false, (129981/200000)⟩, ⟨367, true, (107383/1000000)⟩, ⟨567, true, (47043/500000)⟩, ⟨267, false, (409257/1000000)⟩, ⟨179, true, (4707/50000)⟩, ⟨679, true, (98061/1000000)⟩, ⟨456, true, (160801/1000000)⟩, ⟨378, false, (475329/1000000)⟩, ⟨469, true, (176369/1000000)⟩, ⟨269, false, (283387/500000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨135, false, (138321/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (71021/250000)⟩, ⟨29, true, (105009/1000000)⟩, ⟨25, true, (190411/500000)⟩, ⟨148, true, (98411/500000)⟩, ⟨136, true, (215473/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨145, false, (462959/1000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨248, false, (161980736169/250000000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨35, false, (87583/100000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 31, 33, 34, 35, 36, 37, 39, 40, 41, 43, 45, 46, 47, 48, 50, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 70, 74, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [14, 17, 85, 102, 30, 23, 51], ⟨47, true, (143423/1000000)⟩⟩, ⟨.polynomial 20, [85, 103, 100, 24, 29, 90, 64], ⟨46, true, (53961/250000)⟩⟩, ⟨.polynomial 21, [8, 25, 86, 92, 58, 91, 65], ⟨146, true, (5753/25000)⟩⟩, ⟨.polynomial 23, [58, 88, 98, 17, 104, 101, 65], ⟨27, true, (211527/1000000)⟩⟩, ⟨.polynomial 75, [37, 60, 26, 18, 29, 89, 56], ⟨78, true, (44257/250000)⟩⟩, ⟨.polynomial 76, [46, 87, 50, 95, 12, 88, 42], ⟨379, true, (151891/1000000)⟩⟩, ⟨.polynomial 77, [104, 27, 16, 8, 100, 52, 43], ⟨249, true, (407359/1000000)⟩⟩, ⟨.polynomial 27, [103, 108, 35, 102, 33, 23, 86], ⟨578, true, (118577/1000000)⟩⟩]
def state15 : List Endpoint := [⟨578, true, (118577/1000000)⟩, ⟨249, true, (407359/1000000)⟩, ⟨379, true, (151891/1000000)⟩, ⟨78, true, (44257/250000)⟩, ⟨27, true, (211527/1000000)⟩, ⟨146, true, (5753/25000)⟩, ⟨46, true, (53961/250000)⟩, ⟨47, true, (143423/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 78, [94, 37, 9, 93, 104, 91, 79], ⟨178, true, (17477/125000)⟩⟩, ⟨.polynomial 79, [27, 108, 13, 102, 64, 93, 45], ⟨24, true, (7571/20000)⟩⟩, ⟨.polynomial 80, [3, 109, 13, 103, 64, 94, 89], ⟨689, true, (24777/250000)⟩⟩, ⟨.polynomial 81, [34, 17, 98, 99, 101, 95, 63], ⟨568, true, (158561/1000000)⟩⟩, ⟨.polynomial 82, [31, 46, 36, 19, 65, 33, 63], ⟨269, true, (126019/500000)⟩⟩, ⟨.polynomial 83, [115, 57, 26, 7, 28, 94, 64], ⟨79, true, (13547/125000)⟩⟩, ⟨.polynomial 84, [38, 59, 53, 95, 16, 58, 51], ⟨279, true, (95741/500000)⟩⟩, ⟨.polynomial 85, [105, 60, 72, 96, 104, 59, 52], ⟨379, true, (80303/500000)⟩⟩]
def state16 : List Endpoint := [⟨379, true, (80303/500000)⟩, ⟨279, true, (95741/500000)⟩, ⟨79, true, (13547/125000)⟩, ⟨269, true, (126019/500000)⟩, ⟨568, true, (158561/1000000)⟩, ⟨689, true, (24777/250000)⟩, ⟨24, true, (7571/20000)⟩, ⟨178, true, (17477/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 32, [12, 117, 111], ⟨25, true, (397527/1000000)⟩⟩, ⟨.polynomial 33, [17, 116, 110], ⟨28, true, (223259/500000)⟩⟩, ⟨.polynomial 34, [38, 16, 110], ⟨34, true, (102941/200000)⟩⟩, ⟨.polynomial 35, [18, 120, 35], ⟨45, true, (332099/1000000)⟩⟩, ⟨.polynomial 86, [60, 119, 56], ⟨58, false, (3263/4000)⟩⟩, ⟨.polynomial 87, [122, 16, 13], ⟨58, true, (77721/200000)⟩⟩, ⟨.polynomial 36, [30, 119, 114], ⟨234, true, (326247/1000000)⟩⟩, ⟨.polynomial 88, [120, 73, 61], ⟨124, false, (828319/1000000)⟩⟩]
def state17 : List Endpoint := [⟨124, false, (828319/1000000)⟩, ⟨234, true, (326247/1000000)⟩, ⟨58, true, (77721/200000)⟩, ⟨58, false, (3263/4000)⟩, ⟨45, true, (332099/1000000)⟩, ⟨34, true, (102941/200000)⟩, ⟨28, true, (223259/500000)⟩, ⟨25, true, (397527/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 89, [26, 117, 12], ⟨258, true, (543857/1000000)⟩⟩, ⟨.polynomial 38, [120, 10, 106], ⟨259, true, (188741/500000)⟩⟩, ⟨.polynomial 90, [65, 119, 32], ⟨128, true, (55489/100000)⟩⟩, ⟨.polynomial 91, [120, 14, 16], ⟨289, true, (222073/500000)⟩⟩, ⟨.polynomial 92, [120, 85, 25], ⟨134, true, (538593/1000000)⟩⟩, ⟨.polynomial 93, [121, 36, 77], ⟨349, true, (424097/1000000)⟩⟩, ⟨.polynomial 94, [119, 118, 18], ⟨358, true, (344561/1000000)⟩⟩, ⟨.polynomial 95, [48, 15, 112], ⟨359, true, (46897/125000)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (46897/125000)⟩, ⟨358, true, (344561/1000000)⟩, ⟨349, true, (424097/1000000)⟩, ⟨134, true, (538593/1000000)⟩, ⟨289, true, (222073/500000)⟩, ⟨128, true, (55489/100000)⟩, ⟨259, true, (188741/500000)⟩, ⟨258, true, (543857/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [89, 120, 38], ⟨138, true, (209703/500000)⟩⟩, ⟨.polynomial 96, [49, 118, 116], ⟨145, true, (70419/250000)⟩⟩, ⟨.polynomial 97, [71, 70, 40], ⟨158, false, (65483/100000)⟩⟩, ⟨.polynomial 98, [71, 70, 24], ⟨589, false, (679217/1000000)⟩⟩, ⟨.polynomial 99, [10, 114], ⟨59, true, (983/8000)⟩⟩, ⟨.polynomial 100, [37, 86], ⟨29, true, (58091/500000)⟩⟩, ⟨.polynomial 101, [10, 115], ⟨89, true, (783/4000)⟩⟩, ⟨.polynomial 102, [78, 82], ⟨127, true, (105277/500000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (105277/500000)⟩, ⟨89, true, (783/4000)⟩, ⟨29, true, (58091/500000)⟩, ⟨59, true, (983/8000)⟩, ⟨589, false, (679217/1000000)⟩, ⟨158, false, (65483/100000)⟩, ⟨145, true, (70419/250000)⟩, ⟨138, true, (209703/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨127, true, (105277/500000)⟩, ⟨89, true, (783/4000)⟩, ⟨29, true, (58091/500000)⟩, ⟨59, true, (983/8000)⟩, ⟨589, false, (679217/1000000)⟩, ⟨158, false, (65483/100000)⟩, ⟨145, true, (70419/250000)⟩, ⟨138, true, (209703/500000)⟩, ⟨359, true, (46897/125000)⟩, ⟨358, true, (344561/1000000)⟩, ⟨349, true, (424097/1000000)⟩, ⟨134, true, (538593/1000000)⟩, ⟨289, true, (222073/500000)⟩, ⟨128, true, (55489/100000)⟩, ⟨259, true, (188741/500000)⟩, ⟨258, true, (543857/1000000)⟩, ⟨124, false, (828319/1000000)⟩, ⟨234, true, (326247/1000000)⟩, ⟨58, true, (77721/200000)⟩, ⟨58, false, (3263/4000)⟩, ⟨45, true, (332099/1000000)⟩, ⟨34, true, (102941/200000)⟩, ⟨28, true, (223259/500000)⟩, ⟨25, true, (397527/1000000)⟩, ⟨279, true, (95741/500000)⟩, ⟨79, true, (13547/125000)⟩, ⟨568, true, (158561/1000000)⟩, ⟨24, true, (7571/20000)⟩, ⟨178, true, (17477/125000)⟩, ⟨27, true, (211527/1000000)⟩, ⟨146, true, (5753/25000)⟩, ⟨46, true, (53961/250000)⟩, ⟨47, true, (143423/1000000)⟩, ⟨26, true, (130259/500000)⟩, ⟨256, true, (36537/125000)⟩, ⟨49, true, (44591/200000)⟩, ⟨489, true, (139379/1000000)⟩, ⟨236, true, (140247/1000000)⟩, ⟨189, true, (110747/1000000)⟩, ⟨149, true, (131401/1000000)⟩, ⟨139, true, (4907/50000)⟩, ⟨18, true, (135587/1000000)⟩, ⟨15, true, (19893/200000)⟩, ⟨14, true, (13513/100000)⟩, ⟨13, true, (100483/1000000)⟩, ⟨457, true, (23919/250000)⟩, ⟨357, true, (12157/100000)⟩, ⟨245, true, (377323/1000000)⟩, ⟨235, true, (365533/1000000)⟩, ⟨36, true, (205861/1000000)⟩, ⟨345, true, (346801/1000000)⟩, ⟨125, true, (376401/1000000)⟩, ⟨239, true, (221547/1000000)⟩, ⟨48, true, (96349/500000)⟩, ⟨347, false, (8194/15625)⟩, ⟨67, true, (167709/1000000)⟩, ⟨37, true, (258433/1000000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨567, true, (47043/500000)⟩, ⟨378, false, (475329/1000000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨248, false, (161980736169/250000000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨35, false, (87583/100000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 31, 36, 37, 38, 39, 40, 42, 43, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 71, 72, 73, 75, 76, 80, 82, 87, 90, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 103, [7, 61], ⟨137, true, (56133/250000)⟩⟩, ⟨.polynomial 44, [18], ⟨123, true, (326247/1000000)⟩⟩, ⟨.polynomial 46, [8], ⟨134, false, (179581/250000)⟩⟩, ⟨.polynomial 46, [14], ⟨145, false, (461407/1000000)⟩⟩, ⟨.polynomial 47, [54], ⟨135, false, (653199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,4, true⟩, [87, 102, 108, 34, 32, 82], ⟨47, false, (406183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [88, 103, 109, 35, 27, 23, 56], ⟨347, true, (89487/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [89, 104, 110, 36, 51, 5, 2], ⟨137, false, (104901/250000)⟩⟩]
def state20 : List Endpoint := [⟨137, false, (104901/250000)⟩, ⟨347, true, (89487/250000)⟩, ⟨47, false, (406183/1000000)⟩, ⟨135, false, (653199/1000000)⟩, ⟨145, false, (461407/1000000)⟩, ⟨134, false, (179581/250000)⟩, ⟨123, true, (326247/1000000)⟩, ⟨137, true, (56133/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [90, 105, 111, 37, 57, 45, 100], ⟨367, true, (114579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [91, 106, 112, 38, 62, 107, 99], ⟨478, true, (131507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [92, 107, 113, 39, 28, 25], ⟨578, true, (125679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [92, 107, 112, 44, 34, 83], ⟨256, false, (24259/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [93, 108, 113, 45, 14, 82], ⟨269, false, (282479/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [94, 109, 114, 46, 33, 60, 103], ⟨456, true, (89041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [95, 110, 115, 47, 55, 27], ⟨168, true, (112237/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [96, 111, 116, 48, 40, 39, 99], ⟨679, true, (111507/1000000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (111507/1000000)⟩, ⟨168, true, (112237/1000000)⟩, ⟨456, true, (89041/500000)⟩, ⟨269, false, (282479/500000)⟩, ⟨256, false, (24259/50000)⟩, ⟨578, true, (125679/1000000)⟩, ⟨478, true, (131507/1000000)⟩, ⟨367, true, (114579/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [97, 112, 117, 49, 17, 28], ⟨689, true, (20803/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [96, 63, 120, 73, 95, 84], ⟨378, false, (473767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [96, 109, 119, 67, 50, 11, 8], ⟨467, true, (85447/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,9, false⟩, [97, 110, 120, 68, 54, 29, 55], ⟨469, true, (200237/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 65, 123, 52, 122, 59, 106], ⟨179, true, (19741/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [80, 81, 76, 124, 85, 9], ⟨267, false, (401413/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [98, 117, 121, 59, 45, 126, 42], ⟨56, true, (370821/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [97, 111, 119, 122, 120, 68, 12], ⟨567, true, (49037/500000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (49037/500000)⟩, ⟨56, true, (370821/1000000)⟩, ⟨267, false, (401413/1000000)⟩, ⟨179, true, (19741/200000)⟩, ⟨469, true, (200237/1000000)⟩, ⟨467, true, (85447/500000)⟩, ⟨378, false, (473767/1000000)⟩, ⟨689, true, (20803/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [96, 50, 120, 58, 129, 66, 65], ⟨16, true, (54509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [94, 11, 117, 120, 46, 129], ⟨36, true, (210957/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [95, 12, 118, 121, 37, 119], ⟨136, true, (26973/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [96, 13, 119, 122, 37, 35], ⟨369, true, (20051/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [97, 14, 120, 123, 25, 34], ⟨146, false, (373469/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [98, 15, 121, 124, 24, 25], ⟨156, false, (15113/31250)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [84, 11, 21, 125, 70, 69, 9], ⟨169, true, (105507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [26, 118, 30, 77, 81, 37], ⟨457, true, (509/5000)⟩⟩]
def state23 : List Endpoint := [⟨457, true, (509/5000)⟩, ⟨169, true, (105507/1000000)⟩, ⟨156, false, (15113/31250)⟩, ⟨146, false, (373469/1000000)⟩, ⟨369, true, (20051/125000)⟩, ⟨136, true, (26973/125000)⟩, ⟨36, true, (210957/1000000)⟩, ⟨16, true, (54509/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨457, true, (509/5000)⟩, ⟨169, true, (105507/1000000)⟩, ⟨156, false, (15113/31250)⟩, ⟨146, false, (373469/1000000)⟩, ⟨369, true, (20051/125000)⟩, ⟨136, true, (26973/125000)⟩, ⟨36, true, (210957/1000000)⟩, ⟨16, true, (54509/500000)⟩, ⟨567, true, (49037/500000)⟩, ⟨56, true, (370821/1000000)⟩, ⟨267, false, (401413/1000000)⟩, ⟨179, true, (19741/200000)⟩, ⟨469, true, (200237/1000000)⟩, ⟨467, true, (85447/500000)⟩, ⟨378, false, (473767/1000000)⟩, ⟨689, true, (20803/200000)⟩, ⟨679, true, (111507/1000000)⟩, ⟨168, true, (112237/1000000)⟩, ⟨456, true, (89041/500000)⟩, ⟨269, false, (282479/500000)⟩, ⟨578, true, (125679/1000000)⟩, ⟨478, true, (131507/1000000)⟩, ⟨367, true, (114579/1000000)⟩, ⟨137, false, (104901/250000)⟩, ⟨47, false, (406183/1000000)⟩, ⟨135, false, (653199/1000000)⟩, ⟨145, false, (461407/1000000)⟩, ⟨134, false, (179581/250000)⟩, ⟨123, true, (326247/1000000)⟩, ⟨137, true, (56133/250000)⟩, ⟨127, true, (105277/500000)⟩, ⟨29, true, (58091/500000)⟩, ⟨59, true, (983/8000)⟩, ⟨589, false, (679217/1000000)⟩, ⟨158, false, (65483/100000)⟩, ⟨358, true, (344561/1000000)⟩, ⟨289, true, (222073/500000)⟩, ⟨128, true, (55489/100000)⟩, ⟨259, true, (188741/500000)⟩, ⟨258, true, (543857/1000000)⟩, ⟨124, false, (828319/1000000)⟩, ⟨234, true, (326247/1000000)⟩, ⟨58, false, (3263/4000)⟩, ⟨28, true, (223259/500000)⟩, ⟨25, true, (397527/1000000)⟩, ⟨568, true, (158561/1000000)⟩, ⟨24, true, (7571/20000)⟩, ⟨178, true, (17477/125000)⟩, ⟨146, true, (5753/25000)⟩, ⟨46, true, (53961/250000)⟩, ⟨47, true, (143423/1000000)⟩, ⟨49, true, (44591/200000)⟩, ⟨189, true, (110747/1000000)⟩, ⟨149, true, (131401/1000000)⟩, ⟨18, true, (135587/1000000)⟩, ⟨15, true, (19893/200000)⟩, ⟨14, true, (13513/100000)⟩, ⟨235, true, (365533/1000000)⟩, ⟨125, true, (376401/1000000)⟩, ⟨239, true, (221547/1000000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 41, 44, 45, 46, 47, 48, 49, 51, 54, 55, 58, 59, 60, 62, 63, 64, 67, 70, 71, 73, 74, 75, 80, 83, 84, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [68, 45, 90, 91, 28, 58, 37], ⟨126, true, (11943/31250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [69, 46, 91, 92, 60, 39, 37], ⟨269, true, (74371/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [28, 88, 90, 2, 48, 46, 106], ⟨27, true, (105967/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 89, 91, 3, 52, 12, 10], ⟨67, true, (183317/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [30, 90, 92, 4, 45, 61, 32], ⟨237, true, (66833/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [31, 91, 93, 5, 75, 32], ⟨347, false, (261079/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [32, 92, 94, 6, 93, 51, 23], ⟨678, true, (55229/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [40, 90, 91, 27, 62, 61, 108], ⟨17, true, (24929/250000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (24929/250000)⟩, ⟨678, true, (55229/500000)⟩, ⟨347, false, (261079/500000)⟩, ⟨237, true, (66833/200000)⟩, ⟨67, true, (183317/1000000)⟩, ⟨27, true, (105967/500000)⟩, ⟨269, true, (74371/250000)⟩, ⟨126, true, (11943/31250)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [36, 80], ⟨239, true, (254429/1000000)⟩⟩, ⟨.polynomial 0, [6, 111, 105], ⟨25, true, (198967/500000)⟩⟩, ⟨.polynomial 50, [16, 59, 104], ⟨34, true, (519801/1000000)⟩⟩, ⟨.polynomial 104, [61, 113, 11], ⟨45, true, (338223/1000000)⟩⟩, ⟨.polynomial 53, [108, 42, 98], ⟨125, true, (198277/500000)⟩⟩, ⟨.polynomial 54, [12, 108, 30], ⟨128, true, (587413/1000000)⟩⟩, ⟨.polynomial 55, [109, 12, 29], ⟨289, true, (494499/1000000)⟩⟩, ⟨.polynomial 2, [109, 106, 33], ⟨345, true, (182041/500000)⟩⟩]
def state25 : List Endpoint := [⟨345, true, (182041/500000)⟩, ⟨289, true, (494499/1000000)⟩, ⟨128, true, (587413/1000000)⟩, ⟨125, true, (198277/500000)⟩, ⟨45, true, (338223/1000000)⟩, ⟨34, true, (519801/1000000)⟩, ⟨25, true, (198967/500000)⟩, ⟨239, true, (254429/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 105, [110, 21, 64], ⟨134, true, (67363/125000)⟩⟩, ⟨.polynomial 56, [111, 39, 30], ⟨347, true, (378473/1000000)⟩⟩, ⟨.polynomial 106, [112, 22, 30], ⟨349, true, (90729/200000)⟩⟩, ⟨.polynomial 107, [24, 109, 36], ⟨138, true, (421021/1000000)⟩⟩, ⟨.polynomial 57, [42, 110, 13], ⟨378, true, (318037/1000000)⟩⟩, ⟨.polynomial 108, [21, 109, 107], ⟨145, true, (1439/5000)⟩⟩, ⟨.polynomial 58, [30, 106, 38], ⟨569, true, (302581/1000000)⟩⟩, ⟨.polynomial 109, [43, 107, 106], ⟨589, true, (311679/1000000)⟩⟩]
def state26 : List Endpoint := [⟨589, true, (311679/1000000)⟩, ⟨569, true, (302581/1000000)⟩, ⟨145, true, (1439/5000)⟩, ⟨378, true, (318037/1000000)⟩, ⟨138, true, (421021/1000000)⟩, ⟨349, true, (90729/200000)⟩, ⟨347, true, (378473/1000000)⟩, ⟨134, true, (67363/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 110, [14, 125, 128, 56, 103], ⟨15, true, (105651/1000000)⟩⟩, ⟨.polynomial 4, [14, 116, 128, 119, 95], ⟨36, true, (10599/50000)⟩⟩, ⟨.polynomial 59, [67, 118, 54, 10, 53], ⟨235, true, (25567/62500)⟩⟩, ⟨.polynomial 6, [10, 118, 121, 119, 97], ⟨136, true, (215847/1000000)⟩⟩, ⟨.polynomial 7, [74, 117, 16, 125, 103], ⟨48, true, (199569/1000000)⟩⟩, ⟨.polynomial 111, [53, 56, 18, 117, 11], ⟨14, false, (643189/1000000)⟩⟩, ⟨.polynomial 60, [71, 8, 129, 14, 57], ⟨245, true, (402911/1000000)⟩⟩, ⟨.polynomial 8, [130, 120, 128, 9, 106], ⟨148, true, (50151/250000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (50151/250000)⟩, ⟨245, true, (402911/1000000)⟩, ⟨14, false, (643189/1000000)⟩, ⟨48, true, (199569/1000000)⟩, ⟨136, true, (215847/1000000)⟩, ⟨235, true, (25567/62500)⟩, ⟨36, true, (10599/50000)⟩, ⟨15, true, (105651/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 9, [135, 128, 134, 5, 113], ⟨357, true, (63719/500000)⟩⟩, ⟨.polynomial 62, [137, 16, 89, 61, 73], ⟨13, true, (1777/15625)⟩⟩, ⟨.polynomial 10, [138, 87, 135, 133, 4], ⟨129, true, (96651/1000000)⟩⟩, ⟨.polynomial 63, [139, 87, 136, 21, 107], ⟨18, true, (73969/500000)⟩⟩, ⟨.polynomial 112, [2, 124, 28, 19, 59], ⟨14, true, (153273/1000000)⟩⟩, ⟨.polynomial 113, [65, 90, 2, 20, 77], ⟨139, true, (22927/200000)⟩⟩, ⟨.polynomial 64, [21, 49, 0, 126, 61], ⟨149, true, (6087/40000)⟩⟩, ⟨.polynomial 65, [19, 50, 1, 86, 62], ⟨189, true, (27447/200000)⟩⟩]
def state28 : List Endpoint := [⟨189, true, (27447/200000)⟩, ⟨149, true, (6087/40000)⟩, ⟨139, true, (22927/200000)⟩, ⟨14, true, (153273/1000000)⟩, ⟨18, true, (73969/500000)⟩, ⟨129, true, (96651/1000000)⟩, ⟨13, true, (1777/15625)⟩, ⟨357, true, (63719/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨189, true, (27447/200000)⟩, ⟨149, true, (6087/40000)⟩, ⟨139, true, (22927/200000)⟩, ⟨14, true, (153273/1000000)⟩, ⟨18, true, (73969/500000)⟩, ⟨129, true, (96651/1000000)⟩, ⟨13, true, (1777/15625)⟩, ⟨357, true, (63719/500000)⟩, ⟨148, true, (50151/250000)⟩, ⟨245, true, (402911/1000000)⟩, ⟨48, true, (199569/1000000)⟩, ⟨136, true, (215847/1000000)⟩, ⟨235, true, (25567/62500)⟩, ⟨36, true, (10599/50000)⟩, ⟨15, true, (105651/1000000)⟩, ⟨589, true, (311679/1000000)⟩, ⟨569, true, (302581/1000000)⟩, ⟨145, true, (1439/5000)⟩, ⟨378, true, (318037/1000000)⟩, ⟨138, true, (421021/1000000)⟩, ⟨349, true, (90729/200000)⟩, ⟨347, true, (378473/1000000)⟩, ⟨134, true, (67363/125000)⟩, ⟨345, true, (182041/500000)⟩, ⟨289, true, (494499/1000000)⟩, ⟨128, true, (587413/1000000)⟩, ⟨125, true, (198277/500000)⟩, ⟨45, true, (338223/1000000)⟩, ⟨34, true, (519801/1000000)⟩, ⟨25, true, (198967/500000)⟩, ⟨239, true, (254429/1000000)⟩, ⟨17, true, (24929/250000)⟩, ⟨678, true, (55229/500000)⟩, ⟨347, false, (261079/500000)⟩, ⟨237, true, (66833/200000)⟩, ⟨67, true, (183317/1000000)⟩, ⟨126, true, (11943/31250)⟩, ⟨169, true, (105507/1000000)⟩, ⟨156, false, (15113/31250)⟩, ⟨146, false, (373469/1000000)⟩, ⟨567, true, (49037/500000)⟩, ⟨267, false, (401413/1000000)⟩, ⟨179, true, (19741/200000)⟩, ⟨469, true, (200237/1000000)⟩, ⟨378, false, (473767/1000000)⟩, ⟨679, true, (111507/1000000)⟩, ⟨269, false, (282479/500000)⟩, ⟨478, true, (131507/1000000)⟩, ⟨367, true, (114579/1000000)⟩, ⟨137, false, (104901/250000)⟩, ⟨135, false, (653199/1000000)⟩, ⟨145, false, (461407/1000000)⟩, ⟨134, false, (179581/250000)⟩, ⟨123, true, (326247/1000000)⟩, ⟨137, true, (56133/250000)⟩, ⟨127, true, (105277/500000)⟩, ⟨29, true, (58091/500000)⟩, ⟨158, false, (65483/100000)⟩, ⟨358, true, (344561/1000000)⟩, ⟨259, true, (188741/500000)⟩, ⟨258, true, (543857/1000000)⟩, ⟨124, false, (828319/1000000)⟩, ⟨234, true, (326247/1000000)⟩, ⟨58, false, (3263/4000)⟩, ⟨28, true, (223259/500000)⟩, ⟨178, true, (17477/125000)⟩, ⟨49, true, (44591/200000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨349, false, (407348392677/500000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 48, 50, 51, 52, 54, 56, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 74, 75, 78, 79, 80, 81, 82, 83, 87, 91, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 66, [105, 11, 36, 101, 39], ⟨236, true, (148917/1000000)⟩⟩, ⟨.polynomial 67, [102, 17, 99, 44, 72], ⟨369, true, (6743/40000)⟩⟩, ⟨.polynomial 114, [23, 95, 9, 97, 51], ⟨457, true, (1752/15625)⟩⟩, ⟨.polynomial 68, [7, 105, 110, 28, 90], ⟨168, true, (29883/250000)⟩⟩, ⟨.polynomial 16, [108, 19, 28, 100, 84], ⟨489, true, (163197/1000000)⟩⟩, ⟨.polynomial 69, [54, 89, 27, 114, 100, 115, 26], ⟨15, false, (429721/1000000)⟩⟩, ⟨.polynomial 70, [43, 115, 22, 37, 98, 41, 44], ⟨79, true, (117929/1000000)⟩⟩, ⟨.polynomial 71, [69, 115, 29, 63, 60, 73, 68], ⟨39, true, (6251/31250)⟩⟩]
def state29 : List Endpoint := [⟨39, true, (6251/31250)⟩, ⟨79, true, (117929/1000000)⟩, ⟨15, false, (429721/1000000)⟩, ⟨489, true, (163197/1000000)⟩, ⟨168, true, (29883/250000)⟩, ⟨457, true, (1752/15625)⟩, ⟨369, true, (6743/40000)⟩, ⟨236, true, (148917/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 72, [30, 1, 103, 0, 29, 116, 57], ⟨49, true, (69919/250000)⟩⟩, ⟨.polynomial 115, [74, 1, 27, 117, 28, 2, 58], ⟨89, true, (63867/250000)⟩⟩, ⟨.polynomial 116, [38, 15, 30, 121, 1, 63, 71], ⟨39, true, (11087/50000)⟩⟩, ⟨.polynomial 73, [34, 47, 28, 10, 110, 116, 63], ⟨256, true, (322843/1000000)⟩⟩, ⟨.polynomial 117, [107, 11, 66, 117, 33, 48, 64], ⟨267, true, (249711/1000000)⟩⟩, ⟨.polynomial 118, [36, 18, 30, 43, 35, 72, 63], ⟨249, true, (119351/250000)⟩⟩, ⟨.polynomial 18, [116, 124, 121, 26, 78, 112, 89], ⟨26, true, (55851/200000)⟩⟩, ⟨.polynomial 19, [18, 22, 110, 125, 46, 38, 65], ⟨47, true, (161859/1000000)⟩⟩]
def state30 : List Endpoint := [⟨47, true, (161859/1000000)⟩, ⟨26, true, (55851/200000)⟩, ⟨249, true, (119351/250000)⟩, ⟨267, true, (249711/1000000)⟩, ⟨256, true, (322843/1000000)⟩, ⟨39, true, (11087/50000)⟩, ⟨89, true, (63867/250000)⟩, ⟨49, true, (69919/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [110, 126, 123, 39, 26, 114, 91], ⟨46, true, (220689/1000000)⟩⟩, ⟨.polynomial 21, [13, 40, 111, 116, 25, 115, 92], ⟨146, true, (241767/1000000)⟩⟩, ⟨.polynomial 119, [6, 20, 34, 71, 77, 29, 68], ⟨269, true, (166261/500000)⟩⟩, ⟨.polynomial 23, [48, 114, 122, 22, 128, 125, 70], ⟨27, true, (13709/62500)⟩⟩, ⟨.polynomial 120, [5, 15, 122, 11, 127, 6, 107], ⟨469, true, (1267/6250)⟩⟩, ⟨.polynomial 76, [69, 113, 66, 120, 19, 114, 59], ⟨379, true, (7127/40000)⟩⟩, ⟨.polynomial 27, [126, 131, 32, 125, 86, 19, 111], ⟨578, true, (137063/1000000)⟩⟩, ⟨.polynomial 121, [85, 116, 45, 126, 76, 20, 84], ⟨357, true, (70649/500000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (70649/500000)⟩, ⟨578, true, (137063/1000000)⟩, ⟨379, true, (7127/40000)⟩, ⟨469, true, (1267/6250)⟩, ⟨27, true, (13709/62500)⟩, ⟨269, true, (166261/500000)⟩, ⟨146, true, (241767/1000000)⟩, ⟨46, true, (220689/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 78, [120, 79, 84, 119, 128, 117, 106], ⟨178, true, (148029/1000000)⟩⟩, ⟨.polynomial 79, [34, 132, 52, 127, 54, 119, 93], ⟨24, true, (409253/1000000)⟩⟩, ⟨.polynomial 80, [12, 133, 17, 128, 82, 120, 115], ⟨689, true, (1177/10000)⟩⟩, ⟨.polynomial 81, [50, 23, 44, 124, 126, 121, 79], ⟨568, true, (83659/500000)⟩⟩, ⟨.polynomial 122, [56, 118, 19, 46, 17, 75, 104], ⟨78, true, (51077/250000)⟩⟩, ⟨.polynomial 83, [139, 71, 43, 7, 35, 120, 79], ⟨79, true, (15759/125000)⟩⟩, ⟨.polynomial 84, [56, 75, 66, 121, 18, 72, 68], ⟨279, true, (230817/1000000)⟩⟩, ⟨.polynomial 123, [130, 121, 50, 122, 89, 73, 88], ⟨379, true, (9397/50000)⟩⟩]
def state32 : List Endpoint := [⟨379, true, (9397/50000)⟩, ⟨279, true, (230817/1000000)⟩, ⟨79, true, (15759/125000)⟩, ⟨78, true, (51077/250000)⟩, ⟨568, true, (83659/500000)⟩, ⟨689, true, (1177/10000)⟩, ⟨24, true, (409253/1000000)⟩, ⟨178, true, (148029/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨379, true, (9397/50000)⟩, ⟨279, true, (230817/1000000)⟩, ⟨79, true, (15759/125000)⟩, ⟨78, true, (51077/250000)⟩, ⟨568, true, (83659/500000)⟩, ⟨689, true, (1177/10000)⟩, ⟨24, true, (409253/1000000)⟩, ⟨178, true, (148029/1000000)⟩, ⟨357, true, (70649/500000)⟩, ⟨578, true, (137063/1000000)⟩, ⟨469, true, (1267/6250)⟩, ⟨27, true, (13709/62500)⟩, ⟨269, true, (166261/500000)⟩, ⟨146, true, (241767/1000000)⟩, ⟨46, true, (220689/1000000)⟩, ⟨47, true, (161859/1000000)⟩, ⟨26, true, (55851/200000)⟩, ⟨249, true, (119351/250000)⟩, ⟨267, true, (249711/1000000)⟩, ⟨256, true, (322843/1000000)⟩, ⟨39, true, (11087/50000)⟩, ⟨89, true, (63867/250000)⟩, ⟨49, true, (69919/250000)⟩, ⟨15, false, (429721/1000000)⟩, ⟨489, true, (163197/1000000)⟩, ⟨168, true, (29883/250000)⟩, ⟨457, true, (1752/15625)⟩, ⟨369, true, (6743/40000)⟩, ⟨236, true, (148917/1000000)⟩, ⟨189, true, (27447/200000)⟩, ⟨149, true, (6087/40000)⟩, ⟨139, true, (22927/200000)⟩, ⟨14, true, (153273/1000000)⟩, ⟨18, true, (73969/500000)⟩, ⟨13, true, (1777/15625)⟩, ⟨245, true, (402911/1000000)⟩, ⟨48, true, (199569/1000000)⟩, ⟨136, true, (215847/1000000)⟩, ⟨235, true, (25567/62500)⟩, ⟨36, true, (10599/50000)⟩, ⟨15, true, (105651/1000000)⟩, ⟨347, true, (378473/1000000)⟩, ⟨345, true, (182041/500000)⟩, ⟨125, true, (198277/500000)⟩, ⟨239, true, (254429/1000000)⟩, ⟨17, true, (24929/250000)⟩, ⟨678, true, (55229/500000)⟩, ⟨347, false, (261079/500000)⟩, ⟨237, true, (66833/200000)⟩, ⟨67, true, (183317/1000000)⟩, ⟨126, true, (11943/31250)⟩, ⟨156, false, (15113/31250)⟩, ⟨146, false, (373469/1000000)⟩, ⟨567, true, (49037/500000)⟩, ⟨267, false, (401413/1000000)⟩, ⟨378, false, (473767/1000000)⟩, ⟨269, false, (282479/500000)⟩, ⟨135, false, (653199/1000000)⟩, ⟨58, false, (3263/4000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨179, false, (147803307513/500000000000)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 41, 42, 43, 44, 45, 46, 53, 55, 58, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 76, 78, 82, 95, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [11, 100, 94], ⟨25, true, (12667/31250)⟩⟩, ⟨.polynomial 33, [17, 99, 94], ⟨28, true, (93051/200000)⟩⟩, ⟨.polynomial 34, [41, 16, 94], ⟨34, true, (525669/1000000)⟩⟩, ⟨.polynomial 124, [42, 101, 91], ⟨38, true, (19899/50000)⟩⟩, ⟨.polynomial 35, [19, 104, 30], ⟨45, true, (366987/1000000)⟩⟩, ⟨.polynomial 87, [105, 8, 14], ⟨58, true, (434371/1000000)⟩⟩, ⟨.polynomial 36, [34, 102, 98], ⟨234, true, (334917/1000000)⟩⟩, ⟨.polynomial 88, [103, 69, 59], ⟨124, false, (41309/50000)⟩⟩]
def state33 : List Endpoint := [⟨124, false, (41309/50000)⟩, ⟨234, true, (334917/1000000)⟩, ⟨58, true, (434371/1000000)⟩, ⟨45, true, (366987/1000000)⟩, ⟨38, true, (19899/50000)⟩, ⟨34, true, (525669/1000000)⟩, ⟨28, true, (93051/200000)⟩, ⟨25, true, (12667/31250)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 89, [27, 101, 12], ⟨258, true, (583161/1000000)⟩⟩, ⟨.polynomial 38, [103, 10, 91], ⟨259, true, (416817/1000000)⟩⟩, ⟨.polynomial 90, [60, 103, 35], ⟨128, true, (148677/250000)⟩⟩, ⟨.polynomial 125, [29, 104, 57], ⟨278, true, (453169/1000000)⟩⟩, ⟨.polynomial 91, [105, 24, 17], ⟨289, true, (271611/500000)⟩⟩, ⟨.polynomial 92, [105, 50, 26], ⟨134, true, (275307/500000)⟩⟩, ⟨.polynomial 93, [106, 41, 24], ⟨349, true, (92859/200000)⟩⟩, ⟨.polynomial 126, [72, 23, 99], ⟨137, false, (418901/1000000)⟩⟩]
def state34 : List Endpoint := [⟨137, false, (418901/1000000)⟩, ⟨349, true, (92859/200000)⟩, ⟨134, true, (275307/500000)⟩, ⟨289, true, (271611/500000)⟩, ⟨278, true, (453169/1000000)⟩, ⟨128, true, (148677/250000)⟩, ⟨259, true, (416817/1000000)⟩, ⟨258, true, (583161/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 94, [105, 104, 20], ⟨358, true, (176659/500000)⟩⟩, ⟨.polynomial 95, [25, 17, 99], ⟨359, true, (211119/500000)⟩⟩, ⟨.polynomial 40, [55, 106, 43], ⟨138, true, (428379/1000000)⟩⟩, ⟨.polynomial 127, [3, 19, 84], ⟨139, false, (65821/125000)⟩⟩, ⟨.polynomial 96, [46, 106, 104], ⟨145, true, (18633/62500)⟩⟩, ⟨.polynomial 97, [72, 81, 46], ⟨158, false, (622929/1000000)⟩⟩, ⟨.polynomial 98, [82, 81, 27], ⟨589, false, (1057/1600)⟩⟩, ⟨.polynomial 100, [39, 79], ⟨29, true, (62517/500000)⟩⟩]
def state35 : List Endpoint := [⟨29, true, (62517/500000)⟩, ⟨589, false, (1057/1600)⟩, ⟨158, false, (622929/1000000)⟩, ⟨145, true, (18633/62500)⟩, ⟨139, false, (65821/125000)⟩, ⟨138, true, (428379/1000000)⟩, ⟨359, true, (211119/500000)⟩, ⟨358, true, (176659/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 102, [74, 78], ⟨127, true, (116107/500000)⟩⟩, ⟨.polynomial 103, [6, 80], ⟨137, true, (22999/100000)⟩⟩, ⟨.polynomial 44, [19], ⟨123, true, (334917/1000000)⟩⟩, ⟨.polynomial 46, [6], ⟨134, false, (43867/62500)⟩⟩, ⟨.polynomial 46, [14], ⟨145, false, (224693/500000)⟩⟩, ⟨.polynomial 47, [71], ⟨135, false, (317959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [109, 124, 130, 41, 69, 58, 119], ⟨367, true, (116573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [110, 125, 131, 42, 67, 126, 118], ⟨478, true, (132433/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, true, (132433/1000000)⟩, ⟨367, true, (116573/1000000)⟩, ⟨135, false, (317959/500000)⟩, ⟨145, false, (224693/500000)⟩, ⟨134, false, (43867/62500)⟩, ⟨123, true, (334917/1000000)⟩, ⟨137, true, (22999/100000)⟩, ⟨127, true, (116107/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [111, 126, 132, 43, 26, 23], ⟨578, true, (27429/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [111, 126, 131, 49, 32, 104], ⟨256, false, (483909/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [112, 127, 132, 50, 10, 103], ⟨269, false, (563519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [113, 128, 133, 51, 30, 70, 122], ⟨456, true, (187913/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [114, 129, 134, 52, 58, 53, 60], ⟨469, true, (46641/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [115, 130, 135, 53, 82, 12, 44], ⟨167, true, (28967/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [116, 131, 136, 54, 71, 27], ⟨168, true, (120717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [117, 132, 137, 55, 41, 40, 120], ⟨679, true, (60389/500000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (60389/500000)⟩, ⟨168, true, (120717/1000000)⟩, ⟨167, true, (28967/200000)⟩, ⟨469, true, (46641/200000)⟩, ⟨456, true, (187913/1000000)⟩, ⟨269, false, (563519/1000000)⟩, ⟨256, false, (483909/1000000)⟩, ⟨578, true, (27429/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨679, true, (60389/500000)⟩, ⟨168, true, (120717/1000000)⟩, ⟨167, true, (28967/200000)⟩, ⟨469, true, (46641/200000)⟩, ⟨456, true, (187913/1000000)⟩, ⟨269, false, (563519/1000000)⟩, ⟨256, false, (483909/1000000)⟩, ⟨578, true, (27429/200000)⟩, ⟨478, true, (132433/1000000)⟩, ⟨367, true, (116573/1000000)⟩, ⟨135, false, (317959/500000)⟩, ⟨145, false, (224693/500000)⟩, ⟨134, false, (43867/62500)⟩, ⟨123, true, (334917/1000000)⟩, ⟨137, true, (22999/100000)⟩, ⟨127, true, (116107/500000)⟩, ⟨29, true, (62517/500000)⟩, ⟨589, false, (1057/1600)⟩, ⟨158, false, (622929/1000000)⟩, ⟨145, true, (18633/62500)⟩, ⟨139, false, (65821/125000)⟩, ⟨359, true, (211119/500000)⟩, ⟨358, true, (176659/500000)⟩, ⟨349, true, (92859/200000)⟩, ⟨134, true, (275307/500000)⟩, ⟨289, true, (271611/500000)⟩, ⟨278, true, (453169/1000000)⟩, ⟨128, true, (148677/250000)⟩, ⟨259, true, (416817/1000000)⟩, ⟨258, true, (583161/1000000)⟩, ⟨124, false, (41309/50000)⟩, ⟨234, true, (334917/1000000)⟩, ⟨45, true, (366987/1000000)⟩, ⟨38, true, (19899/50000)⟩, ⟨34, true, (525669/1000000)⟩, ⟨28, true, (93051/200000)⟩, ⟨25, true, (12667/31250)⟩, ⟨568, true, (83659/500000)⟩, ⟨24, true, (409253/1000000)⟩, ⟨178, true, (148029/1000000)⟩, ⟨357, true, (70649/500000)⟩, ⟨146, true, (241767/1000000)⟩, ⟨46, true, (220689/1000000)⟩, ⟨47, true, (161859/1000000)⟩, ⟨26, true, (55851/200000)⟩, ⟨39, true, (11087/50000)⟩, ⟨89, true, (63867/250000)⟩, ⟨49, true, (69919/250000)⟩, ⟨15, false, (429721/1000000)⟩, ⟨457, true, (1752/15625)⟩, ⟨236, true, (148917/1000000)⟩, ⟨189, true, (27447/200000)⟩, ⟨149, true, (6087/40000)⟩, ⟨139, true, (22927/200000)⟩, ⟨14, true, (153273/1000000)⟩, ⟨18, true, (73969/500000)⟩, ⟨13, true, (1777/15625)⟩, ⟨235, true, (25567/62500)⟩, ⟨36, true, (10599/50000)⟩, ⟨15, true, (105651/1000000)⟩, ⟨347, true, (378473/1000000)⟩, ⟨345, true, (182041/500000)⟩, ⟨125, true, (198277/500000)⟩, ⟨239, true, (254429/1000000)⟩, ⟨347, false, (261079/500000)⟩, ⟨237, true, (66833/200000)⟩, ⟨67, true, (183317/1000000)⟩, ⟨567, true, (49037/500000)⟩, ⟨58, false, (3263/4000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 44, 46, 47, 48, 53, 54, 55, 56, 60, 61, 62, 63, 66, 68, 69, 70, 71, 72, 73, 74, 78, 79, 80, 81, 82, 83, 84, 87, 88, 89, 93, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [87, 101, 106, 44, 46, 25], ⟨689, true, (129827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [86, 97, 107, 59, 44, 61, 9], ⟨467, true, (5561/31250)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [86, 51, 110, 45, 109, 54, 93], ⟨179, true, (3181/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,6, true⟩, [74, 70, 69, 111, 77, 9], ⟨267, false, (99977/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [87, 104, 108, 54, 40, 113, 36], ⟨56, true, (79363/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [88, 105, 109, 55, 67, 103, 24], ⟨156, true, (173243/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [89, 106, 110, 56, 108, 46, 55], ⟨567, true, (13041/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [84, 11, 104, 107, 41, 116], ⟨36, true, (106579/500000)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (106579/500000)⟩, ⟨567, true, (13041/125000)⟩, ⟨156, true, (173243/500000)⟩, ⟨56, true, (79363/200000)⟩, ⟨267, false, (99977/250000)⟩, ⟨179, true, (3181/31250)⟩, ⟨467, true, (5561/31250)⟩, ⟨689, true, (129827/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [85, 12, 105, 108, 64, 62, 67], ⟨16, true, (118483/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 2,3, false⟩, [86, 13, 106, 109, 40, 66], ⟨236, true, (149313/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [87, 14, 107, 110, 34, 108], ⟨136, true, (218197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [88, 15, 108, 111, 34, 32], ⟨369, true, (556/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [89, 16, 109, 112, 24, 31], ⟨146, false, (360319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [90, 17, 110, 113, 23, 24], ⟨156, false, (470859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [78, 12, 23, 114, 67, 66, 11], ⟨169, true, (117417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [25, 107, 29, 55, 25], ⟨137, false, (20081/50000)⟩⟩]
def state39 : List Endpoint := [⟨137, false, (20081/50000)⟩, ⟨169, true, (117417/1000000)⟩, ⟨156, false, (470859/1000000)⟩, ⟨146, false, (360319/1000000)⟩, ⟨369, true, (556/3125)⟩, ⟨136, true, (218197/1000000)⟩, ⟨236, true, (149313/1000000)⟩, ⟨16, true, (118483/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [26, 108, 30, 56, 77, 35], ⟨457, true, (119487/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 1,6, true⟩, [27, 109, 31, 57, 6, 3], ⟨167, false, (132733/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [94, 55, 114, 115, 31, 80, 45], ⟨126, true, (199699/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,7, true⟩, [95, 56, 115, 116, 84, 121, 45], ⟨267, true, (50459/200000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [96, 57, 116, 117, 83, 48, 45], ⟨269, true, (17247/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 113, 115, 4, 63, 16, 12], ⟨67, true, (98617/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [33, 114, 116, 5, 99, 34], ⟨347, false, (126817/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [34, 115, 117, 6, 116, 60, 24], ⟨678, true, (115749/1000000)⟩⟩]
def state40 : List Endpoint := [⟨678, true, (115749/1000000)⟩, ⟨347, false, (126817/250000)⟩, ⟨67, true, (98617/500000)⟩, ⟨269, true, (17247/50000)⟩, ⟨267, true, (50459/200000)⟩, ⟨126, true, (199699/500000)⟩, ⟨167, false, (132733/500000)⟩, ⟨457, true, (119487/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [10, 26, 17, 116, 60, 134, 68], ⟨27, true, (225863/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [42, 114, 115, 32, 134, 58, 70], ⟨37, true, (72713/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [43, 115, 116, 33, 85, 81, 133], ⟨17, true, (51257/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [44, 116, 117, 34, 21, 28, 12], ⟨167, true, (9383/62500)⟩⟩, ⟨.polynomial 0, [3, 136, 130], ⟨25, true, (411863/1000000)⟩⟩, ⟨.polynomial 50, [21, 71, 129], ⟨34, true, (526847/1000000)⟩⟩, ⟨.polynomial 51, [22, 136, 126], ⟨38, true, (199579/500000)⟩⟩, ⟨.polynomial 104, [74, 139, 14], ⟨45, true, (187173/500000)⟩⟩]
def state41 : List Endpoint := [⟨45, true, (187173/500000)⟩, ⟨38, true, (199579/500000)⟩, ⟨34, true, (526847/1000000)⟩, ⟨25, true, (411863/1000000)⟩, ⟨167, true, (9383/62500)⟩, ⟨17, true, (51257/500000)⟩, ⟨37, true, (72713/250000)⟩, ⟨27, true, (225863/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨45, true, (187173/500000)⟩, ⟨38, true, (199579/500000)⟩, ⟨34, true, (526847/1000000)⟩, ⟨25, true, (411863/1000000)⟩, ⟨167, true, (9383/62500)⟩, ⟨17, true, (51257/500000)⟩, ⟨37, true, (72713/250000)⟩, ⟨678, true, (115749/1000000)⟩, ⟨347, false, (126817/250000)⟩, ⟨67, true, (98617/500000)⟩, ⟨269, true, (17247/50000)⟩, ⟨267, true, (50459/200000)⟩, ⟨126, true, (199699/500000)⟩, ⟨167, false, (132733/500000)⟩, ⟨457, true, (119487/1000000)⟩, ⟨137, false, (20081/50000)⟩, ⟨156, false, (470859/1000000)⟩, ⟨146, false, (360319/1000000)⟩, ⟨369, true, (556/3125)⟩, ⟨136, true, (218197/1000000)⟩, ⟨236, true, (149313/1000000)⟩, ⟨16, true, (118483/1000000)⟩, ⟨567, true, (13041/125000)⟩, ⟨267, false, (99977/250000)⟩, ⟨179, true, (3181/31250)⟩, ⟨467, true, (5561/31250)⟩, ⟨689, true, (129827/1000000)⟩, ⟨679, true, (60389/500000)⟩, ⟨168, true, (120717/1000000)⟩, ⟨469, true, (46641/200000)⟩, ⟨456, true, (187913/1000000)⟩, ⟨269, false, (563519/1000000)⟩, ⟨578, true, (27429/200000)⟩, ⟨478, true, (132433/1000000)⟩, ⟨367, true, (116573/1000000)⟩, ⟨135, false, (317959/500000)⟩, ⟨134, false, (43867/62500)⟩, ⟨123, true, (334917/1000000)⟩, ⟨127, true, (116107/500000)⟩, ⟨29, true, (62517/500000)⟩, ⟨158, false, (622929/1000000)⟩, ⟨139, false, (65821/125000)⟩, ⟨359, true, (211119/500000)⟩, ⟨358, true, (176659/500000)⟩, ⟨259, true, (416817/1000000)⟩, ⟨258, true, (583161/1000000)⟩, ⟨124, false, (41309/50000)⟩, ⟨28, true, (93051/200000)⟩, ⟨24, true, (409253/1000000)⟩, ⟨178, true, (148029/1000000)⟩, ⟨357, true, (70649/500000)⟩, ⟨146, true, (241767/1000000)⟩, ⟨49, true, (69919/250000)⟩, ⟨15, false, (429721/1000000)⟩, ⟨189, true, (27447/200000)⟩, ⟨139, true, (22927/200000)⟩, ⟨14, true, (153273/1000000)⟩, ⟨58, false, (3263/4000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨129, false, (438890094589/1000000000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 41, 42, 44, 45, 47, 48, 50, 52, 53, 54, 60, 61, 62, 67, 70, 71, 72, 73, 79, 80, 83, 85, 86, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [20, 93, 89], ⟨234, true, (335313/1000000)⟩⟩, ⟨.polynomial 53, [92, 39, 82], ⟨125, true, (209107/500000)⟩⟩, ⟨.polynomial 54, [14, 92, 30], ⟨128, true, (122623/200000)⟩⟩, ⟨.polynomial 128, [14, 93, 10], ⟨278, true, (115261/250000)⟩⟩, ⟨.polynomial 55, [94, 14, 30], ⟨289, true, (567767/1000000)⟩⟩, ⟨.polynomial 2, [94, 91, 35], ⟨345, true, (373913/1000000)⟩⟩, ⟨.polynomial 105, [95, 25, 57], ⟨134, true, (138241/250000)⟩⟩, ⟨.polynomial 56, [96, 41, 32], ⟨347, true, (15501/40000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (15501/40000)⟩, ⟨134, true, (138241/250000)⟩, ⟨345, true, (373913/1000000)⟩, ⟨289, true, (567767/1000000)⟩, ⟨278, true, (115261/250000)⟩, ⟨128, true, (122623/200000)⟩, ⟨125, true, (209107/500000)⟩, ⟨234, true, (335313/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 106, [97, 26, 37], ⟨349, true, (4033/8000)⟩⟩, ⟨.polynomial 107, [28, 94, 37], ⟨138, true, (215957/500000)⟩⟩, ⟨.polynomial 129, [95, 28, 36], ⟨389, true, (400747/1000000)⟩⟩, ⟨.polynomial 108, [25, 94, 92], ⟨145, true, (305487/1000000)⟩⟩, ⟨.polynomial 130, [28, 34, 16], ⟨157, false, (216403/1000000)⟩⟩, ⟨.polynomial 58, [35, 92, 40], ⟨569, true, (159053/500000)⟩⟩, ⟨.polynomial 109, [46, 93, 92], ⟨589, true, (64629/200000)⟩⟩, ⟨.polynomial 4, [17, 101, 113, 104, 81], ⟨36, true, (106697/500000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (106697/500000)⟩, ⟨589, true, (64629/200000)⟩, ⟨569, true, (159053/500000)⟩, ⟨157, false, (216403/1000000)⟩, ⟨145, true, (305487/1000000)⟩, ⟨389, true, (400747/1000000)⟩, ⟨138, true, (215957/500000)⟩, ⟨349, true, (4033/8000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [15, 103, 53, 10, 52], ⟨235, true, (434781/1000000)⟩⟩, ⟨.polynomial 131, [0, 72, 54, 59, 52], ⟨239, true, (60151/200000)⟩⟩, ⟨.polynomial 6, [11, 104, 107, 105, 84], ⟨136, true, (218669/1000000)⟩⟩, ⟨.polynomial 132, [108, 61, 10, 105, 85], ⟨369, true, (92957/500000)⟩⟩, ⟨.polynomial 7, [68, 104, 20, 112, 91], ⟨48, true, (21949/100000)⟩⟩, ⟨.polynomial 8, [115, 105, 113, 9, 92], ⟨148, true, (52051/250000)⟩⟩, ⟨.polynomial 133, [5, 10, 20, 16, 57], ⟨245, true, (28423/62500)⟩⟩, ⟨.polynomial 61, [17, 104, 73, 11, 58], ⟨457, true, (383/3125)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (383/3125)⟩, ⟨245, true, (28423/62500)⟩, ⟨148, true, (52051/250000)⟩, ⟨48, true, (21949/100000)⟩, ⟨369, true, (92957/500000)⟩, ⟨136, true, (218669/1000000)⟩, ⟨239, true, (60151/200000)⟩, ⟨235, true, (434781/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [123, 17, 80, 61, 70], ⟨13, true, (62189/500000)⟩⟩, ⟨.polynomial 11, [124, 105, 121, 23, 78], ⟨129, true, (27659/250000)⟩⟩, ⟨.polynomial 63, [125, 80, 122, 23, 94], ⟨18, true, (158997/1000000)⟩⟩, ⟨.polynomial 112, [2, 110, 32, 20, 42], ⟨14, true, (33989/200000)⟩⟩, ⟨.polynomial 12, [3, 108, 124, 115, 69], ⟨15, true, (116739/1000000)⟩⟩, ⟨.polynomial 12, [4, 109, 125, 116, 82], ⟨139, true, (143049/1000000)⟩⟩, ⟨.polynomial 64, [23, 54, 0, 113, 45], ⟨149, true, (6931/40000)⟩⟩, ⟨.polynomial 65, [21, 55, 1, 80, 46], ⟨189, true, (32439/200000)⟩⟩]
def state45 : List Endpoint := [⟨189, true, (32439/200000)⟩, ⟨149, true, (6931/40000)⟩, ⟨139, true, (143049/1000000)⟩, ⟨15, true, (116739/1000000)⟩, ⟨14, true, (33989/200000)⟩, ⟨18, true, (158997/1000000)⟩, ⟨129, true, (27659/250000)⟩, ⟨13, true, (62189/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [125, 13, 44, 121, 49], ⟨236, true, (6381/40000)⟩⟩, ⟨.polynomial 68, [6, 123, 128, 30, 109], ⟨168, true, (125507/1000000)⟩⟩, ⟨.polynomial 16, [126, 19, 29, 118, 103], ⟨489, true, (2742/15625)⟩⟩, ⟨.polynomial 69, [28, 132, 118, 133, 27, 6, 108], ⟨137, true, (29267/125000)⟩⟩, ⟨.polynomial 69, [51, 109, 29, 133, 119, 134, 28], ⟨15, false, (387261/1000000)⟩⟩, ⟨.polynomial 134, [117, 43, 7, 134, 79, 42, 72], ⟨79, true, (131523/1000000)⟩⟩, ⟨.polynomial 71, [37, 134, 31, 77, 75, 90, 84], ⟨39, true, (46961/200000)⟩⟩, ⟨.polynomial 72, [32, 1, 122, 0, 31, 135, 54], ⟨49, true, (325193/1000000)⟩⟩]
def state46 : List Endpoint := [⟨49, true, (325193/1000000)⟩, ⟨39, true, (46961/200000)⟩, ⟨79, true, (131523/1000000)⟩, ⟨15, false, (387261/1000000)⟩, ⟨137, true, (29267/125000)⟩, ⟨489, true, (2742/15625)⟩, ⟨168, true, (125507/1000000)⟩, ⟨236, true, (6381/40000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 116, [42, 14, 31, 139, 0, 77, 86], ⟨39, true, (2073/8000)⟩⟩, ⟨.polynomial 73, [35, 53, 29, 8, 128, 134, 77], ⟨256, true, (88327/250000)⟩⟩, ⟨.polynomial 117, [125, 9, 6, 135, 34, 54, 78], ⟨267, true, (272681/1000000)⟩⟩, ⟨.polynomial 135, [121, 55, 11, 0, 67, 133, 74], ⟨178, true, (80599/500000)⟩⟩, ⟨.polynomial 118, [38, 18, 32, 26, 37, 88, 79], ⟨249, true, (22879/40000)⟩⟩, ⟨.polynomial 18, [135, 143, 140, 28, 92, 131, 110], ⟨26, true, (72043/250000)⟩⟩, ⟨.polynomial 19, [18, 96, 129, 144, 51, 40, 81], ⟨47, true, (17649/100000)⟩⟩, ⟨.polynomial 20, [129, 145, 142, 41, 26, 133, 112], ⟨46, true, (113329/500000)⟩⟩]
def state47 : List Endpoint := [⟨46, true, (113329/500000)⟩, ⟨47, true, (17649/100000)⟩, ⟨26, true, (72043/250000)⟩, ⟨249, true, (22879/40000)⟩, ⟨178, true, (80599/500000)⟩, ⟨267, true, (272681/1000000)⟩, ⟨256, true, (88327/250000)⟩, ⟨39, true, (2073/8000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨46, true, (113329/500000)⟩, ⟨47, true, (17649/100000)⟩, ⟨26, true, (72043/250000)⟩, ⟨249, true, (22879/40000)⟩, ⟨178, true, (80599/500000)⟩, ⟨267, true, (272681/1000000)⟩, ⟨256, true, (88327/250000)⟩, ⟨39, true, (2073/8000)⟩, ⟨49, true, (325193/1000000)⟩, ⟨15, false, (387261/1000000)⟩, ⟨489, true, (2742/15625)⟩, ⟨168, true, (125507/1000000)⟩, ⟨236, true, (6381/40000)⟩, ⟨189, true, (32439/200000)⟩, ⟨149, true, (6931/40000)⟩, ⟨139, true, (143049/1000000)⟩, ⟨15, true, (116739/1000000)⟩, ⟨14, true, (33989/200000)⟩, ⟨18, true, (158997/1000000)⟩, ⟨129, true, (27659/250000)⟩, ⟨13, true, (62189/500000)⟩, ⟨457, true, (383/3125)⟩, ⟨245, true, (28423/62500)⟩, ⟨148, true, (52051/250000)⟩, ⟨48, true, (21949/100000)⟩, ⟨369, true, (92957/500000)⟩, ⟨136, true, (218669/1000000)⟩, ⟨239, true, (60151/200000)⟩, ⟨235, true, (434781/1000000)⟩, ⟨36, true, (106697/500000)⟩, ⟨589, true, (64629/200000)⟩, ⟨569, true, (159053/500000)⟩, ⟨157, false, (216403/1000000)⟩, ⟨145, true, (305487/1000000)⟩, ⟨389, true, (400747/1000000)⟩, ⟨138, true, (215957/500000)⟩, ⟨347, true, (15501/40000)⟩, ⟨134, true, (138241/250000)⟩, ⟨345, true, (373913/1000000)⟩, ⟨278, true, (115261/250000)⟩, ⟨128, true, (122623/200000)⟩, ⟨125, true, (209107/500000)⟩, ⟨234, true, (335313/1000000)⟩, ⟨45, true, (187173/500000)⟩, ⟨38, true, (199579/500000)⟩, ⟨25, true, (411863/1000000)⟩, ⟨167, true, (9383/62500)⟩, ⟨17, true, (51257/500000)⟩, ⟨347, false, (126817/250000)⟩, ⟨67, true, (98617/500000)⟩, ⟨126, true, (199699/500000)⟩, ⟨167, false, (132733/500000)⟩, ⟨137, false, (20081/50000)⟩, ⟨156, false, (470859/1000000)⟩, ⟨146, false, (360319/1000000)⟩, ⟨16, true, (118483/1000000)⟩, ⟨567, true, (13041/125000)⟩, ⟨267, false, (99977/250000)⟩, ⟨179, true, (3181/31250)⟩, ⟨679, true, (60389/500000)⟩, ⟨269, false, (563519/1000000)⟩, ⟨478, true, (132433/1000000)⟩, ⟨367, true, (116573/1000000)⟩, ⟨135, false, (317959/500000)⟩, ⟨134, false, (43867/62500)⟩, ⟨123, true, (334917/1000000)⟩, ⟨127, true, (116107/500000)⟩, ⟨158, false, (622929/1000000)⟩, ⟨358, true, (176659/500000)⟩, ⟨259, true, (416817/1000000)⟩, ⟨258, true, (583161/1000000)⟩, ⟨124, false, (41309/50000)⟩, ⟨28, true, (93051/200000)⟩, ⟨58, false, (3263/4000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (537041/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 52, 53, 56, 57, 60, 61, 63, 64, 65, 69, 70, 71, 72, 75, 79, 81, 82, 83, 84, 85, 86, 88, 91, 92, 93, 94, 95, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 136, [83, 63, 13, 28, 19, 68, 40], ⟨359, false, (179621/250000)⟩⟩, ⟨.polynomial 21, [12, 39, 98, 103, 24, 102, 82], ⟨146, true, (125323/500000)⟩⟩, ⟨.polynomial 119, [8, 17, 33, 67, 71, 28, 65], ⟨269, true, (19517/50000)⟩⟩, ⟨.polynomial 137, [86, 66, 33, 68, 72, 38, 73], ⟨139, false, (224523/500000)⟩⟩, ⟨.polynomial 120, [6, 14, 109, 12, 114, 7, 95], ⟨469, true, (117113/500000)⟩⟩, ⟨.polynomial 76, [67, 100, 64, 107, 30, 101, 58], ⟨379, true, (197387/1000000)⟩⟩, ⟨.polynomial 27, [113, 118, 30, 112, 78, 27, 98], ⟨578, true, (149827/1000000)⟩⟩, ⟨.polynomial 138, [121, 101, 26, 119, 118, 113, 39], ⟨29, true, (3187/25000)⟩⟩]
def state48 : List Endpoint := [⟨29, true, (3187/25000)⟩, ⟨578, true, (149827/1000000)⟩, ⟨379, true, (197387/1000000)⟩, ⟨469, true, (117113/500000)⟩, ⟨139, false, (224523/500000)⟩, ⟨269, true, (19517/50000)⟩, ⟨146, true, (125323/500000)⟩, ⟨359, false, (179621/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 121, [50, 104, 45, 114, 73, 29, 79], ⟨357, true, (149673/1000000)⟩⟩, ⟨.polynomial 139, [54, 55, 115, 64, 121, 59, 62], ⟨27, true, (46721/200000)⟩⟩, ⟨.polynomial 140, [54, 68, 44, 57, 17, 14, 62], ⟨89, true, (38433/125000)⟩⟩, ⟨.polynomial 141, [53, 107, 49, 77, 39, 109, 97], ⟨137, true, (244047/1000000)⟩⟩, ⟨.polynomial 142, [28, 71, 107, 61, 123, 68, 63], ⟨59, true, (158757/1000000)⟩⟩, ⟨.polynomial 79, [35, 123, 56, 118, 58, 110, 88], ⟨24, true, (111467/250000)⟩⟩, ⟨.polynomial 80, [17, 124, 22, 119, 6, 111, 106], ⟨689, true, (17263/125000)⟩⟩, ⟨.polynomial 81, [53, 26, 48, 115, 117, 112, 79], ⟨568, true, (178441/1000000)⟩⟩]
def state49 : List Endpoint := [⟨568, true, (178441/1000000)⟩, ⟨689, true, (17263/125000)⟩, ⟨24, true, (111467/250000)⟩, ⟨59, true, (158757/1000000)⟩, ⟨137, true, (244047/1000000)⟩, ⟨89, true, (38433/125000)⟩, ⟨27, true, (46721/200000)⟩, ⟨357, true, (149673/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 143, [2, 109, 24, 55, 8, 77, 101], ⟨78, true, (240759/1000000)⟩⟩, ⟨.polynomial 144, [126, 110, 31, 56, 36, 78, 102], ⟨178, true, (167017/1000000)⟩⟩, ⟨.polynomial 83, [131, 76, 34, 12, 38, 112, 81], ⟨79, true, (140293/1000000)⟩⟩, ⟨.polynomial 84, [60, 78, 69, 113, 25, 77, 72], ⟨279, true, (262539/1000000)⟩⟩, ⟨.polynomial 123, [122, 113, 55, 114, 88, 78, 87], ⟨379, true, (20233/100000)⟩⟩, ⟨.polynomial 145, [100, 97, 27], ⟨25, false, (27309/40000)⟩⟩, ⟨.polynomial 32, [12, 134, 128], ⟨25, true, (83921/200000)⟩⟩, ⟨.polynomial 33, [25, 133, 128], ⟨28, true, (118543/250000)⟩⟩]
def state50 : List Endpoint := [⟨28, true, (118543/250000)⟩, ⟨25, true, (83921/200000)⟩, ⟨25, false, (27309/40000)⟩, ⟨379, true, (20233/100000)⟩, ⟨279, true, (262539/1000000)⟩, ⟨79, true, (140293/1000000)⟩, ⟨178, true, (167017/1000000)⟩, ⟨78, true, (240759/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨28, true, (118543/250000)⟩, ⟨25, true, (83921/200000)⟩, ⟨25, false, (27309/40000)⟩, ⟨379, true, (20233/100000)⟩, ⟨279, true, (262539/1000000)⟩, ⟨79, true, (140293/1000000)⟩, ⟨178, true, (167017/1000000)⟩, ⟨78, true, (240759/1000000)⟩, ⟨568, true, (178441/1000000)⟩, ⟨689, true, (17263/125000)⟩, ⟨24, true, (111467/250000)⟩, ⟨59, true, (158757/1000000)⟩, ⟨137, true, (244047/1000000)⟩, ⟨89, true, (38433/125000)⟩, ⟨27, true, (46721/200000)⟩, ⟨357, true, (149673/1000000)⟩, ⟨578, true, (149827/1000000)⟩, ⟨469, true, (117113/500000)⟩, ⟨139, false, (224523/500000)⟩, ⟨269, true, (19517/50000)⟩, ⟨146, true, (125323/500000)⟩, ⟨359, false, (179621/250000)⟩, ⟨46, true, (113329/500000)⟩, ⟨47, true, (17649/100000)⟩, ⟨26, true, (72043/250000)⟩, ⟨249, true, (22879/40000)⟩, ⟨267, true, (272681/1000000)⟩, ⟨256, true, (88327/250000)⟩, ⟨39, true, (2073/8000)⟩, ⟨49, true, (325193/1000000)⟩, ⟨15, false, (387261/1000000)⟩, ⟨489, true, (2742/15625)⟩, ⟨168, true, (125507/1000000)⟩, ⟨236, true, (6381/40000)⟩, ⟨149, true, (6931/40000)⟩, ⟨139, true, (143049/1000000)⟩, ⟨15, true, (116739/1000000)⟩, ⟨14, true, (33989/200000)⟩, ⟨18, true, (158997/1000000)⟩, ⟨129, true, (27659/250000)⟩, ⟨13, true, (62189/500000)⟩, ⟨457, true, (383/3125)⟩, ⟨245, true, (28423/62500)⟩, ⟨48, true, (21949/100000)⟩, ⟨369, true, (92957/500000)⟩, ⟨136, true, (218669/1000000)⟩, ⟨239, true, (60151/200000)⟩, ⟨235, true, (434781/1000000)⟩, ⟨36, true, (106697/500000)⟩, ⟨347, true, (15501/40000)⟩, ⟨345, true, (373913/1000000)⟩, ⟨125, true, (209107/500000)⟩, ⟨17, true, (51257/500000)⟩, ⟨347, false, (126817/250000)⟩, ⟨67, true, (98617/500000)⟩, ⟨126, true, (199699/500000)⟩, ⟨156, false, (470859/1000000)⟩, ⟨146, false, (360319/1000000)⟩, ⟨567, true, (13041/125000)⟩, ⟨267, false, (99977/250000)⟩, ⟨269, false, (563519/1000000)⟩, ⟨58, false, (3263/4000)⟩, ⟨569, false, (12987/25000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨234, false, (323959022859/500000000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 60, 62, 65, 71, 72, 73, 74, 77, 78, 80, 81, 84, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 34, [48, 22, 92], ⟨34, true, (133263/250000)⟩⟩, ⟨.polynomial 124, [49, 98, 89], ⟨38, true, (199697/500000)⟩⟩, ⟨.polynomial 35, [25, 101, 43], ⟨45, true, (7841/20000)⟩⟩, ⟨.polynomial 87, [102, 10, 19], ⟨58, true, (241793/500000)⟩⟩, ⟨.polynomial 36, [37, 100, 96], ⟨234, true, (13821/40000)⟩⟩, ⟨.polynomial 88, [101, 70, 62], ⟨124, false, (81303/100000)⟩⟩, ⟨.polynomial 146, [33, 71, 62], ⟨125, false, (331631/500000)⟩⟩, ⟨.polynomial 89, [34, 100, 15], ⟨258, true, (624749/1000000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (624749/1000000)⟩, ⟨125, false, (331631/500000)⟩, ⟨124, false, (81303/100000)⟩, ⟨234, true, (13821/40000)⟩, ⟨58, true, (241793/500000)⟩, ⟨45, true, (7841/20000)⟩, ⟨38, true, (199697/500000)⟩, ⟨34, true, (133263/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [102, 12, 90], ⟨259, true, (448539/1000000)⟩⟩, ⟨.polynomial 90, [64, 102, 41], ⟨128, true, (123581/200000)⟩⟩, ⟨.polynomial 91, [103, 29, 19], ⟨289, true, (155361/250000)⟩⟩, ⟨.polynomial 92, [103, 56, 31], ⟨134, true, (112463/200000)⟩⟩, ⟨.polynomial 93, [104, 56, 29], ⟨349, true, (25657/50000)⟩⟩, ⟨.polynomial 94, [102, 101, 21], ⟨358, true, (364441/1000000)⟩⟩, ⟨.polynomial 95, [29, 17, 96], ⟨359, true, (445003/1000000)⟩⟩, ⟨.polynomial 96, [56, 101, 99], ⟨145, true, (3857/12500)⟩⟩]
def state52 : List Endpoint := [⟨145, true, (3857/12500)⟩, ⟨359, true, (445003/1000000)⟩, ⟨358, true, (364441/1000000)⟩, ⟨349, true, (25657/50000)⟩, ⟨134, true, (112463/200000)⟩, ⟨289, true, (155361/250000)⟩, ⟨128, true, (123581/200000)⟩, ⟨259, true, (448539/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 147, [100, 32, 22], ⟨158, true, (102461/250000)⟩⟩, ⟨.polynomial 98, [80, 79, 26], ⟨589, false, (640221/1000000)⟩⟩, ⟨.polynomial 100, [42, 78], ⟨29, true, (16179/125000)⟩⟩, ⟨.polynomial 102, [74, 78], ⟨127, true, (121633/500000)⟩⟩, ⟨.polynomial 44, [15], ⟨123, true, (13821/40000)⟩⟩, ⟨.polynomial 46, [5], ⟨134, false, (8643/12500)⟩⟩, ⟨.polynomial 46, [10], ⟨145, false, (87537/200000)⟩⟩, ⟨.polynomial 47, [73], ⟨135, false, (626087/1000000)⟩⟩]
def state53 : List Endpoint := [⟨135, false, (626087/1000000)⟩, ⟨145, false, (87537/200000)⟩, ⟨134, false, (8643/12500)⟩, ⟨123, true, (13821/40000)⟩, ⟨127, true, (121633/500000)⟩, ⟨29, true, (16179/125000)⟩, ⟨589, false, (640221/1000000)⟩, ⟨158, true, (102461/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [26, 118, 123, 38, 67, 119, 111], ⟨478, true, (135567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [104, 118, 122, 49, 26, 97], ⟨256, false, (481591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [105, 119, 123, 50, 7, 97], ⟨269, false, (140701/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [106, 120, 124, 51, 24, 69, 114], ⟨456, true, (6263/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [107, 121, 125, 52, 57, 53, 59], ⟨469, true, (16517/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [108, 122, 126, 53, 25, 21], ⟨568, true, (180161/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [109, 123, 127, 54, 82, 10, 36], ⟨167, true, (78941/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [110, 124, 128, 55, 69, 21], ⟨168, true, (63143/500000)⟩⟩]
def state54 : List Endpoint := [⟨168, true, (63143/500000)⟩, ⟨167, true, (78941/500000)⟩, ⟨568, true, (180161/1000000)⟩, ⟨469, true, (16517/62500)⟩, ⟨456, true, (6263/31250)⟩, ⟨269, false, (140701/250000)⟩, ⟨256, false, (481591/1000000)⟩, ⟨478, true, (135567/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [111, 125, 129, 56, 37, 36, 113], ⟨679, true, (64123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [112, 126, 130, 57, 46, 22], ⟨689, true, (30199/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [111, 122, 131, 82, 57, 83, 9], ⟨467, true, (183963/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [111, 76, 134, 58, 133, 69, 118], ⟨179, true, (104927/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 2,4, true⟩, [100, 94, 90, 135, 116, 110, 132], ⟨247, false, (282793/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [112, 129, 133, 70, 38, 137, 34], ⟨56, true, (41673/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [113, 130, 134, 71, 89, 128, 22], ⟨156, true, (44629/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [114, 131, 135, 72, 133, 54, 80], ⟨567, true, (27103/250000)⟩⟩]
def state55 : List Endpoint := [⟨567, true, (27103/250000)⟩, ⟨156, true, (44629/125000)⟩, ⟨56, true, (41673/100000)⟩, ⟨247, false, (282793/500000)⟩, ⟨179, true, (104927/1000000)⟩, ⟨467, true, (183963/1000000)⟩, ⟨689, true, (30199/200000)⟩, ⟨679, true, (64123/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨567, true, (27103/250000)⟩, ⟨156, true, (44629/125000)⟩, ⟨56, true, (41673/100000)⟩, ⟨247, false, (282793/500000)⟩, ⟨179, true, (104927/1000000)⟩, ⟨467, true, (183963/1000000)⟩, ⟨689, true, (30199/200000)⟩, ⟨679, true, (64123/500000)⟩, ⟨168, true, (63143/500000)⟩, ⟨167, true, (78941/500000)⟩, ⟨568, true, (180161/1000000)⟩, ⟨469, true, (16517/62500)⟩, ⟨456, true, (6263/31250)⟩, ⟨269, false, (140701/250000)⟩, ⟨256, false, (481591/1000000)⟩, ⟨478, true, (135567/1000000)⟩, ⟨135, false, (626087/1000000)⟩, ⟨145, false, (87537/200000)⟩, ⟨134, false, (8643/12500)⟩, ⟨123, true, (13821/40000)⟩, ⟨127, true, (121633/500000)⟩, ⟨589, false, (640221/1000000)⟩, ⟨158, true, (102461/250000)⟩, ⟨145, true, (3857/12500)⟩, ⟨359, true, (445003/1000000)⟩, ⟨358, true, (364441/1000000)⟩, ⟨349, true, (25657/50000)⟩, ⟨134, true, (112463/200000)⟩, ⟨289, true, (155361/250000)⟩, ⟨128, true, (123581/200000)⟩, ⟨259, true, (448539/1000000)⟩, ⟨125, false, (331631/500000)⟩, ⟨124, false, (81303/100000)⟩, ⟨234, true, (13821/40000)⟩, ⟨38, true, (199697/500000)⟩, ⟨34, true, (133263/250000)⟩, ⟨28, true, (118543/250000)⟩, ⟨25, true, (83921/200000)⟩, ⟨379, true, (20233/100000)⟩, ⟨279, true, (262539/1000000)⟩, ⟨178, true, (167017/1000000)⟩, ⟨24, true, (111467/250000)⟩, ⟨59, true, (158757/1000000)⟩, ⟨137, true, (244047/1000000)⟩, ⟨357, true, (149673/1000000)⟩, ⟨139, false, (224523/500000)⟩, ⟨146, true, (125323/500000)⟩, ⟨359, false, (179621/250000)⟩, ⟨46, true, (113329/500000)⟩, ⟨47, true, (17649/100000)⟩, ⟨26, true, (72043/250000)⟩, ⟨267, true, (272681/1000000)⟩, ⟨256, true, (88327/250000)⟩, ⟨39, true, (2073/8000)⟩, ⟨15, false, (387261/1000000)⟩, ⟨236, true, (6381/40000)⟩, ⟨149, true, (6931/40000)⟩, ⟨139, true, (143049/1000000)⟩, ⟨15, true, (116739/1000000)⟩, ⟨14, true, (33989/200000)⟩, ⟨18, true, (158997/1000000)⟩, ⟨129, true, (27659/250000)⟩, ⟨13, true, (62189/500000)⟩, ⟨136, true, (218669/1000000)⟩, ⟨239, true, (60151/200000)⟩, ⟨235, true, (434781/1000000)⟩, ⟨345, true, (373913/1000000)⟩, ⟨125, true, (209107/500000)⟩, ⟨347, false, (126817/250000)⟩, ⟨58, false, (3263/4000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107288421461/200000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 38, 39, 40, 41, 43, 44, 46, 50, 51, 52, 55, 58, 60, 61, 62, 63, 64, 66, 67, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 85, 86, 87, 90, 91, 93, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,6, false⟩, [31, 90, 20, 100, 55, 95, 63], ⟨367, true, (29987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [78, 13, 96, 99, 36, 107], ⟨36, true, (2683/12500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [79, 14, 97, 100, 64, 61, 60], ⟨16, true, (817/6250)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [80, 15, 98, 101, 30, 99], ⟨136, true, (44109/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [81, 16, 99, 102, 30, 28], ⟨369, true, (48073/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [82, 17, 100, 103, 23, 28], ⟨146, false, (17599/50000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [83, 18, 101, 104, 22, 23], ⟨156, false, (3701/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [84, 19, 102, 105, 54, 82], ⟨569, false, (253027/500000)⟩⟩]
def state56 : List Endpoint := [⟨569, false, (253027/500000)⟩, ⟨156, false, (3701/8000)⟩, ⟨146, false, (17599/50000)⟩, ⟨369, true, (48073/250000)⟩, ⟨136, true, (44109/200000)⟩, ⟨16, true, (817/6250)⟩, ⟨36, true, (2683/12500)⟩, ⟨367, true, (29987/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 1,9, true⟩, [76, 13, 7, 106, 65, 64, 12], ⟨169, true, (134913/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [25, 99, 52, 53, 25], ⟨137, false, (191707/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [26, 100, 53, 54, 76, 33], ⟨457, true, (64653/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [27, 101, 54, 55, 36, 33], ⟨578, true, (9507/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 1,6, true⟩, [28, 102, 55, 56, 8, 5], ⟨167, false, (250551/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [89, 23, 107, 108, 32, 80, 42], ⟨126, true, (414749/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [90, 24, 108, 109, 78, 44, 42], ⟨269, true, (78947/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 105, 107, 4, 48, 80, 34], ⟨237, true, (36449/100000)⟩⟩]
def state57 : List Endpoint := [⟨237, true, (36449/100000)⟩, ⟨269, true, (78947/200000)⟩, ⟨126, true, (414749/1000000)⟩, ⟨167, false, (250551/1000000)⟩, ⟨578, true, (9507/62500)⟩, ⟨457, true, (64653/500000)⟩, ⟨137, false, (191707/500000)⟩, ⟨169, true, (134913/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [33, 106, 108, 5, 107, 26, 24], ⟨678, true, (121353/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [10, 26, 17, 107, 54, 124, 67], ⟨27, true, (15231/62500)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [10, 25, 106, 18, 85, 4, 79], ⟨127, true, (244471/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [11, 26, 107, 19, 115, 15, 76], ⟨137, true, (257027/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [41, 107, 108, 8, 126, 54, 73], ⟨37, true, (39973/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,1, true⟩, [42, 108, 109, 9, 79, 81, 125], ⟨17, true, (21207/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [43, 109, 110, 10, 23, 30, 13], ⟨167, true, (80927/500000)⟩⟩, ⟨.polynomial 0, [5, 128, 123], ⟨25, true, (6714/15625)⟩⟩]
def state58 : List Endpoint := [⟨25, true, (6714/15625)⟩, ⟨167, true, (80927/500000)⟩, ⟨17, true, (21207/200000)⟩, ⟨37, true, (39973/125000)⟩, ⟨137, true, (257027/1000000)⟩, ⟨127, true, (244471/1000000)⟩, ⟨27, true, (15231/62500)⟩, ⟨678, true, (121353/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨25, true, (6714/15625)⟩, ⟨167, true, (80927/500000)⟩, ⟨17, true, (21207/200000)⟩, ⟨37, true, (39973/125000)⟩, ⟨137, true, (257027/1000000)⟩, ⟨127, true, (244471/1000000)⟩, ⟨27, true, (15231/62500)⟩, ⟨678, true, (121353/1000000)⟩, ⟨237, true, (36449/100000)⟩, ⟨269, true, (78947/200000)⟩, ⟨126, true, (414749/1000000)⟩, ⟨167, false, (250551/1000000)⟩, ⟨578, true, (9507/62500)⟩, ⟨457, true, (64653/500000)⟩, ⟨137, false, (191707/500000)⟩, ⟨156, false, (3701/8000)⟩, ⟨146, false, (17599/50000)⟩, ⟨369, true, (48073/250000)⟩, ⟨136, true, (44109/200000)⟩, ⟨16, true, (817/6250)⟩, ⟨36, true, (2683/12500)⟩, ⟨367, true, (29987/250000)⟩, ⟨567, true, (27103/250000)⟩, ⟨56, true, (41673/100000)⟩, ⟨247, false, (282793/500000)⟩, ⟨179, true, (104927/1000000)⟩, ⟨467, true, (183963/1000000)⟩, ⟨689, true, (30199/200000)⟩, ⟨679, true, (64123/500000)⟩, ⟨168, true, (63143/500000)⟩, ⟨568, true, (180161/1000000)⟩, ⟨469, true, (16517/62500)⟩, ⟨456, true, (6263/31250)⟩, ⟨269, false, (140701/250000)⟩, ⟨256, false, (481591/1000000)⟩, ⟨478, true, (135567/1000000)⟩, ⟨135, false, (626087/1000000)⟩, ⟨134, false, (8643/12500)⟩, ⟨123, true, (13821/40000)⟩, ⟨359, true, (445003/1000000)⟩, ⟨259, true, (448539/1000000)⟩, ⟨125, false, (331631/500000)⟩, ⟨124, false, (81303/100000)⟩, ⟨234, true, (13821/40000)⟩, ⟨28, true, (118543/250000)⟩, ⟨379, true, (20233/100000)⟩, ⟨279, true, (262539/1000000)⟩, ⟨178, true, (167017/1000000)⟩, ⟨24, true, (111467/250000)⟩, ⟨59, true, (158757/1000000)⟩, ⟨357, true, (149673/1000000)⟩, ⟨139, false, (224523/500000)⟩, ⟨146, true, (125323/500000)⟩, ⟨46, true, (113329/500000)⟩, ⟨47, true, (17649/100000)⟩, ⟨267, true, (272681/1000000)⟩, ⟨256, true, (88327/250000)⟩, ⟨15, false, (387261/1000000)⟩, ⟨139, true, (143049/1000000)⟩, ⟨129, true, (27659/250000)⟩, ⟨58, false, (3263/4000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨456, false, (55479/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨29, false, (458443528933/1000000000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 48, 54, 55, 56, 57, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 73, 75, 76, 78, 81, 85, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 50, [20, 53, 89], ⟨34, true, (267149/500000)⟩⟩, ⟨.polynomial 148, [4, 97, 51], ⟨35, true, (562457/1000000)⟩⟩, ⟨.polynomial 51, [22, 96, 87], ⟨38, true, (1252/3125)⟩⟩, ⟨.polynomial 104, [57, 99, 16], ⟨45, true, (99699/250000)⟩⟩, ⟨.polynomial 53, [95, 9, 85], ⟨125, true, (430471/1000000)⟩⟩, ⟨.polynomial 149, [61, 95, 35], ⟨258, true, (626469/1000000)⟩⟩, ⟨.polynomial 54, [16, 96, 35], ⟨128, true, (126807/200000)⟩⟩, ⟨.polynomial 128, [62, 97, 14], ⟨278, true, (243517/500000)⟩⟩]
def state59 : List Endpoint := [⟨278, true, (243517/500000)⟩, ⟨128, true, (126807/200000)⟩, ⟨258, true, (626469/1000000)⟩, ⟨125, true, (430471/1000000)⟩, ⟨45, true, (99699/250000)⟩, ⟨38, true, (1252/3125)⟩, ⟨35, true, (562457/1000000)⟩, ⟨34, true, (267149/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 55, [98, 17, 35], ⟨289, true, (63873/100000)⟩⟩, ⟨.polynomial 2, [98, 95, 41], ⟨345, true, (24151/62500)⟩⟩, ⟨.polynomial 105, [99, 28, 62], ⟨134, true, (564191/1000000)⟩⟩, ⟨.polynomial 56, [100, 32, 37], ⟨347, true, (396911/1000000)⟩⟩, ⟨.polynomial 106, [101, 29, 43], ⟨349, true, (137391/250000)⟩⟩, ⟨.polynomial 150, [99, 98, 43], ⟨358, true, (366161/1000000)⟩⟩, ⟨.polynomial 107, [32, 99, 43], ⟨138, true, (439831/1000000)⟩⟩, ⟨.polynomial 57, [36, 100, 22], ⟨378, true, (334301/1000000)⟩⟩]
def state60 : List Endpoint := [⟨378, true, (334301/1000000)⟩, ⟨138, true, (439831/1000000)⟩, ⟨358, true, (366161/1000000)⟩, ⟨349, true, (137391/250000)⟩, ⟨347, true, (396911/1000000)⟩, ⟨134, true, (564191/1000000)⟩, ⟨345, true, (24151/62500)⟩, ⟨289, true, (63873/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 129, [101, 33, 43], ⟨389, true, (436287/1000000)⟩⟩, ⟨.polynomial 108, [30, 100, 98], ⟨145, true, (157653/500000)⟩⟩, ⟨.polynomial 130, [33, 40, 19], ⟨157, false, (192359/1000000)⟩⟩, ⟨.polynomial 151, [100, 31, 66], ⟨158, true, (412129/1000000)⟩⟩, ⟨.polynomial 58, [42, 99, 48], ⟨569, true, (164829/500000)⟩⟩, ⟨.polynomial 109, [33, 100, 99], ⟨589, true, (5283/15625)⟩⟩, ⟨.polynomial 110, [22, 117, 119, 71, 79], ⟨29, true, (28263/200000)⟩⟩, ⟨.polynomial 110, [23, 118, 120, 72, 98], ⟨15, true, (119373/1000000)⟩⟩]
def state61 : List Endpoint := [⟨15, true, (119373/1000000)⟩, ⟨29, true, (28263/200000)⟩, ⟨589, true, (5283/15625)⟩, ⟨569, true, (164829/500000)⟩, ⟨158, true, (412129/1000000)⟩, ⟨157, false, (192359/1000000)⟩, ⟨145, true, (157653/500000)⟩, ⟨389, true, (436287/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 152, [17, 70, 83, 16, 93], ⟨127, true, (127353/500000)⟩⟩, ⟨.polynomial 59, [68, 112, 63, 15, 62], ⟨235, true, (369/800)⟩⟩, ⟨.polynomial 131, [0, 84, 64, 65, 62], ⟨239, true, (14039/40000)⟩⟩, ⟨.polynomial 6, [16, 113, 116, 114, 95], ⟨136, true, (110461/500000)⟩⟩, ⟨.polynomial 132, [117, 67, 15, 114, 96], ⟨369, true, (99801/500000)⟩⟩, ⟨.polynomial 7, [77, 113, 25, 121, 101], ⟨48, true, (117621/500000)⟩⟩, ⟨.polynomial 133, [4, 12, 25, 20, 66], ⟨245, true, (19919/40000)⟩⟩, ⟨.polynomial 61, [21, 112, 81, 13, 67], ⟨457, true, (16597/125000)⟩⟩]
def state62 : List Endpoint := [⟨457, true, (16597/125000)⟩, ⟨245, true, (19919/40000)⟩, ⟨48, true, (117621/500000)⟩, ⟨369, true, (99801/500000)⟩, ⟨136, true, (110461/500000)⟩, ⟨239, true, (14039/40000)⟩, ⟨235, true, (369/800)⟩, ⟨127, true, (127353/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 153, [129, 119, 8, 70, 73], ⟨13, true, (137427/1000000)⟩⟩, ⟨.polynomial 11, [130, 113, 128, 28, 90], ⟨129, true, (12571/100000)⟩⟩, ⟨.polynomial 112, [1, 117, 36, 23, 48], ⟨14, true, (189363/1000000)⟩⟩, ⟨.polynomial 12, [2, 115, 130, 122, 86], ⟨15, true, (34899/250000)⟩⟩, ⟨.polynomial 12, [3, 116, 131, 123, 93], ⟨139, true, (161867/1000000)⟩⟩, ⟨.polynomial 154, [4, 84, 39, 22, 51], ⟨18, true, (181501/1000000)⟩⟩, ⟨.polynomial 155, [76, 20, 33, 27, 74], ⟨124, true, (22477/40000)⟩⟩, ⟨.polynomial 64, [28, 64, 2, 122, 53], ⟨149, true, (193661/1000000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (193661/1000000)⟩, ⟨124, true, (22477/40000)⟩, ⟨18, true, (181501/1000000)⟩, ⟨139, true, (161867/1000000)⟩, ⟨15, true, (34899/250000)⟩, ⟨14, true, (189363/1000000)⟩, ⟨129, true, (12571/100000)⟩, ⟨13, true, (137427/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 65, [25, 65, 3, 87, 54], ⟨189, true, (47719/250000)⟩⟩, ⟨.polynomial 156, [64, 131, 135, 97, 106], ⟨568, true, (37093/200000)⟩⟩, ⟨.polynomial 66, [135, 14, 52, 131, 58], ⟨236, true, (41989/250000)⟩⟩, ⟨.polynomial 157, [132, 1, 129, 125, 107], ⟨368, true, (46679/500000)⟩⟩, ⟨.polynomial 158, [47, 127, 46, 32, 58], ⟨47, true, (187333/1000000)⟩⟩, ⟨.polynomial 159, [53, 13, 136, 33, 69], ⟨357, true, (150831/1000000)⟩⟩, ⟨.polynomial 114, [34, 127, 0, 129, 60], ⟨457, true, (132859/1000000)⟩⟩, ⟨.polynomial 160, [128, 75, 69, 72, 58], ⟨579, true, (93003/1000000)⟩⟩]
def state64 : List Endpoint := [⟨579, true, (93003/1000000)⟩, ⟨457, true, (132859/1000000)⟩, ⟨357, true, (150831/1000000)⟩, ⟨47, true, (187333/1000000)⟩, ⟨368, true, (46679/500000)⟩, ⟨236, true, (41989/250000)⟩, ⟨568, true, (37093/200000)⟩, ⟨189, true, (47719/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨579, true, (93003/1000000)⟩, ⟨457, true, (132859/1000000)⟩, ⟨47, true, (187333/1000000)⟩, ⟨368, true, (46679/500000)⟩, ⟨236, true, (41989/250000)⟩, ⟨568, true, (37093/200000)⟩, ⟨189, true, (47719/250000)⟩, ⟨149, true, (193661/1000000)⟩, ⟨124, true, (22477/40000)⟩, ⟨18, true, (181501/1000000)⟩, ⟨139, true, (161867/1000000)⟩, ⟨15, true, (34899/250000)⟩, ⟨14, true, (189363/1000000)⟩, ⟨129, true, (12571/100000)⟩, ⟨13, true, (137427/1000000)⟩, ⟨245, true, (19919/40000)⟩, ⟨48, true, (117621/500000)⟩, ⟨369, true, (99801/500000)⟩, ⟨136, true, (110461/500000)⟩, ⟨239, true, (14039/40000)⟩, ⟨235, true, (369/800)⟩, ⟨127, true, (127353/500000)⟩, ⟨29, true, (28263/200000)⟩, ⟨589, true, (5283/15625)⟩, ⟨569, true, (164829/500000)⟩, ⟨158, true, (412129/1000000)⟩, ⟨157, false, (192359/1000000)⟩, ⟨145, true, (157653/500000)⟩, ⟨389, true, (436287/1000000)⟩, ⟨378, true, (334301/1000000)⟩, ⟨138, true, (439831/1000000)⟩, ⟨358, true, (366161/1000000)⟩, ⟨349, true, (137391/250000)⟩, ⟨347, true, (396911/1000000)⟩, ⟨134, true, (564191/1000000)⟩, ⟨345, true, (24151/62500)⟩, ⟨289, true, (63873/100000)⟩, ⟨128, true, (126807/200000)⟩, ⟨258, true, (626469/1000000)⟩, ⟨125, true, (430471/1000000)⟩, ⟨38, true, (1252/3125)⟩, ⟨35, true, (562457/1000000)⟩, ⟨34, true, (267149/500000)⟩, ⟨25, true, (6714/15625)⟩, ⟨167, true, (80927/500000)⟩, ⟨17, true, (21207/200000)⟩, ⟨137, true, (257027/1000000)⟩, ⟨27, true, (15231/62500)⟩, ⟨237, true, (36449/100000)⟩, ⟨126, true, (414749/1000000)⟩, ⟨167, false, (250551/1000000)⟩, ⟨137, false, (191707/500000)⟩, ⟨156, false, (3701/8000)⟩, ⟨146, false, (17599/50000)⟩, ⟨16, true, (817/6250)⟩, ⟨367, true, (29987/250000)⟩, ⟨179, true, (104927/1000000)⟩, ⟨467, true, (183963/1000000)⟩, ⟨679, true, (64123/500000)⟩, ⟨269, false, (140701/250000)⟩, ⟨256, false, (481591/1000000)⟩, ⟨478, true, (135567/1000000)⟩, ⟨135, false, (626087/1000000)⟩, ⟨134, false, (8643/12500)⟩, ⟨123, true, (13821/40000)⟩, ⟨359, true, (445003/1000000)⟩, ⟨259, true, (448539/1000000)⟩, ⟨124, false, (81303/100000)⟩, ⟨234, true, (13821/40000)⟩, ⟨28, true, (118543/250000)⟩, ⟨379, true, (20233/100000)⟩, ⟨24, true, (111467/250000)⟩, ⟨58, false, (3263/4000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 54, 56, 58, 59, 62, 63, 64, 67, 69, 73, 74, 76, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 96, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 68, [9, 98, 102, 37, 86], ⟨168, true, (66283/500000)⟩⟩, ⟨.polynomial 16, [101, 24, 37, 94, 82], ⟨489, true, (37743/200000)⟩⟩, ⟨.polynomial 161, [58, 44, 72, 14, 12, 4, 53], ⟨49, true, (325233/1000000)⟩⟩, ⟨.polynomial 69, [37, 107, 95, 44, 36, 14, 54], ⟨45, true, (417787/1000000)⟩⟩, ⟨.polynomial 69, [55, 88, 38, 108, 96, 45, 37], ⟨15, false, (170333/500000)⟩⟩, ⟨.polynomial 162, [73, 109, 40, 52, 25, 7, 88], ⟨37, true, (2621/8000)⟩⟩, ⟨.polynomial 134, [95, 0, 16, 110, 71, 51, 68], ⟨79, true, (37019/250000)⟩⟩, ⟨.polynomial 71, [75, 110, 41, 29, 71, 4, 74], ⟨39, true, (137903/500000)⟩⟩]
def state65 : List Endpoint := [⟨39, true, (137903/500000)⟩, ⟨79, true, (37019/250000)⟩, ⟨37, true, (2621/8000)⟩, ⟨15, false, (170333/500000)⟩, ⟨45, true, (417787/1000000)⟩, ⟨49, true, (325233/1000000)⟩, ⟨489, true, (37743/200000)⟩, ⟨168, true, (66283/500000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 72, [42, 1, 100, 0, 41, 111, 59], ⟨49, true, (76213/200000)⟩⟩, ⟨.polynomial 116, [51, 22, 41, 114, 0, 73, 76], ⟨39, true, (153711/500000)⟩⟩, ⟨.polynomial 73, [45, 59, 37, 14, 105, 111, 73], ⟨256, true, (7611/20000)⟩⟩, ⟨.polynomial 117, [103, 15, 57, 112, 44, 60, 74], ⟨267, true, (295241/1000000)⟩⟩, ⟨.polynomial 163, [39, 110, 37, 113, 105, 61, 72], ⟨148, true, (220567/1000000)⟩⟩, ⟨.polynomial 135, [101, 62, 19, 1, 69, 111, 72], ⟨178, true, (46501/250000)⟩⟩, ⟨.polynomial 164, [49, 35, 41, 62, 48, 113, 76], ⟨247, true, (42457/100000)⟩⟩, ⟨.polynomial 118, [50, 28, 42, 34, 49, 81, 77], ⟨249, true, (329269/500000)⟩⟩]
def state66 : List Endpoint := [⟨249, true, (329269/500000)⟩, ⟨247, true, (42457/100000)⟩, ⟨178, true, (46501/250000)⟩, ⟨148, true, (220567/1000000)⟩, ⟨267, true, (295241/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨39, true, (153711/500000)⟩, ⟨49, true, (76213/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 165, [37, 112, 2, 84, 53, 49, 79], ⟨278, true, (245583/500000)⟩⟩, ⟨.polynomial 166, [61, 113, 3, 114, 16, 50, 80], ⟨678, true, (24577/200000)⟩⟩, ⟨.polynomial 18, [116, 59, 120, 38, 87, 112, 96], ⟨26, true, (300489/1000000)⟩⟩, ⟨.polynomial 136, [99, 81, 25, 39, 32, 50, 56], ⟨359, false, (642781/1000000)⟩⟩, ⟨.polynomial 21, [19, 55, 111, 115, 7, 114, 98], ⟨146, true, (52479/200000)⟩⟩, ⟨.polynomial 119, [80, 83, 10, 31, 87, 39, 45], ⟨123, false, (72679/125000)⟩⟩, ⟨.polynomial 119, [11, 32, 46, 86, 88, 40, 84], ⟨269, true, (43859/100000)⟩⟩, ⟨.polynomial 137, [103, 85, 46, 87, 89, 53, 61], ⟨139, false, (181581/500000)⟩⟩]
def state67 : List Endpoint := [⟨139, false, (181581/500000)⟩, ⟨269, true, (43859/100000)⟩, ⟨123, false, (72679/125000)⟩, ⟨146, true, (52479/200000)⟩, ⟨359, false, (642781/1000000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨678, true, (24577/200000)⟩, ⟨278, true, (245583/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 167, [95, 118, 20, 28, 67, 121, 107], ⟨36, true, (116749/500000)⟩⟩, ⟨.polynomial 168, [52, 29, 64, 122, 33, 119, 108], ⟨136, true, (111861/500000)⟩⟩, ⟨.polynomial 169, [97, 96, 17, 74, 48, 59, 108], ⟨37, true, (13187/40000)⟩⟩, ⟨.polynomial 170, [64, 97, 33, 75, 40, 56, 107], ⟨137, true, (277293/1000000)⟩⟩, ⟨.polynomial 171, [69, 120, 39, 61, 42, 29, 90], ⟨47, true, (25151/125000)⟩⟩, ⟨.polynomial 120, [10, 27, 127, 20, 131, 13, 115], ⟨469, true, (33513/125000)⟩⟩, ⟨.polynomial 76, [85, 119, 88, 125, 47, 120, 82], ⟨379, true, (3328/15625)⟩⟩, ⟨.polynomial 172, [111, 83, 37, 20, 44, 36, 68], ⟨569, false, (239937/500000)⟩⟩]
def state68 : List Endpoint := [⟨569, false, (239937/500000)⟩, ⟨379, true, (3328/15625)⟩, ⟨469, true, (33513/125000)⟩, ⟨47, true, (25151/125000)⟩, ⟨137, true, (277293/1000000)⟩, ⟨37, true, (13187/40000)⟩, ⟨136, true, (111861/500000)⟩, ⟨36, true, (116749/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 138, [137, 32, 45, 136, 135, 131, 58], ⟨29, true, (9419/62500)⟩⟩, ⟨.polynomial 121, [101, 123, 67, 132, 97, 34, 100], ⟨357, true, (80261/500000)⟩⟩, ⟨.polynomial 173, [13, 133, 83, 35, 135, 124, 101], ⟨567, true, (108427/1000000)⟩⟩, ⟨.polynomial 174, [22, 134, 72, 36, 135, 125, 102], ⟨578, true, (10047/62500)⟩⟩, ⟨.polynomial 139, [79, 80, 135, 90, 140, 85, 88], ⟨27, true, (259987/1000000)⟩⟩, ⟨.polynomial 140, [77, 93, 65, 82, 27, 23, 88], ⟨89, true, (94859/250000)⟩⟩, ⟨.polynomial 175, [109, 96, 29, 26, 5, 95, 120], ⟨67, true, (114099/500000)⟩⟩, ⟨.polynomial 142, [50, 97, 128, 0, 142, 4, 89], ⟨59, true, (98201/500000)⟩⟩]
def state69 : List Endpoint := [⟨59, true, (98201/500000)⟩, ⟨67, true, (114099/500000)⟩, ⟨89, true, (94859/250000)⟩, ⟨27, true, (259987/1000000)⟩, ⟨578, true, (10047/62500)⟩, ⟨567, true, (108427/1000000)⟩, ⟨357, true, (80261/500000)⟩, ⟨29, true, (9419/62500)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨59, true, (98201/500000)⟩, ⟨89, true, (94859/250000)⟩, ⟨27, true, (259987/1000000)⟩, ⟨578, true, (10047/62500)⟩, ⟨567, true, (108427/1000000)⟩, ⟨357, true, (80261/500000)⟩, ⟨29, true, (9419/62500)⟩, ⟨569, false, (239937/500000)⟩, ⟨379, true, (3328/15625)⟩, ⟨469, true, (33513/125000)⟩, ⟨47, true, (25151/125000)⟩, ⟨137, true, (277293/1000000)⟩, ⟨37, true, (13187/40000)⟩, ⟨136, true, (111861/500000)⟩, ⟨36, true, (116749/500000)⟩, ⟨139, false, (181581/500000)⟩, ⟨269, true, (43859/100000)⟩, ⟨123, false, (72679/125000)⟩, ⟨146, true, (52479/200000)⟩, ⟨359, false, (642781/1000000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨678, true, (24577/200000)⟩, ⟨278, true, (245583/500000)⟩, ⟨249, true, (329269/500000)⟩, ⟨247, true, (42457/100000)⟩, ⟨148, true, (220567/1000000)⟩, ⟨267, true, (295241/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨39, true, (153711/500000)⟩, ⟨49, true, (76213/200000)⟩, ⟨15, false, (170333/500000)⟩, ⟨45, true, (417787/1000000)⟩, ⟨489, true, (37743/200000)⟩, ⟨168, true, (66283/500000)⟩, ⟨579, true, (93003/1000000)⟩, ⟨457, true, (132859/1000000)⟩, ⟨368, true, (46679/500000)⟩, ⟨236, true, (41989/250000)⟩, ⟨189, true, (47719/250000)⟩, ⟨149, true, (193661/1000000)⟩, ⟨124, true, (22477/40000)⟩, ⟨18, true, (181501/1000000)⟩, ⟨139, true, (161867/1000000)⟩, ⟨15, true, (34899/250000)⟩, ⟨14, true, (189363/1000000)⟩, ⟨129, true, (12571/100000)⟩, ⟨13, true, (137427/1000000)⟩, ⟨245, true, (19919/40000)⟩, ⟨48, true, (117621/500000)⟩, ⟨369, true, (99801/500000)⟩, ⟨235, true, (369/800)⟩, ⟨127, true, (127353/500000)⟩, ⟨145, true, (157653/500000)⟩, ⟨347, true, (396911/1000000)⟩, ⟨345, true, (24151/62500)⟩, ⟨128, true, (126807/200000)⟩, ⟨125, true, (430471/1000000)⟩, ⟨35, true, (562457/1000000)⟩, ⟨25, true, (6714/15625)⟩, ⟨126, true, (414749/1000000)⟩, ⟨156, false, (3701/8000)⟩, ⟨146, false, (17599/50000)⟩, ⟨179, true, (104927/1000000)⟩, ⟨679, true, (64123/500000)⟩, ⟨269, false, (140701/250000)⟩, ⟨478, true, (135567/1000000)⟩, ⟨135, false, (626087/1000000)⟩, ⟨134, false, (8643/12500)⟩, ⟨58, false, (3263/4000)⟩, ⟨568, false, (51769/200000)⟩, ⟨56, false, (129981/200000)⟩, ⟨126, false, (545711/1000000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 35, 36, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 67, 73, 75, 77, 79, 81, 83, 89, 92, 93, 96, 98, 99, 101, 102, 103, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 176, [55, 63, 38, 26, 45, 21, 76], ⟨167, true, (88497/500000)⟩⟩, ⟨.polynomial 79, [48, 99, 32, 95, 59, 88, 70], ⟨24, true, (483407/1000000)⟩⟩, ⟨.polynomial 80, [25, 100, 31, 96, 8, 89, 85], ⟨689, true, (10027/62500)⟩⟩, ⟨.polynomial 81, [57, 36, 55, 39, 94, 90, 70], ⟨568, true, (5901/31250)⟩⟩, ⟨.polynomial 177, [92, 40, 15, 91, 57, 37, 71], ⟨678, true, (2519/20000)⟩⟩, ⟨.polynomial 143, [3, 89, 34, 27, 11, 70, 83], ⟨78, true, (291941/1000000)⟩⟩, ⟨.polynomial 144, [46, 90, 45, 28, 51, 71, 84], ⟨178, true, (190063/1000000)⟩⟩, ⟨.polynomial 83, [64, 69, 50, 15, 53, 41, 73], ⟨79, true, (162167/1000000)⟩⟩]
def state70 : List Endpoint := [⟨79, true, (162167/1000000)⟩, ⟨178, true, (190063/1000000)⟩, ⟨78, true, (291941/1000000)⟩, ⟨678, true, (2519/20000)⟩, ⟨568, true, (5901/31250)⟩, ⟨689, true, (10027/62500)⟩, ⟨24, true, (483407/1000000)⟩, ⟨167, true, (88497/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 84, [64, 71, 67, 42, 35, 70, 68], ⟨279, true, (144511/500000)⟩⟩, ⟨.polynomial 85, [100, 72, 22, 43, 99, 71, 69], ⟨379, true, (214823/1000000)⟩⟩, ⟨.polynomial 145, [82, 80, 37], ⟨25, false, (655483/1000000)⟩⟩, ⟨.polynomial 32, [13, 111, 106], ⟨25, true, (445987/1000000)⟩⟩, ⟨.polynomial 33, [32, 110, 106], ⟨28, true, (486489/1000000)⟩⟩, ⟨.polynomial 178, [25, 113, 18], ⟨35, true, (583197/1000000)⟩⟩, ⟨.polynomial 124, [28, 112, 50], ⟨38, true, (26241/62500)⟩⟩, ⟨.polynomial 35, [25, 115, 50], ⟨45, true, (427067/1000000)⟩⟩]
def state71 : List Endpoint := [⟨45, true, (427067/1000000)⟩, ⟨38, true, (26241/62500)⟩, ⟨35, true, (583197/1000000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨25, true, (445987/1000000)⟩, ⟨25, false, (655483/1000000)⟩, ⟨379, true, (214823/1000000)⟩, ⟨279, true, (144511/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 87, [116, 10, 19], ⟨58, true, (545693/1000000)⟩⟩, ⟨.polynomial 36, [54, 114, 110], ⟨234, true, (88489/250000)⟩⟩, ⟨.polynomial 88, [115, 89, 79], ⟨124, false, (804691/1000000)⟩⟩, ⟨.polynomial 146, [46, 90, 79], ⟨125, false, (313893/500000)⟩⟩, ⟨.polynomial 37, [115, 71, 106], ⟨125, true, (220353/500000)⟩⟩, ⟨.polynomial 89, [48, 115, 17], ⟨258, true, (331191/500000)⟩⟩, ⟨.polynomial 179, [49, 86, 29], ⟨259, false, (41383/62500)⟩⟩, ⟨.polynomial 90, [82, 117, 56], ⟨128, true, (128063/200000)⟩⟩]
def state72 : List Endpoint := [⟨128, true, (128063/200000)⟩, ⟨259, false, (41383/62500)⟩, ⟨258, true, (331191/500000)⟩, ⟨125, true, (220353/500000)⟩, ⟨125, false, (313893/500000)⟩, ⟨124, false, (804691/1000000)⟩, ⟨234, true, (88489/250000)⟩, ⟨58, true, (545693/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 125, [50, 118, 19], ⟨278, true, (514191/1000000)⟩⟩, ⟨.polynomial 91, [119, 41, 22], ⟨289, true, (346011/500000)⟩⟩, ⟨.polynomial 92, [119, 39, 44], ⟨134, true, (579117/1000000)⟩⟩, ⟨.polynomial 93, [120, 76, 36], ⟨349, true, (280353/500000)⟩⟩, ⟨.polynomial 94, [118, 64, 24], ⟨358, true, (37519/100000)⟩⟩, ⟨.polynomial 95, [34, 19, 63], ⟨359, true, (117087/250000)⟩⟩, ⟨.polynomial 96, [65, 118, 116], ⟨145, true, (318859/1000000)⟩⟩, ⟨.polynomial 180, [117, 35, 30], ⟨156, true, (378421/1000000)⟩⟩]
def state73 : List Endpoint := [⟨156, true, (378421/1000000)⟩, ⟨145, true, (318859/1000000)⟩, ⟨359, true, (117087/250000)⟩, ⟨358, true, (37519/100000)⟩, ⟨349, true, (280353/500000)⟩, ⟨134, true, (579117/1000000)⟩, ⟨289, true, (346011/500000)⟩, ⟨278, true, (514191/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨156, true, (378421/1000000)⟩, ⟨145, true, (318859/1000000)⟩, ⟨359, true, (117087/250000)⟩, ⟨358, true, (37519/100000)⟩, ⟨349, true, (280353/500000)⟩, ⟨134, true, (579117/1000000)⟩, ⟨289, true, (346011/500000)⟩, ⟨278, true, (514191/1000000)⟩, ⟨128, true, (128063/200000)⟩, ⟨259, false, (41383/62500)⟩, ⟨258, true, (331191/500000)⟩, ⟨125, true, (220353/500000)⟩, ⟨125, false, (313893/500000)⟩, ⟨124, false, (804691/1000000)⟩, ⟨234, true, (88489/250000)⟩, ⟨58, true, (545693/1000000)⟩, ⟨45, true, (427067/1000000)⟩, ⟨38, true, (26241/62500)⟩, ⟨35, true, (583197/1000000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨25, true, (445987/1000000)⟩, ⟨25, false, (655483/1000000)⟩, ⟨379, true, (214823/1000000)⟩, ⟨279, true, (144511/500000)⟩, ⟨79, true, (162167/1000000)⟩, ⟨178, true, (190063/1000000)⟩, ⟨78, true, (291941/1000000)⟩, ⟨689, true, (10027/62500)⟩, ⟨167, true, (88497/500000)⟩, ⟨59, true, (98201/500000)⟩, ⟨89, true, (94859/250000)⟩, ⟨27, true, (259987/1000000)⟩, ⟨578, true, (10047/62500)⟩, ⟨357, true, (80261/500000)⟩, ⟨569, false, (239937/500000)⟩, ⟨47, true, (25151/125000)⟩, ⟨137, true, (277293/1000000)⟩, ⟨36, true, (116749/500000)⟩, ⟨139, false, (181581/500000)⟩, ⟨123, false, (72679/125000)⟩, ⟨359, false, (642781/1000000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨249, true, (329269/500000)⟩, ⟨247, true, (42457/100000)⟩, ⟨148, true, (220567/1000000)⟩, ⟨267, true, (295241/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨39, true, (153711/500000)⟩, ⟨49, true, (76213/200000)⟩, ⟨15, false, (170333/500000)⟩, ⟨489, true, (37743/200000)⟩, ⟨457, true, (132859/1000000)⟩, ⟨368, true, (46679/500000)⟩, ⟨236, true, (41989/250000)⟩, ⟨149, true, (193661/1000000)⟩, ⟨18, true, (181501/1000000)⟩, ⟨139, true, (161867/1000000)⟩, ⟨15, true, (34899/250000)⟩, ⟨14, true, (189363/1000000)⟩, ⟨129, true, (12571/100000)⟩, ⟨245, true, (19919/40000)⟩, ⟨48, true, (117621/500000)⟩, ⟨235, true, (369/800)⟩, ⟨345, true, (24151/62500)⟩, ⟨58, false, (3263/4000)⟩, ⟨568, false, (51769/200000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨258, false, (25457450667/31250000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨45, false, (78241876957/125000000000)⟩, ⟨38, false, (17587645883/31250000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 42, 43, 46, 47, 49, 51, 52, 55, 56, 57, 58, 59, 60, 61, 62, 64, 67, 68, 69, 71, 73, 74, 75, 76, 77, 79, 80, 82, 86, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 147, [79, 32, 25], ⟨158, true, (88763/200000)⟩⟩, ⟨.polynomial 98, [66, 35, 28], ⟨589, false, (578287/1000000)⟩⟩, ⟨.polynomial 42, [22, 11], ⟨29, true, (6293/40000)⟩⟩, ⟨.polynomial 44, [17], ⟨123, true, (88489/250000)⟩⟩, ⟨.polynomial 44, [43], ⟨234, false, (72679/125000)⟩⟩, ⟨.polynomial 45, [62], ⟨13, true, (34899/250000)⟩⟩, ⟨.polynomial 46, [7], ⟨134, false, (681141/1000000)⟩⟩, ⟨.polynomial 46, [12], ⟨145, false, (420883/1000000)⟩⟩]
def state74 : List Endpoint := [⟨145, false, (420883/1000000)⟩, ⟨134, false, (681141/1000000)⟩, ⟨13, true, (34899/250000)⟩, ⟨234, false, (72679/125000)⟩, ⟨123, true, (88489/250000)⟩, ⟨29, true, (6293/40000)⟩, ⟨589, false, (578287/1000000)⟩, ⟨158, true, (88763/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 47, [71], ⟨135, false, (38349/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,1, false⟩, [30, 96, 101, 40, 102, 21], ⟨127, false, (436451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,6, false⟩, [31, 97, 102, 41, 47, 63, 92], ⟨367, true, (7723/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [32, 98, 103, 42, 72, 99, 92], ⟨478, true, (139571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,5, false⟩, [88, 98, 102, 53, 32, 83], ⟨256, false, (238651/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,9, false⟩, [89, 99, 103, 54, 10, 83], ⟨269, false, (55827/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 100, 104, 55, 30, 74, 95], ⟨456, true, (53283/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 101, 105, 56, 50, 58, 3], ⟨467, true, (195917/1000000)⟩⟩]
def state75 : List Endpoint := [⟨467, true, (195917/1000000)⟩, ⟨456, true, (53283/250000)⟩, ⟨269, false, (55827/100000)⟩, ⟨256, false, (238651/500000)⟩, ⟨478, true, (139571/1000000)⟩, ⟨367, true, (7723/62500)⟩, ⟨127, false, (436451/1000000)⟩, ⟨135, false, (38349/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [92, 102, 106, 57, 64, 58, 66], ⟨469, true, (296351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 5,8, true⟩, [93, 103, 107, 58, 32, 27], ⟨568, true, (196373/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,8, true⟩, [94, 104, 108, 59, 73, 26], ⟨168, true, (133587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,8, true⟩, [95, 105, 109, 60, 45, 26], ⟨678, true, (131037/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [96, 106, 110, 61, 44, 43, 97], ⟨679, true, (68053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [97, 107, 111, 62, 51, 27], ⟨689, true, (87083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [97, 74, 112, 59, 80, 27, 66], ⟨146, true, (266713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [97, 74, 115, 58, 114, 77, 101], ⟨179, true, (21591/200000)⟩⟩]
def state76 : List Endpoint := [⟨179, true, (21591/200000)⟩, ⟨146, true, (266713/1000000)⟩, ⟨689, true, (87083/500000)⟩, ⟨679, true, (68053/500000)⟩, ⟨678, true, (131037/1000000)⟩, ⟨168, true, (133587/1000000)⟩, ⟨568, true, (196373/1000000)⟩, ⟨469, true, (296351/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨179, true, (21591/200000)⟩, ⟨146, true, (266713/1000000)⟩, ⟨689, true, (87083/500000)⟩, ⟨679, true, (68053/500000)⟩, ⟨678, true, (131037/1000000)⟩, ⟨168, true, (133587/1000000)⟩, ⟨568, true, (196373/1000000)⟩, ⟨469, true, (296351/1000000)⟩, ⟨467, true, (195917/1000000)⟩, ⟨456, true, (53283/250000)⟩, ⟨269, false, (55827/100000)⟩, ⟨256, false, (238651/500000)⟩, ⟨367, true, (7723/62500)⟩, ⟨127, false, (436451/1000000)⟩, ⟨135, false, (38349/62500)⟩, ⟨145, false, (420883/1000000)⟩, ⟨134, false, (681141/1000000)⟩, ⟨13, true, (34899/250000)⟩, ⟨234, false, (72679/125000)⟩, ⟨123, true, (88489/250000)⟩, ⟨589, false, (578287/1000000)⟩, ⟨158, true, (88763/200000)⟩, ⟨156, true, (378421/1000000)⟩, ⟨145, true, (318859/1000000)⟩, ⟨359, true, (117087/250000)⟩, ⟨358, true, (37519/100000)⟩, ⟨349, true, (280353/500000)⟩, ⟨134, true, (579117/1000000)⟩, ⟨128, true, (128063/200000)⟩, ⟨125, true, (220353/500000)⟩, ⟨125, false, (313893/500000)⟩, ⟨124, false, (804691/1000000)⟩, ⟨234, true, (88489/250000)⟩, ⟨45, true, (427067/1000000)⟩, ⟨38, true, (26241/62500)⟩, ⟨35, true, (583197/1000000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨25, true, (445987/1000000)⟩, ⟨379, true, (214823/1000000)⟩, ⟨279, true, (144511/500000)⟩, ⟨178, true, (190063/1000000)⟩, ⟨167, true, (88497/500000)⟩, ⟨59, true, (98201/500000)⟩, ⟨357, true, (80261/500000)⟩, ⟨137, true, (277293/1000000)⟩, ⟨139, false, (181581/500000)⟩, ⟨359, false, (642781/1000000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨267, true, (295241/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨39, true, (153711/500000)⟩, ⟨15, false, (170333/500000)⟩, ⟨457, true, (132859/1000000)⟩, ⟨236, true, (41989/250000)⟩, ⟨149, true, (193661/1000000)⟩, ⟨139, true, (161867/1000000)⟩, ⟨15, true, (34899/250000)⟩, ⟨14, true, (189363/1000000)⟩, ⟨129, true, (12571/100000)⟩, ⟨235, true, (369/800)⟩, ⟨345, true, (24151/62500)⟩, ⟨58, false, (3263/4000)⟩, ⟨26, false, (24133/62500)⟩, ⟨459, false, (378482122917/1000000000000)⟩, ⟨358, false, (46358563599/100000000000)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107321144813/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 49, 52, 53, 57, 60, 62, 64, 65, 69, 70, 71, 73, 75, 77, 78, 80, 81, 82, 83, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [18, 77, 80, 53, 37, 35, 33], ⟨56, true, (227533/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [19, 78, 81, 54, 80, 44, 53], ⟨567, true, (57657/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [20, 79, 82, 55, 60, 57, 56], ⟨169, true, (75561/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [68, 12, 77, 80, 20, 60, 59], ⟨16, true, (149583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [69, 13, 78, 81, 31, 79], ⟨136, true, (223917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,8, false⟩, [70, 14, 79, 82, 81, 30], ⟨368, true, (46981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,9, true⟩, [71, 15, 80, 83, 32, 30], ⟨369, true, (206523/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [72, 16, 81, 84, 23, 30], ⟨146, false, (85937/250000)⟩⟩]
def state77 : List Endpoint := [⟨146, false, (85937/250000)⟩, ⟨369, true, (206523/1000000)⟩, ⟨368, true, (46981/500000)⟩, ⟨136, true, (223917/1000000)⟩, ⟨16, true, (149583/1000000)⟩, ⟨169, true, (75561/500000)⟩, ⟨567, true, (57657/500000)⟩, ⟨56, true, (227533/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [73, 17, 82, 85, 22, 23], ⟨156, false, (451769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,9, true⟩, [74, 18, 83, 86, 55, 72], ⟨569, false, (460737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,4, true⟩, [24, 82, 54, 53, 42, 78, 41], ⟨247, false, (558827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [25, 83, 55, 54, 25], ⟨137, false, (180031/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [26, 84, 56, 55, 72, 35], ⟨457, true, (70993/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [27, 85, 57, 56, 38, 34], ⟨578, true, (6919/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [28, 86, 58, 57, 38, 85], ⟨579, true, (23829/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 1,6, true⟩, [29, 87, 59, 58, 10, 6], ⟨167, false, (3612/15625)⟩⟩]
def state78 : List Endpoint := [⟨167, false, (3612/15625)⟩, ⟨579, true, (23829/250000)⟩, ⟨578, true, (6919/40000)⟩, ⟨457, true, (70993/500000)⟩, ⟨137, false, (180031/500000)⟩, ⟨247, false, (558827/1000000)⟩, ⟨569, false, (460737/1000000)⟩, ⟨156, false, (451769/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,1, true⟩, [80, 22, 10, 90, 35, 45, 44], ⟨126, true, (85797/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 89, 90, 4, 49, 76, 36], ⟨237, true, (5901/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [9, 59, 16, 90, 55, 102, 65], ⟨27, true, (137003/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [9, 22, 4, 17, 75, 15, 101], ⟨17, true, (11847/100000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 2,1, true⟩, [10, 23, 5, 18, 49, 3, 78], ⟨127, true, (281503/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [11, 24, 6, 19, 96, 16, 76], ⟨137, true, (57081/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [42, 92, 7, 8, 57, 56, 72], ⟨37, true, (370303/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [43, 93, 8, 9, 45, 28, 20], ⟨167, true, (89103/500000)⟩⟩]
def state79 : List Endpoint := [⟨167, true, (89103/500000)⟩, ⟨37, true, (370303/1000000)⟩, ⟨137, true, (57081/200000)⟩, ⟨127, true, (281503/1000000)⟩, ⟨17, true, (11847/100000)⟩, ⟨27, true, (137003/500000)⟩, ⟨237, true, (5901/15625)⟩, ⟨126, true, (85797/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨167, true, (89103/500000)⟩, ⟨37, true, (370303/1000000)⟩, ⟨137, true, (57081/200000)⟩, ⟨127, true, (281503/1000000)⟩, ⟨17, true, (11847/100000)⟩, ⟨27, true, (137003/500000)⟩, ⟨237, true, (5901/15625)⟩, ⟨126, true, (85797/200000)⟩, ⟨167, false, (3612/15625)⟩, ⟨579, true, (23829/250000)⟩, ⟨578, true, (6919/40000)⟩, ⟨457, true, (70993/500000)⟩, ⟨137, false, (180031/500000)⟩, ⟨247, false, (558827/1000000)⟩, ⟨156, false, (451769/1000000)⟩, ⟨146, false, (85937/250000)⟩, ⟨369, true, (206523/1000000)⟩, ⟨368, true, (46981/500000)⟩, ⟨136, true, (223917/1000000)⟩, ⟨567, true, (57657/500000)⟩, ⟨56, true, (227533/500000)⟩, ⟨179, true, (21591/200000)⟩, ⟨146, true, (266713/1000000)⟩, ⟨689, true, (87083/500000)⟩, ⟨679, true, (68053/500000)⟩, ⟨678, true, (131037/1000000)⟩, ⟨168, true, (133587/1000000)⟩, ⟨568, true, (196373/1000000)⟩, ⟨469, true, (296351/1000000)⟩, ⟨467, true, (195917/1000000)⟩, ⟨456, true, (53283/250000)⟩, ⟨269, false, (55827/100000)⟩, ⟨256, false, (238651/500000)⟩, ⟨367, true, (7723/62500)⟩, ⟨127, false, (436451/1000000)⟩, ⟨135, false, (38349/62500)⟩, ⟨134, false, (681141/1000000)⟩, ⟨123, true, (88489/250000)⟩, ⟨125, false, (313893/500000)⟩, ⟨124, false, (804691/1000000)⟩, ⟨234, true, (88489/250000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨379, true, (214823/1000000)⟩, ⟨279, true, (144511/500000)⟩, ⟨178, true, (190063/1000000)⟩, ⟨59, true, (98201/500000)⟩, ⟨357, true, (80261/500000)⟩, ⟨139, false, (181581/500000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨267, true, (295241/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨15, false, (170333/500000)⟩, ⟨149, true, (193661/1000000)⟩, ⟨139, true, (161867/1000000)⟩, ⟨15, true, (34899/250000)⟩, ⟨129, true, (12571/100000)⟩, ⟨58, false, (3263/4000)⟩, ⟨26, false, (24133/62500)⟩, ⟨345, false, (92678855187/200000000000)⟩, ⟨289, false, (865083/1000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨245, false, (40577754621/62500000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 43, 54, 55, 56, 60, 62, 63, 64, 66, 67, 69, 71, 72, 73, 75, 78, 79, 80, 82, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 0, [5, 75, 71], ⟨25, true, (230003/500000)⟩⟩, ⟨.polynomial 148, [2, 76, 47], ⟨35, true, (24953/40000)⟩⟩, ⟨.polynomial 53, [73, 5, 67], ⟨125, true, (467503/1000000)⟩⟩, ⟨.polynomial 149, [53, 73, 30], ⟨258, true, (669923/1000000)⟩⟩, ⟨.polynomial 181, [75, 47, 13], ⟨259, true, (238669/500000)⟩⟩, ⟨.polynomial 54, [12, 75, 31], ⟨128, true, (163893/250000)⟩⟩, ⟨.polynomial 128, [55, 76, 31], ⟨278, true, (259639/500000)⟩⟩, ⟨.polynomial 2, [76, 74, 37], ⟨345, true, (99783/250000)⟩⟩]
def state80 : List Endpoint := [⟨345, true, (99783/250000)⟩, ⟨278, true, (259639/500000)⟩, ⟨128, true, (163893/250000)⟩, ⟨259, true, (238669/500000)⟩, ⟨258, true, (669923/1000000)⟩, ⟨125, true, (467503/1000000)⟩, ⟨35, true, (24953/40000)⟩, ⟨25, true, (230003/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 105, [77, 26, 30], ⟨134, true, (58363/100000)⟩⟩, ⟨.polynomial 56, [78, 42, 38], ⟨347, true, (82497/200000)⟩⟩, ⟨.polynomial 106, [79, 26, 38], ⟨349, true, (297937/500000)⟩⟩, ⟨.polynomial 182, [57, 13, 76], ⟨135, true, (538927/1000000)⟩⟩, ⟨.polynomial 183, [58, 54, 21], ⟨359, true, (470661/1000000)⟩⟩, ⟨.polynomial 107, [31, 30, 39], ⟨138, true, (225733/500000)⟩⟩, ⟨.polynomial 57, [47, 31, 39], ⟨378, true, (348567/1000000)⟩⟩, ⟨.polynomial 129, [32, 31, 38], ⟨389, true, (474651/1000000)⟩⟩]
def state81 : List Endpoint := [⟨389, true, (474651/1000000)⟩, ⟨378, true, (348567/1000000)⟩, ⟨138, true, (225733/500000)⟩, ⟨359, true, (470661/1000000)⟩, ⟨135, true, (538927/1000000)⟩, ⟨349, true, (297937/500000)⟩, ⟨347, true, (82497/200000)⟩, ⟨134, true, (58363/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 108, [27, 82, 81], ⟨145, true, (163993/500000)⟩⟩, ⟨.polynomial 130, [82, 36, 17], ⟨156, true, (9663/25000)⟩⟩, ⟨.polynomial 58, [37, 27, 42], ⟨569, true, (21671/62500)⟩⟩, ⟨.polynomial 109, [29, 28, 82], ⟨589, true, (361291/1000000)⟩⟩, ⟨.polynomial 110, [19, 94, 96, 65, 71], ⟨29, true, (35839/200000)⟩⟩, ⟨.polynomial 184, [59, 80, 16, 15, 17], ⟨129, false, (343559/1000000)⟩⟩, ⟨.polynomial 152, [16, 65, 77, 15, 81], ⟨127, true, (73621/250000)⟩⟩, ⟨.polynomial 59, [63, 11, 60, 15, 59], ⟨235, true, (487463/1000000)⟩⟩]
def state82 : List Endpoint := [⟨235, true, (487463/1000000)⟩, ⟨127, true, (73621/250000)⟩, ⟨129, false, (343559/1000000)⟩, ⟨29, true, (35839/200000)⟩, ⟨589, true, (361291/1000000)⟩, ⟨569, true, (21671/62500)⟩, ⟨156, true, (9663/25000)⟩, ⟨145, true, (163993/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 131, [0, 77, 61, 11, 59], ⟨239, true, (50013/125000)⟩⟩, ⟨.polynomial 6, [16, 92, 94, 13, 83], ⟨136, true, (225289/1000000)⟩⟩, ⟨.polynomial 133, [87, 61, 2, 9, 18], ⟨125, false, (597509/1000000)⟩⟩, ⟨.polynomial 185, [3, 38, 98, 19, 88], ⟨357, true, (81889/500000)⟩⟩, ⟨.polynomial 61, [20, 93, 0, 11, 63], ⟨457, true, (148041/1000000)⟩⟩, ⟨.polynomial 153, [105, 17, 83, 66, 2], ⟨13, true, (10411/62500)⟩⟩, ⟨.polynomial 11, [106, 94, 104, 27, 8], ⟨15, true, (6069/40000)⟩⟩, ⟨.polynomial 11, [107, 95, 105, 28, 82], ⟨129, true, (76507/500000)⟩⟩]
def state83 : List Endpoint := [⟨129, true, (76507/500000)⟩, ⟨15, true, (6069/40000)⟩, ⟨13, true, (10411/62500)⟩, ⟨457, true, (148041/1000000)⟩, ⟨357, true, (81889/500000)⟩, ⟨125, false, (597509/1000000)⟩, ⟨136, true, (225289/1000000)⟩, ⟨239, true, (50013/125000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨129, true, (76507/500000)⟩, ⟨15, true, (6069/40000)⟩, ⟨13, true, (10411/62500)⟩, ⟨457, true, (148041/1000000)⟩, ⟨136, true, (225289/1000000)⟩, ⟨239, true, (50013/125000)⟩, ⟨235, true, (487463/1000000)⟩, ⟨127, true, (73621/250000)⟩, ⟨29, true, (35839/200000)⟩, ⟨589, true, (361291/1000000)⟩, ⟨569, true, (21671/62500)⟩, ⟨156, true, (9663/25000)⟩, ⟨145, true, (163993/500000)⟩, ⟨389, true, (474651/1000000)⟩, ⟨378, true, (348567/1000000)⟩, ⟨138, true, (225733/500000)⟩, ⟨135, true, (538927/1000000)⟩, ⟨349, true, (297937/500000)⟩, ⟨347, true, (82497/200000)⟩, ⟨134, true, (58363/100000)⟩, ⟨345, true, (99783/250000)⟩, ⟨278, true, (259639/500000)⟩, ⟨128, true, (163893/250000)⟩, ⟨125, true, (467503/1000000)⟩, ⟨35, true, (24953/40000)⟩, ⟨167, true, (89103/500000)⟩, ⟨37, true, (370303/1000000)⟩, ⟨137, true, (57081/200000)⟩, ⟨17, true, (11847/100000)⟩, ⟨237, true, (5901/15625)⟩, ⟨126, true, (85797/200000)⟩, ⟨167, false, (3612/15625)⟩, ⟨137, false, (180031/500000)⟩, ⟨247, false, (558827/1000000)⟩, ⟨156, false, (451769/1000000)⟩, ⟨146, false, (85937/250000)⟩, ⟨56, true, (227533/500000)⟩, ⟨179, true, (21591/200000)⟩, ⟨679, true, (68053/500000)⟩, ⟨467, true, (195917/1000000)⟩, ⟨456, true, (53283/250000)⟩, ⟨269, false, (55827/100000)⟩, ⟨256, false, (238651/500000)⟩, ⟨367, true, (7723/62500)⟩, ⟨127, false, (436451/1000000)⟩, ⟨135, false, (38349/62500)⟩, ⟨134, false, (681141/1000000)⟩, ⟨123, true, (88489/250000)⟩, ⟨124, false, (804691/1000000)⟩, ⟨234, true, (88489/250000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨178, true, (190063/1000000)⟩, ⟨139, false, (181581/500000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨267, true, (295241/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨149, true, (193661/1000000)⟩, ⟨58, false, (3263/4000)⟩, ⟨26, false, (24133/62500)⟩, ⟨289, false, (865083/1000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 36, 38, 39, 40, 44, 45, 46, 47, 52, 53, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 76, 79, 80, 81, 82, 84, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 186, [2, 11, 1, 4, 45], ⟨16, true, (160641/1000000)⟩⟩, ⟨.polynomial 12, [3, 64, 74, 17, 53], ⟨15, true, (45167/250000)⟩⟩, ⟨.polynomial 154, [4, 53, 30, 17, 34], ⟨18, true, (236473/1000000)⟩⟩, ⟨.polynomial 187, [5, 40, 76, 30, 55], ⟨17, true, (30651/250000)⟩⟩, ⟨.polynomial 155, [51, 16, 27, 23, 49], ⟨124, true, (158471/250000)⟩⟩, ⟨.polynomial 113, [52, 61, 5, 24, 53], ⟨139, true, (196163/1000000)⟩⟩, ⟨.polynomial 188, [36, 43, 6, 31, 50], ⟨169, true, (21073/125000)⟩⟩, ⟨.polynomial 64, [26, 44, 1, 72, 39], ⟨149, true, (56413/250000)⟩⟩]
def state84 : List Endpoint := [⟨149, true, (56413/250000)⟩, ⟨169, true, (21073/125000)⟩, ⟨139, true, (196163/1000000)⟩, ⟨124, true, (158471/250000)⟩, ⟨17, true, (30651/250000)⟩, ⟨18, true, (236473/1000000)⟩, ⟨15, true, (45167/250000)⟩, ⟨16, true, (160641/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 65, [23, 45, 2, 59, 40], ⟨189, true, (238907/1000000)⟩⟩, ⟨.polynomial 189, [45, 2, 8, 19, 43], ⟨69, true, (293107/1000000)⟩⟩, ⟨.polynomial 66, [81, 14, 40, 78, 45], ⟨236, true, (177011/1000000)⟩⟩, ⟨.polynomial 190, [0, 22, 41, 77, 53], ⟨136, true, (226929/1000000)⟩⟩, ⟨.polynomial 191, [83, 23, 42, 52, 54], ⟨146, true, (66717/250000)⟩⟩, ⟨.polynomial 192, [68, 6, 43, 23, 47], ⟨269, true, (58907/125000)⟩⟩, ⟨.polynomial 193, [44, 52, 68, 7, 55], ⟨167, true, (193741/1000000)⟩⟩, ⟨.polynomial 193, [56, 46, 45, 53, 69], ⟨169, false, (239353/1000000)⟩⟩]
def state85 : List Endpoint := [⟨169, false, (239353/1000000)⟩, ⟨167, true, (193741/1000000)⟩, ⟨269, true, (58907/125000)⟩, ⟨146, true, (66717/250000)⟩, ⟨136, true, (226929/1000000)⟩, ⟨236, true, (177011/1000000)⟩, ⟨69, true, (293107/1000000)⟩, ⟨189, true, (238907/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 194, [3, 54, 55, 9, 47], ⟨469, true, (300001/1000000)⟩⟩, ⟨.polynomial 195, [43, 68, 13, 31, 49], ⟨78, true, (157079/500000)⟩⟩, ⟨.polynomial 159, [47, 21, 88, 36, 51], ⟨357, true, (84347/500000)⟩⟩, ⟨.polynomial 196, [48, 84, 26, 37, 51], ⟨247, true, (86981/200000)⟩⟩, ⟨.polynomial 197, [49, 5, 27, 63, 52], ⟨267, true, (152137/500000)⟩⟩, ⟨.polynomial 198, [28, 59, 0, 58, 52], ⟨279, true, (7887/25000)⟩⟩, ⟨.polynomial 199, [3, 7, 65, 86, 54], ⟨567, true, (61343/500000)⟩⟩, ⟨.polynomial 160, [87, 61, 0, 60, 54], ⟨579, true, (2241/20000)⟩⟩]
def state86 : List Endpoint := [⟨579, true, (2241/20000)⟩, ⟨567, true, (61343/500000)⟩, ⟨279, true, (7887/25000)⟩, ⟨267, true, (152137/500000)⟩, ⟨247, true, (86981/200000)⟩, ⟨357, true, (84347/500000)⟩, ⟨78, true, (157079/500000)⟩, ⟨469, true, (300001/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨579, true, (2241/20000)⟩, ⟨567, true, (61343/500000)⟩, ⟨279, true, (7887/25000)⟩, ⟨247, true, (86981/200000)⟩, ⟨357, true, (84347/500000)⟩, ⟨78, true, (157079/500000)⟩, ⟨469, true, (300001/1000000)⟩, ⟨169, false, (239353/1000000)⟩, ⟨269, true, (58907/125000)⟩, ⟨136, true, (226929/1000000)⟩, ⟨236, true, (177011/1000000)⟩, ⟨69, true, (293107/1000000)⟩, ⟨189, true, (238907/1000000)⟩, ⟨149, true, (56413/250000)⟩, ⟨124, true, (158471/250000)⟩, ⟨18, true, (236473/1000000)⟩, ⟨15, true, (45167/250000)⟩, ⟨129, true, (76507/500000)⟩, ⟨239, true, (50013/125000)⟩, ⟨235, true, (487463/1000000)⟩, ⟨29, true, (35839/200000)⟩, ⟨589, true, (361291/1000000)⟩, ⟨569, true, (21671/62500)⟩, ⟨145, true, (163993/500000)⟩, ⟨389, true, (474651/1000000)⟩, ⟨378, true, (348567/1000000)⟩, ⟨138, true, (225733/500000)⟩, ⟨135, true, (538927/1000000)⟩, ⟨349, true, (297937/500000)⟩, ⟨347, true, (82497/200000)⟩, ⟨134, true, (58363/100000)⟩, ⟨345, true, (99783/250000)⟩, ⟨278, true, (259639/500000)⟩, ⟨128, true, (163893/250000)⟩, ⟨125, true, (467503/1000000)⟩, ⟨35, true, (24953/40000)⟩, ⟨126, true, (85797/200000)⟩, ⟨167, false, (3612/15625)⟩, ⟨137, false, (180031/500000)⟩, ⟨179, true, (21591/200000)⟩, ⟨679, true, (68053/500000)⟩, ⟨269, false, (55827/100000)⟩, ⟨256, false, (238651/500000)⟩, ⟨135, false, (38349/62500)⟩, ⟨134, false, (681141/1000000)⟩, ⟨123, true, (88489/250000)⟩, ⟨234, true, (88489/250000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨26, true, (300489/1000000)⟩, ⟨256, true, (7611/20000)⟩, ⟨58, false, (3263/4000)⟩, ⟨26, false, (24133/62500)⟩, ⟨289, false, (865083/1000000)⟩, ⟨249, false, (865083/1000000)⟩, ⟨28, false, (71515960949/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 19, 21, 22, 24, 29, 30, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 54, 55, 56, 61, 62, 65, 66, 69, 70, 71, 73, 74, 77, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 98] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 68, [15, 60, 63, 33, 54], ⟨168, true, (72501/500000)⟩⟩, ⟨.polynomial 200, [64, 33, 6, 61, 55], ⟨678, true, (5419/40000)⟩⟩, ⟨.polynomial 201, [66, 24, 13, 58, 9], ⟨59, true, (248609/1000000)⟩⟩, ⟨.polynomial 202, [21, 16, 20, 31, 56], ⟨139, true, (209761/1000000)⟩⟩, ⟨.polynomial 203, [21, 10, 12, 17, 57], ⟨169, true, (175987/1000000)⟩⟩, ⟨.polynomial 69, [35, 70, 62, 40, 34, 21, 43], ⟨45, true, (129711/250000)⟩⟩, ⟨.polynomial 204, [31, 3, 61, 41, 30, 71, 56], ⟨379, true, (115731/500000)⟩⟩, ⟨.polynomial 205, [46, 53, 0, 21, 3, 10, 60], ⟨137, true, (159613/500000)⟩⟩]
def state87 : List Endpoint := [⟨137, true, (159613/500000)⟩, ⟨379, true, (115731/500000)⟩, ⟨45, true, (129711/250000)⟩, ⟨169, true, (175987/1000000)⟩, ⟨139, true, (209761/1000000)⟩, ⟨59, true, (248609/1000000)⟩, ⟨678, true, (5419/40000)⟩, ⟨168, true, (72501/500000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 206, [48, 42, 47, 57, 3, 69, 45], ⟨259, true, (52377/100000)⟩⟩, ⟨.polynomial 207, [40, 57, 3, 19, 44, 71, 51], ⟨34, true, (282621/500000)⟩⟩, ⟨.polynomial 73, [41, 46, 33, 20, 37, 72, 54], ⟨256, true, (25637/62500)⟩⟩, ⟨.polynomial 117, [68, 21, 3, 73, 40, 47, 55], ⟨267, true, (163769/500000)⟩⟩, ⟨.polynomial 208, [51, 22, 5, 48, 8, 0, 50], ⟨269, true, (519653/1000000)⟩⟩, ⟨.polynomial 209, [25, 2, 34, 49, 69, 73, 54], ⟨158, true, (468653/1000000)⟩⟩, ⟨.polynomial 210, [4, 5, 45, 34, 8, 32, 67], ⟨35, true, (664873/1000000)⟩⟩, ⟨.polynomial 118, [58, 68, 46, 32, 38, 33, 6], ⟨134, false, (161569/250000)⟩⟩]
def state88 : List Endpoint := [⟨134, false, (161569/250000)⟩, ⟨35, true, (664873/1000000)⟩, ⟨158, true, (468653/1000000)⟩, ⟨269, true, (519653/1000000)⟩, ⟨267, true, (163769/500000)⟩, ⟨256, true, (25637/62500)⟩, ⟨34, true, (282621/500000)⟩, ⟨259, true, (52377/100000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨134, false, (161569/250000)⟩, ⟨35, true, (664873/1000000)⟩, ⟨158, true, (468653/1000000)⟩, ⟨269, true, (519653/1000000)⟩, ⟨256, true, (25637/62500)⟩, ⟨259, true, (52377/100000)⟩, ⟨139, true, (209761/1000000)⟩, ⟨678, true, (5419/40000)⟩, ⟨168, true, (72501/500000)⟩, ⟨579, true, (2241/20000)⟩, ⟨567, true, (61343/500000)⟩, ⟨279, true, (7887/25000)⟩, ⟨357, true, (84347/500000)⟩, ⟨136, true, (226929/1000000)⟩, ⟨189, true, (238907/1000000)⟩, ⟨129, true, (76507/500000)⟩, ⟨235, true, (487463/1000000)⟩, ⟨589, true, (361291/1000000)⟩, ⟨138, true, (225733/500000)⟩, ⟨345, true, (99783/250000)⟩, ⟨128, true, (163893/250000)⟩, ⟨125, true, (467503/1000000)⟩, ⟨167, false, (3612/15625)⟩, ⟨137, false, (180031/500000)⟩, ⟨179, true, (21591/200000)⟩, ⟨679, true, (68053/500000)⟩, ⟨269, false, (55827/100000)⟩, ⟨135, false, (38349/62500)⟩, ⟨123, true, (88489/250000)⟩, ⟨234, true, (88489/250000)⟩, ⟨28, true, (486489/1000000)⟩, ⟨26, false, (24133/62500)⟩, ⟨289, false, (865083/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 5, 7, 12, 14, 15, 16, 17, 18, 20, 25, 28, 33, 35, 37, 42, 47, 49, 50, 53, 54, 55, 56, 57, 59, 61, 62, 63, 67, 68, 71, 74, 75, 76, 79] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 211, [22, 32, 7, 15, 8, 11, 3], ⟨178, false, (16057/62500)⟩⟩, ⟨.polynomial 212, [22, 36, 3, 30, 21, 20, 1], ⟨258, true, (728821/1000000)⟩⟩, ⟨.polynomial 18, [38, 3, 39, 18, 32, 36, 33], ⟨358, true, (78943/200000)⟩⟩, ⟨.polynomial 136, [35, 30, 17, 19, 18, 0, 23], ⟨359, false, (8436/15625)⟩⟩, ⟨.polynomial 213, [3, 0, 18, 16, 28, 1, 37], ⟨135, false, (299969/500000)⟩⟩, ⟨.polynomial 119, [31, 0, 9, 11, 10, 18, 33], ⟨569, false, (367353/1000000)⟩⟩, ⟨.polynomial 137, [4, 12, 23, 34, 11, 24, 38], ⟨135, true, (597889/1000000)⟩⟩, ⟨.polynomial 214, [1, 30, 32, 0, 16, 20, 13], ⟨567, false, (60703/500000)⟩⟩]
def state89 : List Endpoint := [⟨567, false, (60703/500000)⟩, ⟨135, true, (597889/1000000)⟩, ⟨569, false, (367353/1000000)⟩, ⟨135, false, (299969/500000)⟩, ⟨359, false, (8436/15625)⟩, ⟨358, true, (78943/200000)⟩, ⟨258, true, (728821/1000000)⟩, ⟨178, false, (16057/62500)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmmpmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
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
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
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
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 18) (u := 0) (low := (61343/500000)) (high := (60703/500000))
    hstate89 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmmpmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmmpmpmm
