module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpm

/-! The scalar contradiction of the BC/FS route BoundsRmmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpmpmp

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

open MixedSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-92378782453/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((1202057/62500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-3751650603/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((3555535199/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-854819249/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((92413101439/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7315196853/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-16168478193/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2493779689/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11585670871/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb17 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht10 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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
  exact ht19

def seeds : List Endpoint := [⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨234, false, (657333591861/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨34, false, (102755637061/125000000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨23, false, (344673692733/1000000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (53799263957/500000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (59030136301/500000000000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (30275012761/100000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (60421409537/200000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (412271598817/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((412271598817/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (10100380259/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((10100380259/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (534895004283/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((534895004283/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (752469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((752469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43802821093/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43802821093/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (659469098883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((659469098883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (752469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((752469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (657333591861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((657333591861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (75283/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((75283/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109552761443/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109552761443/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (255762225313/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((255762225313/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (65947832717/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((65947832717/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (74999/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((74999/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (832004228653/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((832004228653/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (65947832717/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((65947832717/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875999/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875999/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (102755637061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((102755637061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (41744931329/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((41744931329/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (344673692733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((344673692733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (53799263957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-53799263957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (464820785251/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-464820785251/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (59030136301/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-59030136301/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (465104995717/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-465104995717/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (124001/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124001/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (30275012761/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-30275012761/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (498784113301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-498784113301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (60421409537/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-60421409537/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C89

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    signed_clause hs C89.terms (by
      have h := p.upper_area.1
      norm_num [C89.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 74, 69], ⟨356, false, (503999/1000000)⟩⟩, ⟨.polynomial 1, [56, 53, 35], ⟨245, true, (146799/500000)⟩⟩, ⟨.polynomial 2, [78, 65, 77, 68, 18], ⟨15, true, (2719/25000)⟩⟩, ⟨.polynomial 3, [79, 65, 76, 72, 14], ⟨36, true, (6453/62500)⟩⟩, ⟨.polynomial 4, [60, 56, 59, 57, 10], ⟨126, true, (1688/15625)⟩⟩, ⟨.polynomial 5, [87, 48, 81, 63, 13], ⟨38, true, (97267/1000000)⟩⟩, ⟨.polynomial 6, [82, 51, 0, 54, 25], ⟨358, true, (46593/500000)⟩⟩, ⟨.polynomial 7, [84, 48, 3, 54, 24], ⟨346, true, (5771/50000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (5771/50000)⟩, ⟨358, true, (46593/500000)⟩, ⟨38, true, (97267/1000000)⟩, ⟨126, true, (1688/15625)⟩, ⟨36, true, (6453/62500)⟩, ⟨15, true, (2719/25000)⟩, ⟨245, true, (146799/500000)⟩, ⟨356, false, (503999/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 49, 4, 52, 25], ⟨356, true, (2133/12500)⟩⟩, ⟨.polynomial 9, [70, 54, 67, 56, 18], ⟨138, true, (26319/250000)⟩⟩, ⟨.polynomial 10, [86, 37, 7, 52, 14], ⟨59, true, (108317/1000000)⟩⟩, ⟨.polynomial 11, [87, 37, 79, 2, 23], ⟨357, true, (157199/1000000)⟩⟩, ⟨.polynomial 12, [81, 5, 79, 3, 30], ⟨568, true, (82433/500000)⟩⟩, ⟨.polynomial 13, [81, 0, 80, 39, 25], ⟨578, true, (156149/1000000)⟩⟩, ⟨.polynomial 14, [89, 49, 11, 61, 18], ⟨14, true, (36651/250000)⟩⟩, ⟨.polynomial 15, [90, 42, 78, 59, 28], ⟨139, true, (52447/500000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (52447/500000)⟩, ⟨14, true, (36651/250000)⟩, ⟨578, true, (156149/1000000)⟩, ⟨568, true, (82433/500000)⟩, ⟨357, true, (157199/1000000)⟩, ⟨59, true, (108317/1000000)⟩, ⟨138, true, (26319/250000)⟩, ⟨356, true, (2133/12500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 41, 85, 54, 15], ⟨69, true, (108637/1000000)⟩⟩, ⟨.polynomial 17, [11, 49, 84, 62, 31], ⟨358, true, (49059/500000)⟩⟩, ⟨.polynomial 18, [77, 7, 55, 98, 75, 86, 36], ⟨279, true, (46869/500000)⟩⟩, ⟨.polynomial 19, [75, 87, 50, 99, 73, 16, 34], ⟨127, true, (18601/125000)⟩⟩, ⟨.polynomial 20, [67, 89, 61, 92, 12, 17, 38], ⟨146, true, (96041/500000)⟩⟩, ⟨.polynomial 21, [68, 89, 52, 97, 67, 18, 36], ⟨137, true, (43709/250000)⟩⟩, ⟨.polynomial 22, [63, 89, 61, 19, 12, 91, 40], ⟨168, true, (59377/500000)⟩⟩, ⟨.polynomial 23, [70, 85, 2, 17, 64, 93, 33], ⟨346, true, (116739/1000000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (116739/1000000)⟩, ⟨168, true, (59377/500000)⟩, ⟨137, true, (43709/250000)⟩, ⟨146, true, (96041/500000)⟩, ⟨127, true, (18601/125000)⟩, ⟨279, true, (46869/500000)⟩, ⟨358, true, (49059/500000)⟩, ⟨69, true, (108637/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 86, 53, 18, 65, 91, 34], ⟨356, true, (112/625)⟩⟩, ⟨.polynomial 25, [100, 77, 66, 105, 21, 78, 33], ⟨16, true, (55253/500000)⟩⟩, ⟨.polynomial 26, [97, 16, 88, 73, 96, 67, 43], ⟨468, true, (5989/50000)⟩⟩, ⟨.polynomial 27, [25, 68, 79, 74, 82, 71, 34], ⟨456, true, (2696/15625)⟩⟩, ⟨.polynomial 28, [83, 6, 78, 75, 82, 69, 35], ⟨467, true, (129591/1000000)⟩⟩, ⟨.polynomial 29, [109, 60, 80, 14, 97, 85, 31], ⟨27, true, (160719/1000000)⟩⟩, ⟨.polynomial 30, [99, 61, 56, 15, 98, 9, 32], ⟨67, true, (53697/500000)⟩⟩, ⟨.polynomial 31, [28, 61, 95, 64, 98, 62, 31], ⟨47, true, (122011/1000000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (122011/1000000)⟩, ⟨67, true, (53697/500000)⟩, ⟨27, true, (160719/1000000)⟩, ⟨467, true, (129591/1000000)⟩, ⟨456, true, (2696/15625)⟩, ⟨468, true, (5989/50000)⟩, ⟨16, true, (55253/500000)⟩, ⟨356, true, (112/625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [64, 97, 99, 63, 102, 60, 47], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 33, [15, 16, 100, 71, 27, 58, 51], ⟨689, true, (4673/40000)⟩⟩, ⟨.polynomial 34, [110, 57, 31, 71, 109, 58, 38], ⟨79, true, (28711/250000)⟩⟩, ⟨.polynomial 35, [5, 103, 86], ⟨25, true, (346719/1000000)⟩⟩, ⟨.polynomial 36, [32, 107, 12], ⟨34, true, (312987/1000000)⟩⟩, ⟨.polynomial 37, [55, 105, 25], ⟨37, false, (3129/5000)⟩⟩, ⟨.polynomial 38, [34, 12, 79], ⟨13, true, (153377/500000)⟩⟩, ⟨.polynomial 39, [35, 8, 79], ⟨37, true, (151821/500000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (151821/500000)⟩, ⟨13, true, (153377/500000)⟩, ⟨37, false, (3129/5000)⟩, ⟨34, true, (312987/1000000)⟩, ⟨25, true, (346719/1000000)⟩, ⟨79, true, (28711/250000)⟩, ⟨689, true, (4673/40000)⟩, ⟨178, true, (71839/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (151821/500000)⟩, ⟨13, true, (153377/500000)⟩, ⟨37, false, (3129/5000)⟩, ⟨34, true, (312987/1000000)⟩, ⟨25, true, (346719/1000000)⟩, ⟨79, true, (28711/250000)⟩, ⟨689, true, (4673/40000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (122011/1000000)⟩, ⟨67, true, (53697/500000)⟩, ⟨27, true, (160719/1000000)⟩, ⟨467, true, (129591/1000000)⟩, ⟨456, true, (2696/15625)⟩, ⟨468, true, (5989/50000)⟩, ⟨16, true, (55253/500000)⟩, ⟨356, true, (112/625)⟩, ⟨168, true, (59377/500000)⟩, ⟨146, true, (96041/500000)⟩, ⟨127, true, (18601/125000)⟩, ⟨279, true, (46869/500000)⟩, ⟨358, true, (49059/500000)⟩, ⟨69, true, (108637/1000000)⟩, ⟨139, true, (52447/500000)⟩, ⟨578, true, (156149/1000000)⟩, ⟨357, true, (157199/1000000)⟩, ⟨138, true, (26319/250000)⟩, ⟨38, true, (97267/1000000)⟩, ⟨126, true, (1688/15625)⟩, ⟨36, true, (6453/62500)⟩, ⟨15, true, (2719/25000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨23, false, (344673692733/1000000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 28, 30, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 78, 80, 81, 84, 85, 87, 88, 89, 90, 91, 92, 95, 96, 98, 100, 102, 103, 107, 108, 111, 116, 118, 119, 121, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [28, 21, 63], ⟨39, true, (60977/200000)⟩⟩, ⟨.polynomial 41, [9, 82, 60], ⟨45, true, (308011/1000000)⟩⟩, ⟨.polynomial 42, [84, 80, 15], ⟨48, true, (15289/50000)⟩⟩, ⟨.polynomial 43, [84, 12, 56], ⟨56, true, (146697/500000)⟩⟩, ⟨.polynomial 44, [18, 82, 20], ⟨18, true, (16113/50000)⟩⟩, ⟨.polynomial 45, [83, 26, 11], ⟨89, true, (159231/500000)⟩⟩, ⟨.polynomial 46, [83, 79, 21], ⟨235, true, (913/2500)⟩⟩, ⟨.polynomial 47, [81, 80, 19], ⟨245, true, (22409/62500)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (22409/62500)⟩, ⟨235, true, (913/2500)⟩, ⟨89, true, (159231/500000)⟩, ⟨18, true, (16113/50000)⟩, ⟨56, true, (146697/500000)⟩, ⟨48, true, (15289/50000)⟩, ⟨45, true, (308011/1000000)⟩, ⟨39, true, (60977/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [82, 79, 19], ⟨247, true, (315591/1000000)⟩⟩, ⟨.polynomial 49, [81, 27, 64], ⟨125, true, (41851/125000)⟩⟩, ⟨.polynomial 50, [82, 29, 61], ⟨259, true, (139869/500000)⟩⟩, ⟨.polynomial 51, [66, 34, 18], ⟨158, true, (392827/1000000)⟩⟩, ⟨.polynomial 52, [13, 14], ⟨17, true, (119103/1000000)⟩⟩, ⟨.polynomial 53, [65, 54], ⟨59, true, (139493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [62, 86, 95, 24, 101, 61], ⟨37, false, (123821/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [63, 87, 96, 25, 64, 53], ⟨237, false, (147729/250000)⟩⟩]
def state6 : List Endpoint := [⟨237, false, (147729/250000)⟩, ⟨37, false, (123821/200000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨17, true, (119103/1000000)⟩, ⟨158, true, (392827/1000000)⟩, ⟨259, true, (139869/500000)⟩, ⟨125, true, (41851/125000)⟩, ⟨247, true, (315591/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [63, 31, 12, 44, 17, 45], ⟨16, true, (57779/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 32, 13, 45, 14, 84, 75], ⟨468, true, (136527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 33, 14, 46, 97, 40, 72], ⟨169, true, (96983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 43, 100, 19, 98, 41, 73], ⟨179, true, (47131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [66, 85, 3, 48, 23, 88], ⟨346, true, (58477/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 86, 4, 49, 101, 41, 9], ⟨568, true, (228289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [68, 87, 5, 50, 27, 84, 2], ⟨679, true, (48139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 88, 6, 51, 17, 84, 73], ⟨689, true, (62397/500000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (62397/500000)⟩, ⟨679, true, (48139/500000)⟩, ⟨568, true, (228289/1000000)⟩, ⟨346, true, (58477/500000)⟩, ⟨179, true, (47131/500000)⟩, ⟨169, true, (96983/1000000)⟩, ⟨468, true, (136527/1000000)⟩, ⟨16, true, (57779/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [65, 77, 33, 105, 27, 93, 3], ⟨347, true, (77037/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [66, 78, 34, 106, 108, 40], ⟨357, true, (39689/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [67, 79, 35, 107, 27, 60, 91], ⟨137, false, (484791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 80, 36, 108, 24, 85, 9], ⟨478, true, (139599/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [69, 81, 37, 109, 108, 6], ⟨578, true, (524/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [69, 7, 107, 25, 112, 55], ⟨36, true, (26551/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [70, 8, 108, 26, 117, 23, 106], ⟨236, true, (30471/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [71, 9, 109, 27, 78, 51], ⟨356, false, (228473/500000)⟩⟩]
def state8 : List Endpoint := [⟨356, false, (228473/500000)⟩, ⟨236, true, (30471/250000)⟩, ⟨36, true, (26551/250000)⟩, ⟨578, true, (524/3125)⟩, ⟨478, true, (139599/1000000)⟩, ⟨137, false, (484791/1000000)⟩, ⟨357, true, (39689/250000)⟩, ⟨347, true, (77037/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [69, 97, 59, 1, 24, 101, 92], ⟨456, true, (185723/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [70, 98, 60, 2, 24, 8, 90], ⟨467, true, (26879/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [18, 98, 105, 3, 119, 35, 21], ⟨16, true, (5281/40000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [19, 99, 106, 4, 119, 34, 40], ⟨69, true, (32713/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [72, 3, 109, 110, 111, 26], ⟨126, true, (112353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 54, 0, 111, 113, 104, 62], ⟨368, true, (94303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 89, 100, 12, 39, 67, 117], ⟨17, true, (60683/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [72, 90, 101, 13, 104, 95, 20], ⟨167, true, (29207/250000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (29207/250000)⟩, ⟨17, true, (60683/500000)⟩, ⟨368, true, (94303/1000000)⟩, ⟨126, true, (112353/1000000)⟩, ⟨69, true, (32713/250000)⟩, ⟨16, true, (5281/40000)⟩, ⟨467, true, (26879/200000)⟩, ⟨456, true, (185723/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨167, true, (29207/250000)⟩, ⟨17, true, (60683/500000)⟩, ⟨368, true, (94303/1000000)⟩, ⟨126, true, (112353/1000000)⟩, ⟨69, true, (32713/250000)⟩, ⟨16, true, (5281/40000)⟩, ⟨467, true, (26879/200000)⟩, ⟨456, true, (185723/1000000)⟩, ⟨356, false, (228473/500000)⟩, ⟨236, true, (30471/250000)⟩, ⟨36, true, (26551/250000)⟩, ⟨578, true, (524/3125)⟩, ⟨478, true, (139599/1000000)⟩, ⟨137, false, (484791/1000000)⟩, ⟨357, true, (39689/250000)⟩, ⟨689, true, (62397/500000)⟩, ⟨679, true, (48139/500000)⟩, ⟨346, true, (58477/500000)⟩, ⟨179, true, (47131/500000)⟩, ⟨468, true, (136527/1000000)⟩, ⟨37, false, (123821/200000)⟩, ⟨59, true, (139493/1000000)⟩, ⟨259, true, (139869/500000)⟩, ⟨18, true, (16113/50000)⟩, ⟨56, true, (146697/500000)⟩, ⟨48, true, (15289/50000)⟩, ⟨45, true, (308011/1000000)⟩, ⟨13, true, (153377/500000)⟩, ⟨34, true, (312987/1000000)⟩, ⟨25, true, (346719/1000000)⟩, ⟨178, true, (71839/500000)⟩, ⟨356, true, (112/625)⟩, ⟨168, true, (59377/500000)⟩, ⟨358, true, (49059/500000)⟩, ⟨138, true, (26319/250000)⟩, ⟨38, true, (97267/1000000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 25, 26, 29, 35, 36, 37, 38, 41, 43, 44, 47, 55, 56, 60, 65, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 93, 94, 95, 97, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 125, 126, 127] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 58, 59, 61, 84, 29, 83], ⟨27, true, (42363/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [39, 59, 60, 62, 29, 83, 28], ⟨37, true, (187583/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 60, 61, 63, 83, 26, 7], ⟨67, true, (67313/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [41, 61, 62, 64, 28, 82, 26], ⟨78, true, (376143/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [42, 62, 63, 65, 21, 35, 69], ⟨367, true, (14019/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [42, 5, 61, 63, 74, 73, 22], ⟨347, true, (33663/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [43, 6, 62, 64, 39, 40, 8], ⟨378, true, (96571/1000000)⟩⟩, ⟨.polynomial 54, [6, 87, 79], ⟨25, true, (88863/250000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (88863/250000)⟩, ⟨378, true, (96571/1000000)⟩, ⟨347, true, (33663/200000)⟩, ⟨367, true, (14019/125000)⟩, ⟨78, true, (376143/1000000)⟩, ⟨67, true, (67313/500000)⟩, ⟨37, true, (187583/500000)⟩, ⟨27, true, (42363/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [18, 89, 25], ⟨34, true, (158079/500000)⟩⟩, ⟨.polynomial 56, [19, 14, 74], ⟨13, true, (331229/1000000)⟩⟩, ⟨.polynomial 57, [91, 87, 29], ⟨48, true, (322527/1000000)⟩⟩, ⟨.polynomial 58, [91, 8, 67], ⟨56, true, (160313/500000)⟩⟩, ⟨.polynomial 59, [58, 0, 89], ⟨568, false, (462797/1000000)⟩⟩, ⟨.polynomial 60, [18, 90, 45], ⟨18, true, (343779/1000000)⟩⟩, ⟨.polynomial 61, [91, 18, 29], ⟨89, true, (174323/500000)⟩⟩, ⟨.polynomial 62, [24, 86, 10], ⟨237, true, (81759/250000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (81759/250000)⟩, ⟨89, true, (174323/500000)⟩, ⟨18, true, (343779/1000000)⟩, ⟨568, false, (462797/1000000)⟩, ⟨56, true, (160313/500000)⟩, ⟨48, true, (322527/1000000)⟩, ⟨13, true, (331229/1000000)⟩, ⟨34, true, (158079/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [25, 86, 80], ⟨239, true, (76971/250000)⟩⟩, ⟨.polynomial 1, [91, 90, 24], ⟨245, true, (371723/1000000)⟩⟩, ⟨.polynomial 64, [92, 89, 24], ⟨247, true, (64079/200000)⟩⟩, ⟨.polynomial 65, [77, 75, 19], ⟨156, true, (75707/250000)⟩⟩, ⟨.polynomial 66, [78, 31, 50], ⟨158, true, (202179/500000)⟩⟩, ⟨.polynomial 67, [77, 76, 37], ⟨569, true, (141139/500000)⟩⟩, ⟨.polynomial 68, [107, 101, 14, 57, 75], ⟨28, true, (22629/200000)⟩⟩, ⟨.polynomial 2, [105, 101, 13, 44, 74], ⟨15, true, (133107/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (133107/1000000)⟩, ⟨28, true, (22629/200000)⟩, ⟨569, true, (141139/500000)⟩, ⟨158, true, (202179/500000)⟩, ⟨156, true, (75707/250000)⟩, ⟨247, true, (64079/200000)⟩, ⟨245, true, (371723/1000000)⟩, ⟨239, true, (76971/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [106, 101, 59, 12, 70], ⟨36, true, (54613/500000)⟩⟩, ⟨.polynomial 5, [110, 58, 107, 101, 69], ⟨38, true, (979/10000)⟩⟩, ⟨.polynomial 7, [17, 91, 1, 94, 78], ⟨346, true, (121617/1000000)⟩⟩, ⟨.polynomial 69, [93, 29, 60, 92, 35], ⟨138, true, (115897/1000000)⟩⟩, ⟨.polynomial 70, [54, 100, 108, 10, 82], ⟨457, true, (18929/200000)⟩⟩, ⟨.polynomial 71, [19, 88, 30, 97, 42], ⟨14, true, (179979/1000000)⟩⟩, ⟨.polynomial 15, [20, 87, 108, 96, 78], ⟨139, true, (112259/1000000)⟩⟩, ⟨.polynomial 72, [17, 88, 109, 10, 79], ⟨189, true, (52751/500000)⟩⟩]
def state13 : List Endpoint := [⟨189, true, (52751/500000)⟩, ⟨139, true, (112259/1000000)⟩, ⟨14, true, (179979/1000000)⟩, ⟨457, true, (18929/200000)⟩, ⟨138, true, (115897/1000000)⟩, ⟨346, true, (121617/1000000)⟩, ⟨38, true, (979/10000)⟩, ⟨36, true, (54613/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [100, 50, 1, 91, 45], ⟨149, true, (111969/1000000)⟩⟩, ⟨.polynomial 74, [21, 65, 110, 13, 20], ⟨16, true, (71563/500000)⟩⟩, ⟨.polynomial 75, [22, 49, 111, 12, 21], ⟨69, true, (143181/1000000)⟩⟩, ⟨.polynomial 17, [9, 95, 114, 102, 84], ⟨358, true, (24549/250000)⟩⟩, ⟨.polynomial 18, [20, 57, 99, 28, 19, 116, 89], ⟨279, true, (122499/1000000)⟩⟩, ⟨.polynomial 19, [112, 117, 96, 29, 18, 13, 87], ⟨127, true, (176943/1000000)⟩⟩, ⟨.polynomial 20, [106, 26, 103, 64, 11, 14, 91], ⟨146, true, (221413/1000000)⟩⟩, ⟨.polynomial 21, [107, 119, 98, 121, 33, 15, 89], ⟨137, true, (23587/125000)⟩⟩]
def state14 : List Endpoint := [⟨137, true, (23587/125000)⟩, ⟨146, true, (221413/1000000)⟩, ⟨127, true, (176943/1000000)⟩, ⟨279, true, (122499/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨69, true, (143181/1000000)⟩, ⟨16, true, (71563/500000)⟩, ⟨149, true, (111969/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨137, true, (23587/125000)⟩, ⟨146, true, (221413/1000000)⟩, ⟨127, true, (176943/1000000)⟩, ⟨279, true, (122499/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨69, true, (143181/1000000)⟩, ⟨16, true, (71563/500000)⟩, ⟨149, true, (111969/1000000)⟩, ⟨189, true, (52751/500000)⟩, ⟨139, true, (112259/1000000)⟩, ⟨14, true, (179979/1000000)⟩, ⟨457, true, (18929/200000)⟩, ⟨138, true, (115897/1000000)⟩, ⟨38, true, (979/10000)⟩, ⟨36, true, (54613/500000)⟩, ⟨15, true, (133107/1000000)⟩, ⟨28, true, (22629/200000)⟩, ⟨569, true, (141139/500000)⟩, ⟨156, true, (75707/250000)⟩, ⟨247, true, (64079/200000)⟩, ⟨245, true, (371723/1000000)⟩, ⟨237, true, (81759/250000)⟩, ⟨89, true, (174323/500000)⟩, ⟨18, true, (343779/1000000)⟩, ⟨56, true, (160313/500000)⟩, ⟨48, true, (322527/1000000)⟩, ⟨13, true, (331229/1000000)⟩, ⟨25, true, (88863/250000)⟩, ⟨378, true, (96571/1000000)⟩, ⟨347, true, (33663/200000)⟩, ⟨367, true, (14019/125000)⟩, ⟨78, true, (376143/1000000)⟩, ⟨67, true, (67313/500000)⟩, ⟨37, true, (187583/500000)⟩, ⟨17, true, (60683/500000)⟩, ⟨368, true, (94303/1000000)⟩, ⟨126, true, (112353/1000000)⟩, ⟨578, true, (524/3125)⟩, ⟨478, true, (139599/1000000)⟩, ⟨357, true, (39689/250000)⟩, ⟨689, true, (62397/500000)⟩, ⟨179, true, (47131/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨259, true, (139869/500000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 51, 52, 54, 55, 58, 60, 62, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [72, 85, 35, 15, 12, 24, 61], ⟨168, true, (130427/1000000)⟩⟩, ⟨.polynomial 76, [80, 23, 18, 17, 44, 84, 55], ⟨269, true, (103121/1000000)⟩⟩, ⟨.polynomial 23, [77, 85, 3, 15, 74, 27, 55], ⟨346, true, (31523/250000)⟩⟩, ⟨.polynomial 24, [76, 86, 21, 16, 75, 88, 56], ⟨356, true, (91267/500000)⟩⟩, ⟨.polynomial 28, [84, 4, 81, 79, 23, 76, 55], ⟨467, true, (137383/1000000)⟩⟩, ⟨.polynomial 29, [32, 72, 83, 15, 91, 86, 51], ⟨27, true, (89907/500000)⟩⟩, ⟨.polynomial 31, [21, 44, 29, 17, 91, 73, 50], ⟨47, true, (8767/62500)⟩⟩, ⟨.polynomial 32, [75, 41, 92, 74, 32, 73, 65], ⟨178, true, (19171/125000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (19171/125000)⟩, ⟨47, true, (8767/62500)⟩, ⟨27, true, (89907/500000)⟩, ⟨467, true, (137383/1000000)⟩, ⟨356, true, (91267/500000)⟩, ⟨346, true, (31523/250000)⟩, ⟨269, true, (103121/1000000)⟩, ⟨168, true, (130427/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [96, 49, 23, 78, 34, 71, 56], ⟨79, true, (123973/1000000)⟩⟩, ⟨.polynomial 35, [3, 95, 87], ⟨25, true, (182907/500000)⟩⟩, ⟨.polynomial 36, [24, 97, 7], ⟨34, true, (164159/500000)⟩⟩, ⟨.polynomial 38, [25, 17, 83], ⟨13, true, (43169/125000)⟩⟩, ⟨.polynomial 41, [5, 98, 23], ⟨45, true, (327917/1000000)⟩⟩, ⟨.polynomial 44, [19, 96, 12], ⟨18, true, (366553/1000000)⟩⟩, ⟨.polynomial 45, [97, 19, 54], ⟨89, true, (14439/40000)⟩⟩, ⟨.polynomial 48, [95, 92, 10], ⟨247, true, (323383/1000000)⟩⟩]
def state16 : List Endpoint := [⟨247, true, (323383/1000000)⟩, ⟨89, true, (14439/40000)⟩, ⟨18, true, (366553/1000000)⟩, ⟨45, true, (327917/1000000)⟩, ⟨13, true, (43169/125000)⟩, ⟨34, true, (164159/500000)⟩, ⟨25, true, (182907/500000)⟩, ⟨79, true, (123973/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [94, 18, 82], ⟨125, true, (362943/1000000)⟩⟩, ⟨.polynomial 50, [95, 20, 80], ⟨259, true, (308499/1000000)⟩⟩, ⟨.polynomial 77, [29, 85, 84], ⟨145, true, (56129/200000)⟩⟩, ⟨.polynomial 51, [85, 56, 11], ⟨158, true, (12939/31250)⟩⟩, ⟨.polynomial 52, [8, 62], ⟨17, true, (136349/1000000)⟩⟩, ⟨.polynomial 53, [38, 76], ⟨59, true, (35283/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [84, 100, 108, 16, 9, 42], ⟨457, true, (12177/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 19, 47, 37, 107, 32, 88], ⟨169, true, (100049/1000000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (100049/1000000)⟩, ⟨457, true, (12177/125000)⟩, ⟨59, true, (35283/250000)⟩, ⟨17, true, (136349/1000000)⟩, ⟨158, true, (12939/31250)⟩, ⟨145, true, (56129/200000)⟩, ⟨259, true, (308499/1000000)⟩, ⟨125, true, (362943/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [85, 63, 110, 57, 37, 78], ⟨78, false, (614151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 64, 111, 58, 109, 34, 90], ⟨179, true, (23761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [86, 98, 32, 40, 111, 30, 6], ⟨568, true, (234529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 99, 33, 41, 58, 55, 19], ⟨678, true, (145403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [88, 100, 34, 42, 19, 98, 2], ⟨679, true, (48853/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 101, 35, 43, 14, 98, 37], ⟨689, true, (6643/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [72, 60, 62, 44, 55, 104, 68], ⟨468, true, (357/2500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [89, 8, 117, 24, 115, 38, 96], ⟨179, true, (23889/250000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (23889/250000)⟩, ⟨468, true, (357/2500)⟩, ⟨689, true, (6643/50000)⟩, ⟨679, true, (48853/500000)⟩, ⟨678, true, (145403/1000000)⟩, ⟨568, true, (234529/1000000)⟩, ⟨179, true, (23761/250000)⟩, ⟨78, false, (614151/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨179, true, (23889/250000)⟩, ⟨468, true, (357/2500)⟩, ⟨689, true, (6643/50000)⟩, ⟨679, true, (48853/500000)⟩, ⟨678, true, (145403/1000000)⟩, ⟨568, true, (234529/1000000)⟩, ⟨78, false, (614151/1000000)⟩, ⟨169, true, (100049/1000000)⟩, ⟨457, true, (12177/125000)⟩, ⟨59, true, (35283/250000)⟩, ⟨17, true, (136349/1000000)⟩, ⟨145, true, (56129/200000)⟩, ⟨259, true, (308499/1000000)⟩, ⟨125, true, (362943/1000000)⟩, ⟨247, true, (323383/1000000)⟩, ⟨89, true, (14439/40000)⟩, ⟨18, true, (366553/1000000)⟩, ⟨13, true, (43169/125000)⟩, ⟨34, true, (164159/500000)⟩, ⟨25, true, (182907/500000)⟩, ⟨178, true, (19171/125000)⟩, ⟨47, true, (8767/62500)⟩, ⟨356, true, (91267/500000)⟩, ⟨346, true, (31523/250000)⟩, ⟨269, true, (103121/1000000)⟩, ⟨168, true, (130427/1000000)⟩, ⟨146, true, (221413/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨138, true, (115897/1000000)⟩, ⟨38, true, (979/10000)⟩, ⟨15, true, (133107/1000000)⟩, ⟨156, true, (75707/250000)⟩, ⟨245, true, (371723/1000000)⟩, ⟨237, true, (81759/250000)⟩, ⟨56, true, (160313/500000)⟩, ⟨48, true, (322527/1000000)⟩, ⟨347, true, (33663/200000)⟩, ⟨67, true, (67313/500000)⟩, ⟨126, true, (112353/1000000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 28, 29, 30, 31, 33, 36, 44, 45, 47, 50, 52, 53, 56, 57, 61, 64, 68, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [51, 60, 37, 81, 83, 22], ⟨357, true, (79681/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [52, 61, 38, 82, 18, 45, 68], ⟨137, false, (477773/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 62, 39, 83, 37, 66, 3], ⟨478, true, (17973/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [54, 63, 40, 84, 83, 8], ⟨578, true, (33763/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [54, 9, 82, 38, 87, 33], ⟨36, true, (109457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [55, 10, 83, 39, 35, 21], ⟨16, true, (74111/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [56, 11, 84, 40, 15, 21], ⟨69, true, (147033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [57, 12, 85, 41, 64, 34], ⟨356, false, (8533/20000)⟩⟩]
def state19 : List Endpoint := [⟨356, false, (8533/20000)⟩, ⟨69, true, (147033/1000000)⟩, ⟨16, true, (74111/500000)⟩, ⟨36, true, (109457/1000000)⟩, ⟨578, true, (33763/200000)⟩, ⟨478, true, (17973/125000)⟩, ⟨137, false, (477773/1000000)⟩, ⟨357, true, (79681/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 12, 86, 45, 93, 41, 85], ⟨236, true, (128439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [56, 76, 47, 0, 41, 80, 20], ⟨456, true, (189443/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [57, 77, 48, 1, 24, 46, 73], ⟨467, true, (1729/12500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 1, 85, 86, 87, 24], ⟨126, true, (23229/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 38, 0, 87, 89, 81, 40], ⟨368, true, (9543/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 72, 78, 12, 80, 44, 20], ⟨167, true, (60213/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 76, 77, 22, 32, 97, 31], ⟨37, true, (394999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 77, 78, 23, 97, 49, 9], ⟨67, true, (142633/1000000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (142633/1000000)⟩, ⟨37, true, (394999/1000000)⟩, ⟨167, true, (60213/500000)⟩, ⟨368, true, (9543/100000)⟩, ⟨126, true, (23229/200000)⟩, ⟨467, true, (1729/12500)⟩, ⟨456, true, (189443/1000000)⟩, ⟨236, true, (128439/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [58, 78, 79, 24, 39, 38, 83], ⟨367, true, (1429/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [59, 79, 80, 25, 18, 22, 42], ⟨678, true, (75339/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [59, 4, 78, 80, 89, 88, 41], ⟨347, true, (1387/8000)⟩⟩, ⟨.polynomial 56, [14, 13, 86], ⟨13, true, (350679/1000000)⟩⟩, ⟨.polynomial 78, [41, 101, 28], ⟨45, true, (5167/15625)⟩⟩, ⟨.polynomial 57, [103, 99, 22], ⟨48, true, (411/1250)⟩⟩, ⟨.polynomial 58, [103, 6, 82], ⟨56, true, (328633/1000000)⟩⟩, ⟨.polynomial 59, [73, 0, 101], ⟨568, false, (45479/100000)⟩⟩]
def state21 : List Endpoint := [⟨568, false, (45479/100000)⟩, ⟨56, true, (328633/1000000)⟩, ⟨48, true, (411/1250)⟩, ⟨45, true, (5167/15625)⟩, ⟨13, true, (350679/1000000)⟩, ⟨347, true, (1387/8000)⟩, ⟨678, true, (75339/500000)⟩, ⟨367, true, (1429/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [18, 102, 49], ⟨18, true, (371649/1000000)⟩⟩, ⟨.polynomial 61, [103, 18, 27], ⟨89, true, (372893/1000000)⟩⟩, ⟨.polynomial 62, [17, 98, 9], ⟨237, true, (335759/1000000)⟩⟩, ⟨.polynomial 63, [18, 51, 93], ⟨239, true, (4057/12500)⟩⟩, ⟨.polynomial 1, [103, 102, 18], ⟨245, true, (375443/1000000)⟩⟩, ⟨.polynomial 64, [104, 101, 18], ⟨247, true, (2027/6250)⟩⟩, ⟨.polynomial 79, [29, 95, 89], ⟨359, true, (172681/500000)⟩⟩, ⟨.polynomial 65, [93, 91, 17], ⟨156, true, (153213/500000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (153213/500000)⟩, ⟨359, true, (172681/500000)⟩, ⟨247, true, (2027/6250)⟩, ⟨245, true, (375443/1000000)⟩, ⟨239, true, (4057/12500)⟩, ⟨237, true, (335759/1000000)⟩, ⟨89, true, (372893/1000000)⟩, ⟨18, true, (371649/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨156, true, (153213/500000)⟩, ⟨359, true, (172681/500000)⟩, ⟨247, true, (2027/6250)⟩, ⟨245, true, (375443/1000000)⟩, ⟨239, true, (4057/12500)⟩, ⟨237, true, (335759/1000000)⟩, ⟨89, true, (372893/1000000)⟩, ⟨18, true, (371649/1000000)⟩, ⟨568, false, (45479/100000)⟩, ⟨56, true, (328633/1000000)⟩, ⟨48, true, (411/1250)⟩, ⟨45, true, (5167/15625)⟩, ⟨13, true, (350679/1000000)⟩, ⟨347, true, (1387/8000)⟩, ⟨678, true, (75339/500000)⟩, ⟨367, true, (1429/12500)⟩, ⟨67, true, (142633/1000000)⟩, ⟨37, true, (394999/1000000)⟩, ⟨368, true, (9543/100000)⟩, ⟨356, false, (8533/20000)⟩, ⟨578, true, (33763/200000)⟩, ⟨478, true, (17973/125000)⟩, ⟨137, false, (477773/1000000)⟩, ⟨357, true, (79681/500000)⟩, ⟨179, true, (23889/250000)⟩, ⟨689, true, (6643/50000)⟩, ⟨679, true, (48853/500000)⟩, ⟨59, true, (35283/250000)⟩, ⟨17, true, (136349/1000000)⟩, ⟨259, true, (308499/1000000)⟩, ⟨125, true, (362943/1000000)⟩, ⟨25, true, (182907/500000)⟩, ⟨178, true, (19171/125000)⟩, ⟨346, true, (31523/250000)⟩, ⟨168, true, (130427/1000000)⟩, ⟨358, true, (24549/250000)⟩, ⟨38, true, (979/10000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨48, false, (74999/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24, 28, 29, 30, 31, 32, 34, 35, 41, 42, 44, 45, 51, 52, 55, 57, 59, 61, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [59, 20, 32], ⟨158, true, (415183/1000000)⟩⟩, ⟨.polynomial 67, [58, 57, 27], ⟨569, true, (141853/500000)⟩⟩, ⟨.polynomial 68, [84, 79, 33, 38, 56], ⟨28, true, (358/3125)⟩⟩, ⟨.polynomial 2, [83, 79, 15, 30, 55], ⟨15, true, (137059/1000000)⟩⟩, ⟨.polynomial 3, [84, 79, 40, 13, 51], ⟨36, true, (6897/62500)⟩⟩, ⟨.polynomial 80, [14, 11, 32, 80, 52], ⟨69, true, (387/2500)⟩⟩, ⟨.polynomial 5, [88, 41, 86, 80, 51], ⟨38, true, (97909/1000000)⟩⟩, ⟨.polynomial 69, [72, 25, 42, 71, 26], ⟨138, true, (31343/250000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (31343/250000)⟩, ⟨38, true, (97909/1000000)⟩, ⟨69, true, (387/2500)⟩, ⟨36, true, (6897/62500)⟩, ⟨15, true, (137059/1000000)⟩, ⟨28, true, (358/3125)⟩, ⟨569, true, (141853/500000)⟩, ⟨158, true, (415183/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 81, [43, 71, 9, 26, 27], ⟨389, true, (24663/250000)⟩⟩, ⟨.polynomial 70, [20, 79, 87, 12, 64], ⟨457, true, (1229/12500)⟩⟩, ⟨.polynomial 71, [22, 70, 38, 77, 32], ⟨14, true, (100497/500000)⟩⟩, ⟨.polynomial 15, [23, 69, 87, 76, 60], ⟨139, true, (57501/500000)⟩⟩, ⟨.polynomial 72, [19, 70, 88, 11, 61], ⟨189, true, (110959/1000000)⟩⟩, ⟨.polynomial 73, [80, 37, 1, 73, 35], ⟨149, true, (115407/1000000)⟩⟩, ⟨.polynomial 74, [23, 48, 89, 14, 22], ⟨16, true, (39227/250000)⟩⟩, ⟨.polynomial 17, [8, 76, 92, 81, 65], ⟨358, true, (49099/500000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (49099/500000)⟩, ⟨16, true, (39227/250000)⟩, ⟨149, true, (115407/1000000)⟩, ⟨189, true, (110959/1000000)⟩, ⟨139, true, (57501/500000)⟩, ⟨14, true, (100497/500000)⟩, ⟨457, true, (1229/12500)⟩, ⟨389, true, (24663/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [21, 43, 78, 47, 20, 94, 70], ⟨279, true, (127387/1000000)⟩⟩, ⟨.polynomial 19, [90, 95, 77, 48, 19, 13, 68], ⟨127, true, (90477/500000)⟩⟩, ⟨.polynomial 20, [85, 27, 82, 29, 51, 14, 72], ⟨146, true, (5733/25000)⟩⟩, ⟨.polynomial 22, [83, 96, 37, 15, 11, 28, 73], ⟨168, true, (67821/500000)⟩⟩, ⟨.polynomial 82, [50, 95, 20, 17, 91, 27, 67], ⟨126, true, (118003/1000000)⟩⟩, ⟨.polynomial 76, [92, 27, 19, 18, 50, 96, 68], ⟨269, true, (27347/250000)⟩⟩, ⟨.polynomial 23, [89, 97, 3, 15, 86, 32, 68], ⟨346, true, (63949/500000)⟩⟩, ⟨.polynomial 24, [88, 98, 23, 16, 87, 100, 69], ⟨356, true, (36601/200000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (36601/200000)⟩, ⟨346, true, (63949/500000)⟩, ⟨269, true, (27347/250000)⟩, ⟨126, true, (118003/1000000)⟩, ⟨168, true, (67821/500000)⟩, ⟨146, true, (5733/25000)⟩, ⟨127, true, (90477/500000)⟩, ⟨279, true, (127387/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [55, 84, 94, 13, 102, 97, 64], ⟨27, true, (18527/100000)⟩⟩, ⟨.polynomial 31, [21, 46, 32, 15, 102, 85, 63], ⟨47, true, (36623/250000)⟩⟩, ⟨.polynomial 32, [87, 54, 103, 86, 36, 85, 77], ⟨178, true, (156233/1000000)⟩⟩, ⟨.polynomial 35, [2, 105, 97], ⟨25, true, (37127/100000)⟩⟩, ⟨.polynomial 36, [23, 107, 5], ⟨34, true, (53/160)⟩⟩, ⟨.polynomial 38, [24, 14, 93], ⟨13, true, (18013/50000)⟩⟩, ⟨.polynomial 41, [4, 108, 20], ⟨45, true, (84453/250000)⟩⟩, ⟨.polynomial 44, [16, 106, 11], ⟨18, true, (7711/20000)⟩⟩]
def state26 : List Endpoint := [⟨18, true, (7711/20000)⟩, ⟨45, true, (84453/250000)⟩, ⟨13, true, (18013/50000)⟩, ⟨34, true, (53/160)⟩, ⟨25, true, (37127/100000)⟩, ⟨178, true, (156233/1000000)⟩, ⟨47, true, (36623/250000)⟩, ⟨27, true, (18527/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [107, 26, 57], ⟨89, true, (19033/50000)⟩⟩, ⟨.polynomial 49, [103, 15, 92], ⟨125, true, (183477/500000)⟩⟩, ⟨.polynomial 50, [104, 17, 90], ⟨259, true, (313387/1000000)⟩⟩, ⟨.polynomial 77, [25, 95, 94], ⟨145, true, (1777/6250)⟩⟩, ⟨.polynomial 51, [95, 56, 9], ⟨158, true, (6532/15625)⟩⟩, ⟨.polynomial 52, [7, 74], ⟨17, true, (28447/200000)⟩⟩, ⟨.polynomial 53, [36, 86], ⟨59, true, (70923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [94, 109, 117, 14, 8, 42], ⟨457, true, (6207/62500)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (6207/62500)⟩, ⟨59, true, (70923/500000)⟩, ⟨17, true, (28447/200000)⟩, ⟨158, true, (6532/15625)⟩, ⟨145, true, (1777/6250)⟩, ⟨259, true, (313387/1000000)⟩, ⟨125, true, (183477/500000)⟩, ⟨89, true, (19033/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨457, true, (6207/62500)⟩, ⟨59, true, (70923/500000)⟩, ⟨17, true, (28447/200000)⟩, ⟨158, true, (6532/15625)⟩, ⟨145, true, (1777/6250)⟩, ⟨259, true, (313387/1000000)⟩, ⟨125, true, (183477/500000)⟩, ⟨89, true, (19033/50000)⟩, ⟨18, true, (7711/20000)⟩, ⟨13, true, (18013/50000)⟩, ⟨34, true, (53/160)⟩, ⟨25, true, (37127/100000)⟩, ⟨178, true, (156233/1000000)⟩, ⟨47, true, (36623/250000)⟩, ⟨356, true, (36601/200000)⟩, ⟨346, true, (63949/500000)⟩, ⟨269, true, (27347/250000)⟩, ⟨126, true, (118003/1000000)⟩, ⟨168, true, (67821/500000)⟩, ⟨146, true, (5733/25000)⟩, ⟨279, true, (127387/1000000)⟩, ⟨358, true, (49099/500000)⟩, ⟨16, true, (39227/250000)⟩, ⟨149, true, (115407/1000000)⟩, ⟨189, true, (110959/1000000)⟩, ⟨139, true, (57501/500000)⟩, ⟨389, true, (24663/250000)⟩, ⟨138, true, (31343/250000)⟩, ⟨38, true, (97909/1000000)⟩, ⟨36, true, (6897/62500)⟩, ⟨15, true, (137059/1000000)⟩, ⟨156, true, (153213/500000)⟩, ⟨247, true, (2027/6250)⟩, ⟨245, true, (375443/1000000)⟩, ⟨237, true, (335759/1000000)⟩, ⟨56, true, (328633/1000000)⟩, ⟨48, true, (411/1250)⟩, ⟨347, true, (1387/8000)⟩, ⟨678, true, (75339/500000)⟩, ⟨367, true, (1429/12500)⟩, ⟨67, true, (142633/1000000)⟩, ⟨37, true, (394999/1000000)⟩, ⟨478, true, (17973/125000)⟩, ⟨357, true, (79681/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 36, 40, 42, 43, 45, 49, 50, 53, 54, 55, 56, 57, 61, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 14, 35, 29, 82, 25, 64], ⟨169, true, (50627/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [61, 44, 85, 42, 29, 55], ⟨78, false, (76693/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 72, 24, 31, 85, 23, 5], ⟨568, true, (235739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [62, 73, 25, 32, 10, 29, 27], ⟨689, true, (439/3125)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [48, 43, 44, 33, 40, 76, 46], ⟨468, true, (145593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 5, 89, 18, 87, 28, 69], ⟨179, true, (4801/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [61, 69, 46, 90, 92, 20], ⟨357, true, (159447/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [62, 70, 47, 91, 16, 56, 77], ⟨137, false, (475063/1000000)⟩⟩]
def state28 : List Endpoint := [⟨137, false, (475063/1000000)⟩, ⟨357, true, (159447/1000000)⟩, ⟨179, true, (4801/50000)⟩, ⟨468, true, (145593/1000000)⟩, ⟨689, true, (439/3125)⟩, ⟨568, true, (235739/1000000)⟩, ⟨78, false, (76693/125000)⟩, ⟨169, true, (50627/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [63, 71, 48, 92, 44, 75, 3], ⟨478, true, (18179/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 72, 49, 93, 92, 6], ⟨578, true, (33807/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [64, 7, 91, 45, 96, 38], ⟨36, true, (22071/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [65, 8, 92, 46, 41, 19], ⟨16, true, (159113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 9, 93, 47, 13, 19], ⟨69, true, (39447/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [67, 10, 94, 48, 73, 34], ⟨356, false, (417749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 52, 95, 54, 102, 48, 94], ⟨236, true, (129797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 85, 32, 0, 48, 89, 19], ⟨456, true, (95507/500000)⟩⟩]
def state29 : List Endpoint := [⟨456, true, (95507/500000)⟩, ⟨236, true, (129797/1000000)⟩, ⟨356, false, (417749/1000000)⟩, ⟨69, true, (39447/250000)⟩, ⟨16, true, (159113/1000000)⟩, ⟨36, true, (22071/200000)⟩, ⟨578, true, (33807/200000)⟩, ⟨478, true, (18179/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [67, 86, 33, 1, 48, 53, 82], ⟨467, true, (140003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 87, 34, 2, 37, 85, 11], ⟨679, true, (98443/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [68, 37, 35, 96, 98, 90, 45], ⟨368, true, (24109/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [67, 81, 87, 12, 89, 50, 18], ⟨167, true, (60563/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [67, 85, 86, 20, 30, 106, 29], ⟨37, true, (199853/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 86, 87, 21, 106, 56, 9], ⟨67, true, (146243/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [69, 87, 88, 22, 37, 36, 92], ⟨367, true, (28679/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [70, 88, 89, 23, 18, 20, 41], ⟨678, true, (6191/40000)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (6191/40000)⟩, ⟨367, true, (28679/250000)⟩, ⟨67, true, (146243/1000000)⟩, ⟨37, true, (199853/500000)⟩, ⟨167, true, (60563/500000)⟩, ⟨368, true, (24109/250000)⟩, ⟨679, true, (98443/1000000)⟩, ⟨467, true, (140003/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨678, true, (6191/40000)⟩, ⟨367, true, (28679/250000)⟩, ⟨67, true, (146243/1000000)⟩, ⟨37, true, (199853/500000)⟩, ⟨167, true, (60563/500000)⟩, ⟨368, true, (24109/250000)⟩, ⟨679, true, (98443/1000000)⟩, ⟨467, true, (140003/1000000)⟩, ⟨456, true, (95507/500000)⟩, ⟨236, true, (129797/1000000)⟩, ⟨356, false, (417749/1000000)⟩, ⟨69, true, (39447/250000)⟩, ⟨16, true, (159113/1000000)⟩, ⟨36, true, (22071/200000)⟩, ⟨578, true, (33807/200000)⟩, ⟨478, true, (18179/125000)⟩, ⟨137, false, (475063/1000000)⟩, ⟨357, true, (159447/1000000)⟩, ⟨179, true, (4801/50000)⟩, ⟨468, true, (145593/1000000)⟩, ⟨689, true, (439/3125)⟩, ⟨457, true, (6207/62500)⟩, ⟨59, true, (70923/500000)⟩, ⟨17, true, (28447/200000)⟩, ⟨259, true, (313387/1000000)⟩, ⟨125, true, (183477/500000)⟩, ⟨25, true, (37127/100000)⟩, ⟨178, true, (156233/1000000)⟩, ⟨47, true, (36623/250000)⟩, ⟨346, true, (63949/500000)⟩, ⟨269, true, (27347/250000)⟩, ⟨168, true, (67821/500000)⟩, ⟨358, true, (49099/500000)⟩, ⟨38, true, (97909/1000000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨235, false, (752469/1000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 42, 45, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [36, 4, 53, 55, 64, 63, 29], ⟨347, true, (34727/200000)⟩⟩, ⟨.polynomial 56, [14, 13, 61], ⟨13, true, (90617/250000)⟩⟩, ⟨.polynomial 78, [30, 76, 23], ⟨45, true, (84701/250000)⟩⟩, ⟨.polynomial 57, [78, 74, 22], ⟨48, true, (331593/1000000)⟩⟩, ⟨.polynomial 58, [78, 6, 57], ⟨56, true, (332243/1000000)⟩⟩, ⟨.polynomial 59, [49, 0, 76], ⟨568, false, (22559/50000)⟩⟩, ⟨.polynomial 60, [18, 77, 37], ⟨18, true, (77551/200000)⟩⟩, ⟨.polynomial 61, [78, 18, 27], ⟨89, true, (97817/250000)⟩⟩]
def state31 : List Endpoint := [⟨89, true, (97817/250000)⟩, ⟨18, true, (77551/200000)⟩, ⟨568, false, (22559/50000)⟩, ⟨56, true, (332243/1000000)⟩, ⟨48, true, (331593/1000000)⟩, ⟨45, true, (84701/250000)⟩, ⟨13, true, (90617/250000)⟩, ⟨347, true, (34727/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 62, [17, 73, 9], ⟨237, true, (337513/1000000)⟩⟩, ⟨.polynomial 63, [18, 39, 68], ⟨239, true, (66437/200000)⟩⟩, ⟨.polynomial 1, [78, 77, 18], ⟨245, true, (188507/500000)⟩⟩, ⟨.polynomial 64, [79, 76, 18], ⟨247, true, (326003/1000000)⟩⟩, ⟨.polynomial 79, [29, 70, 64], ⟨359, true, (345447/1000000)⟩⟩, ⟨.polynomial 65, [68, 66, 17], ⟨156, true, (153563/500000)⟩⟩, ⟨.polynomial 66, [69, 28, 41], ⟨158, true, (104567/250000)⟩⟩, ⟨.polynomial 67, [68, 67, 21], ⟨569, true, (284443/1000000)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (284443/1000000)⟩, ⟨158, true, (104567/250000)⟩, ⟨156, true, (153563/500000)⟩, ⟨359, true, (345447/1000000)⟩, ⟨247, true, (326003/1000000)⟩, ⟨245, true, (188507/500000)⟩, ⟨239, true, (66437/200000)⟩, ⟨237, true, (337513/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 68, [94, 89, 42, 49, 66], ⟨28, true, (57587/500000)⟩⟩, ⟨.polynomial 2, [93, 89, 15, 39, 65], ⟨15, true, (13937/100000)⟩⟩, ⟨.polynomial 3, [94, 89, 51, 13, 62], ⟨36, true, (55379/500000)⟩⟩, ⟨.polynomial 80, [14, 11, 41, 90, 63], ⟨69, true, (163377/1000000)⟩⟩, ⟨.polynomial 5, [98, 52, 96, 90, 62], ⟨38, true, (9791/100000)⟩⟩, ⟨.polynomial 69, [82, 26, 53, 81, 31], ⟨138, true, (129163/1000000)⟩⟩, ⟨.polynomial 81, [54, 81, 9, 27, 32], ⟨389, true, (50803/500000)⟩⟩, ⟨.polynomial 70, [20, 89, 97, 12, 74], ⟨457, true, (99669/1000000)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (99669/1000000)⟩, ⟨389, true, (50803/500000)⟩, ⟨138, true, (129163/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨69, true, (163377/1000000)⟩, ⟨36, true, (55379/500000)⟩, ⟨15, true, (13937/100000)⟩, ⟨28, true, (57587/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [22, 80, 47, 87, 40], ⟨14, true, (210211/1000000)⟩⟩, ⟨.polynomial 15, [23, 79, 97, 86, 71], ⟨139, true, (14583/125000)⟩⟩, ⟨.polynomial 72, [19, 80, 98, 11, 72], ⟨189, true, (22733/200000)⟩⟩, ⟨.polynomial 73, [90, 45, 1, 83, 43], ⟨149, true, (23369/200000)⟩⟩, ⟨.polynomial 74, [23, 59, 99, 14, 22], ⟨16, true, (163191/1000000)⟩⟩, ⟨.polynomial 18, [20, 51, 87, 55, 19, 103, 79], ⟨279, true, (129333/1000000)⟩⟩, ⟨.polynomial 19, [99, 104, 86, 56, 18, 12, 77], ⟨127, true, (45779/250000)⟩⟩, ⟨.polynomial 20, [94, 26, 91, 28, 60, 13, 81], ⟨146, true, (232719/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (232719/1000000)⟩, ⟨127, true, (45779/250000)⟩, ⟨279, true, (129333/1000000)⟩, ⟨16, true, (163191/1000000)⟩, ⟨149, true, (23369/200000)⟩, ⟨189, true, (22733/200000)⟩, ⟨139, true, (14583/125000)⟩, ⟨14, true, (210211/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [92, 105, 37, 14, 10, 27, 82], ⟨168, true, (138009/1000000)⟩⟩, ⟨.polynomial 82, [58, 104, 19, 16, 100, 26, 77], ⟨126, true, (24089/200000)⟩⟩, ⟨.polynomial 76, [101, 26, 18, 17, 58, 105, 78], ⟨269, true, (14019/125000)⟩⟩, ⟨.polynomial 23, [98, 106, 3, 14, 95, 31, 78], ⟨346, true, (25737/200000)⟩⟩, ⟨.polynomial 24, [97, 107, 22, 15, 96, 109, 79], ⟨356, true, (183097/1000000)⟩⟩, ⟨.polynomial 29, [63, 93, 103, 12, 111, 106, 74], ⟨27, true, (187821/1000000)⟩⟩, ⟨.polynomial 31, [20, 53, 31, 14, 111, 94, 73], ⟨47, true, (4679/31250)⟩⟩, ⟨.polynomial 32, [96, 62, 112, 95, 35, 94, 86], ⟨178, true, (78701/500000)⟩⟩]
def state35 : List Endpoint := [⟨178, true, (78701/500000)⟩, ⟨47, true, (4679/31250)⟩, ⟨27, true, (187821/1000000)⟩, ⟨356, true, (183097/1000000)⟩, ⟨346, true, (25737/200000)⟩, ⟨269, true, (14019/125000)⟩, ⟨126, true, (24089/200000)⟩, ⟨168, true, (138009/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨178, true, (78701/500000)⟩, ⟨47, true, (4679/31250)⟩, ⟨27, true, (187821/1000000)⟩, ⟨356, true, (183097/1000000)⟩, ⟨346, true, (25737/200000)⟩, ⟨269, true, (14019/125000)⟩, ⟨126, true, (24089/200000)⟩, ⟨168, true, (138009/1000000)⟩, ⟨146, true, (232719/1000000)⟩, ⟨127, true, (45779/250000)⟩, ⟨279, true, (129333/1000000)⟩, ⟨16, true, (163191/1000000)⟩, ⟨149, true, (23369/200000)⟩, ⟨189, true, (22733/200000)⟩, ⟨139, true, (14583/125000)⟩, ⟨457, true, (99669/1000000)⟩, ⟨389, true, (50803/500000)⟩, ⟨138, true, (129163/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨69, true, (163377/1000000)⟩, ⟨36, true, (55379/500000)⟩, ⟨15, true, (13937/100000)⟩, ⟨569, true, (284443/1000000)⟩, ⟨156, true, (153563/500000)⟩, ⟨247, true, (326003/1000000)⟩, ⟨245, true, (188507/500000)⟩, ⟨237, true, (337513/1000000)⟩, ⟨56, true, (332243/1000000)⟩, ⟨48, true, (331593/1000000)⟩, ⟨347, true, (34727/200000)⟩, ⟨678, true, (6191/40000)⟩, ⟨367, true, (28679/250000)⟩, ⟨67, true, (146243/1000000)⟩, ⟨37, true, (199853/500000)⟩, ⟨578, true, (33807/200000)⟩, ⟨478, true, (18179/125000)⟩, ⟨357, true, (159447/1000000)⟩, ⟨689, true, (439/3125)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 31, 35, 36, 39, 40, 41, 42, 43, 54, 55, 57, 60, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [2, 78, 70], ⟨25, true, (373821/1000000)⟩⟩, ⟨.polynomial 38, [21, 12, 65], ⟨13, true, (366949/1000000)⟩⟩, ⟨.polynomial 41, [3, 80, 17], ⟨45, true, (342397/1000000)⟩⟩, ⟨.polynomial 44, [14, 78, 10], ⟨18, true, (1971/5000)⟩⟩, ⟨.polynomial 45, [79, 23, 41], ⟨89, true, (396857/1000000)⟩⟩, ⟨.polynomial 49, [75, 14, 64], ⟨125, true, (92279/250000)⟩⟩, ⟨.polynomial 50, [76, 16, 62], ⟨259, true, (315333/1000000)⟩⟩, ⟨.polynomial 77, [22, 67, 66], ⟨145, true, (285669/1000000)⟩⟩]
def state36 : List Endpoint := [⟨145, true, (285669/1000000)⟩, ⟨259, true, (315333/1000000)⟩, ⟨125, true, (92279/250000)⟩, ⟨89, true, (396857/1000000)⟩, ⟨18, true, (1971/5000)⟩, ⟨45, true, (342397/1000000)⟩, ⟨13, true, (366949/1000000)⟩, ⟨25, true, (373821/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [67, 42, 8], ⟨158, true, (419437/1000000)⟩⟩, ⟨.polynomial 52, [7, 48], ⟨17, true, (36219/250000)⟩⟩, ⟨.polynomial 53, [32, 59], ⟨59, true, (71107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [66, 81, 89, 13, 8, 36], ⟨457, true, (100169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 15, 39, 32, 88, 26, 70], ⟨169, true, (4079/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [67, 49, 91, 46, 31, 61], ⟨78, false, (613459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 78, 25, 34, 91, 52, 5], ⟨568, true, (236169/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 79, 26, 35, 10, 31, 28], ⟨689, true, (145267/1000000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (145267/1000000)⟩, ⟨568, true, (236169/1000000)⟩, ⟨78, false, (613459/1000000)⟩, ⟨169, true, (4079/40000)⟩, ⟨457, true, (100169/1000000)⟩, ⟨59, true, (71107/500000)⟩, ⟨17, true, (36219/250000)⟩, ⟨158, true, (419437/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [55, 47, 48, 36, 44, 82, 51], ⟨468, true, (146589/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [68, 5, 95, 18, 93, 29, 75], ⟨179, true, (96213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [67, 75, 50, 96, 98, 21], ⟨357, true, (19933/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [68, 76, 51, 97, 17, 63, 83], ⟨137, false, (473847/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 77, 52, 98, 48, 81, 3], ⟨478, true, (146121/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 78, 53, 99, 98, 6], ⟨578, true, (169113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 7, 97, 49, 102, 40], ⟨36, true, (110759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [71, 8, 98, 50, 44, 19], ⟨16, true, (82113/500000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (82113/500000)⟩, ⟨36, true, (110759/1000000)⟩, ⟨578, true, (169113/1000000)⟩, ⟨478, true, (146121/1000000)⟩, ⟨137, false, (473847/1000000)⟩, ⟨357, true, (19933/125000)⟩, ⟨179, true, (96213/1000000)⟩, ⟨468, true, (146589/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [72, 9, 99, 51, 13, 19], ⟨69, true, (33107/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [73, 10, 100, 52, 79, 63], ⟨356, false, (51717/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [12, 56, 101, 58, 108, 52, 100], ⟨236, true, (32517/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [73, 91, 33, 0, 52, 95, 19], ⟨456, true, (191567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 92, 34, 1, 52, 57, 88], ⟨467, true, (28117/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 93, 35, 2, 39, 91, 11], ⟨679, true, (98757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 38, 36, 102, 104, 96, 47], ⟨368, true, (48419/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [74, 87, 93, 12, 95, 54, 18], ⟨167, true, (60683/500000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (60683/500000)⟩, ⟨368, true, (48419/500000)⟩, ⟨679, true, (98757/1000000)⟩, ⟨467, true, (28117/200000)⟩, ⟨456, true, (191567/1000000)⟩, ⟨236, true, (32517/250000)⟩, ⟨356, false, (51717/125000)⟩, ⟨69, true, (33107/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨167, true, (60683/500000)⟩, ⟨368, true, (48419/500000)⟩, ⟨679, true, (98757/1000000)⟩, ⟨467, true, (28117/200000)⟩, ⟨456, true, (191567/1000000)⟩, ⟨236, true, (32517/250000)⟩, ⟨356, false, (51717/125000)⟩, ⟨69, true, (33107/200000)⟩, ⟨16, true, (82113/500000)⟩, ⟨36, true, (110759/1000000)⟩, ⟨578, true, (169113/1000000)⟩, ⟨478, true, (146121/1000000)⟩, ⟨137, false, (473847/1000000)⟩, ⟨357, true, (19933/125000)⟩, ⟨179, true, (96213/1000000)⟩, ⟨468, true, (146589/1000000)⟩, ⟨689, true, (145267/1000000)⟩, ⟨568, true, (236169/1000000)⟩, ⟨457, true, (100169/1000000)⟩, ⟨59, true, (71107/500000)⟩, ⟨17, true, (36219/250000)⟩, ⟨259, true, (315333/1000000)⟩, ⟨125, true, (92279/250000)⟩, ⟨25, true, (373821/1000000)⟩, ⟨178, true, (78701/500000)⟩, ⟨47, true, (4679/31250)⟩, ⟨356, true, (183097/1000000)⟩, ⟨346, true, (25737/200000)⟩, ⟨269, true, (14019/125000)⟩, ⟨168, true, (138009/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨56, true, (332243/1000000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 25, 26, 31, 32, 33, 35, 36, 37, 39, 50, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 53, 54, 18, 73, 31, 8], ⟨67, true, (73967/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [37, 54, 55, 19, 28, 27, 59], ⟨367, true, (114869/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 55, 56, 20, 17, 19, 31], ⟨678, true, (156567/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [38, 3, 54, 56, 65, 64, 30], ⟨347, true, (43437/250000)⟩⟩, ⟨.polynomial 56, [13, 12, 62], ⟨13, true, (73597/200000)⟩⟩, ⟨.polynomial 78, [30, 77, 23], ⟨45, true, (342897/1000000)⟩⟩, ⟨.polynomial 57, [79, 75, 21], ⟨48, true, (332589/1000000)⟩⟩, ⟨.polynomial 58, [79, 6, 58], ⟨56, true, (166967/500000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (166967/500000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨45, true, (342897/1000000)⟩, ⟨13, true, (73597/200000)⟩, ⟨347, true, (43437/250000)⟩, ⟨678, true, (156567/1000000)⟩, ⟨367, true, (114869/1000000)⟩, ⟨67, true, (73967/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [50, 0, 25], ⟨68, false, (3829/12500)⟩⟩, ⟨.polynomial 59, [51, 1, 78], ⟨568, false, (449489/1000000)⟩⟩, ⟨.polynomial 60, [18, 79, 39], ⟨18, true, (79047/200000)⟩⟩, ⟨.polynomial 61, [80, 18, 27], ⟨89, true, (201901/500000)⟩⟩, ⟨.polynomial 83, [17, 77, 38], ⟨235, true, (81233/200000)⟩⟩, ⟨.polynomial 62, [18, 76, 11], ⟨237, true, (337937/1000000)⟩⟩, ⟨.polynomial 63, [19, 42, 71], ⟨239, true, (16761/50000)⟩⟩, ⟨.polynomial 1, [81, 80, 19], ⟨245, true, (377567/1000000)⟩⟩]
def state41 : List Endpoint := [⟨245, true, (377567/1000000)⟩, ⟨239, true, (16761/50000)⟩, ⟨237, true, (337937/1000000)⟩, ⟨235, true, (81233/200000)⟩, ⟨89, true, (201901/500000)⟩, ⟨18, true, (79047/200000)⟩, ⟨568, false, (449489/1000000)⟩, ⟨68, false, (3829/12500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 64, [82, 79, 19], ⟨247, true, (65317/200000)⟩⟩, ⟨.polynomial 79, [30, 73, 67], ⟨359, true, (43183/125000)⟩⟩, ⟨.polynomial 65, [71, 69, 18], ⟨156, true, (153683/500000)⟩⟩, ⟨.polynomial 66, [72, 29, 43], ⟨158, true, (83903/200000)⟩⟩, ⟨.polynomial 67, [71, 70, 22], ⟨569, true, (284757/1000000)⟩⟩, ⟨.polynomial 68, [97, 92, 44, 51, 69], ⟨28, true, (115459/1000000)⟩⟩, ⟨.polynomial 2, [96, 92, 17, 41, 68], ⟨15, true, (140473/1000000)⟩⟩, ⟨.polynomial 3, [97, 92, 53, 15, 65], ⟨36, true, (27737/250000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (27737/250000)⟩, ⟨15, true, (140473/1000000)⟩, ⟨28, true, (115459/1000000)⟩, ⟨569, true, (284757/1000000)⟩, ⟨158, true, (83903/200000)⟩, ⟨156, true, (153683/500000)⟩, ⟨359, true, (43183/125000)⟩, ⟨247, true, (65317/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 80, [16, 12, 43, 93, 66], ⟨69, true, (168947/1000000)⟩⟩, ⟨.polynomial 69, [84, 26, 57, 83, 31], ⟨138, true, (130867/1000000)⟩⟩, ⟨.polynomial 81, [58, 83, 8, 27, 32], ⟨389, true, (102931/1000000)⟩⟩, ⟨.polynomial 70, [21, 91, 99, 11, 76], ⟨457, true, (25079/250000)⟩⟩, ⟨.polynomial 71, [23, 82, 48, 89, 40], ⟨14, true, (107213/500000)⟩⟩, ⟨.polynomial 15, [24, 81, 99, 88, 73], ⟨139, true, (58721/500000)⟩⟩, ⟨.polynomial 72, [19, 82, 100, 10, 74], ⟨189, true, (7181/62500)⟩⟩, ⟨.polynomial 73, [92, 45, 1, 85, 43], ⟨149, true, (117487/1000000)⟩⟩]
def state43 : List Endpoint := [⟨149, true, (117487/1000000)⟩, ⟨189, true, (7181/62500)⟩, ⟨139, true, (58721/500000)⟩, ⟨14, true, (107213/500000)⟩, ⟨457, true, (25079/250000)⟩, ⟨389, true, (102931/1000000)⟩, ⟨138, true, (130867/1000000)⟩, ⟨69, true, (168947/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [24, 61, 101, 13, 22], ⟨16, true, (41531/250000)⟩⟩, ⟨.polynomial 18, [19, 52, 89, 56, 18, 105, 81], ⟨279, true, (130137/1000000)⟩⟩, ⟨.polynomial 19, [101, 106, 88, 57, 17, 11, 79], ⟨127, true, (184099/1000000)⟩⟩, ⟨.polynomial 20, [96, 27, 93, 29, 62, 12, 83], ⟨146, true, (117169/500000)⟩⟩, ⟨.polynomial 22, [94, 107, 37, 13, 10, 28, 84], ⟨168, true, (139093/1000000)⟩⟩, ⟨.polynomial 82, [59, 106, 18, 15, 102, 26, 79], ⟨126, true, (121599/1000000)⟩⟩, ⟨.polynomial 76, [103, 26, 17, 16, 59, 107, 80], ⟨269, true, (113823/1000000)⟩⟩, ⟨.polynomial 23, [100, 108, 3, 69, 97, 32, 80], ⟨346, true, (129019/1000000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (129019/1000000)⟩, ⟨269, true, (113823/1000000)⟩, ⟨126, true, (121599/1000000)⟩, ⟨168, true, (139093/1000000)⟩, ⟨146, true, (117169/500000)⟩, ⟨127, true, (184099/1000000)⟩, ⟨279, true, (130137/1000000)⟩, ⟨16, true, (41531/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨346, true, (129019/1000000)⟩, ⟨269, true, (113823/1000000)⟩, ⟨126, true, (121599/1000000)⟩, ⟨168, true, (139093/1000000)⟩, ⟨146, true, (117169/500000)⟩, ⟨127, true, (184099/1000000)⟩, ⟨279, true, (130137/1000000)⟩, ⟨16, true, (41531/250000)⟩, ⟨149, true, (117487/1000000)⟩, ⟨189, true, (7181/62500)⟩, ⟨139, true, (58721/500000)⟩, ⟨14, true, (107213/500000)⟩, ⟨457, true, (25079/250000)⟩, ⟨389, true, (102931/1000000)⟩, ⟨138, true, (130867/1000000)⟩, ⟨69, true, (168947/1000000)⟩, ⟨36, true, (27737/250000)⟩, ⟨15, true, (140473/1000000)⟩, ⟨569, true, (284757/1000000)⟩, ⟨156, true, (153683/500000)⟩, ⟨247, true, (65317/200000)⟩, ⟨245, true, (377567/1000000)⟩, ⟨237, true, (337937/1000000)⟩, ⟨235, true, (81233/200000)⟩, ⟨18, true, (79047/200000)⟩, ⟨68, false, (3829/12500)⟩, ⟨56, true, (166967/500000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨347, true, (43437/250000)⟩, ⟨678, true, (156567/1000000)⟩, ⟨367, true, (114869/1000000)⟩, ⟨67, true, (73967/500000)⟩, ⟨368, true, (48419/500000)⟩, ⟨578, true, (169113/1000000)⟩, ⟨478, true, (146121/1000000)⟩, ⟨689, true, (145267/1000000)⟩, ⟨568, true, (236169/1000000)⟩, ⟨17, true, (36219/250000)⟩, ⟨25, true, (373821/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 26, 27, 29, 31, 32, 33, 36, 37, 38, 39, 41, 50, 51, 56, 57, 60, 63, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 24, [67, 77, 19, 39, 66, 79, 49], ⟨356, true, (22891/125000)⟩⟩, ⟨.polynomial 29, [39, 63, 73, 12, 81, 76, 45], ⟨27, true, (188997/1000000)⟩⟩, ⟨.polynomial 31, [19, 36, 26, 14, 81, 64, 44], ⟨47, true, (30251/200000)⟩⟩, ⟨.polynomial 32, [66, 40, 82, 65, 30, 64, 56], ⟨178, true, (157893/1000000)⟩⟩, ⟨.polynomial 84, [88, 40, 27, 81, 42, 36, 60], ⟨268, true, (109517/1000000)⟩⟩, ⟨.polynomial 35, [3, 85, 77], ⟨25, true, (374997/1000000)⟩⟩, ⟨.polynomial 38, [22, 13, 72], ⟨13, true, (46259/125000)⟩⟩, ⟨.polynomial 41, [4, 87, 19], ⟨45, true, (344571/1000000)⟩⟩]
def state45 : List Endpoint := [⟨45, true, (344571/1000000)⟩, ⟨13, true, (46259/125000)⟩, ⟨25, true, (374997/1000000)⟩, ⟨268, true, (109517/1000000)⟩, ⟨178, true, (157893/1000000)⟩, ⟨47, true, (30251/200000)⟩, ⟨27, true, (188997/1000000)⟩, ⟨356, true, (22891/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [15, 85, 11], ⟨18, true, (398217/1000000)⟩⟩, ⟨.polynomial 45, [86, 24, 44], ⟨89, true, (203607/500000)⟩⟩, ⟨.polynomial 49, [82, 15, 71], ⟨125, true, (370099/1000000)⟩⟩, ⟨.polynomial 50, [83, 17, 69], ⟨259, true, (316137/1000000)⟩⟩, ⟨.polynomial 77, [24, 74, 73], ⟨145, true, (71579/250000)⟩⟩, ⟨.polynomial 51, [74, 46, 9], ⟨158, true, (210003/500000)⟩⟩, ⟨.polynomial 52, [7, 55], ⟨17, true, (146109/1000000)⟩⟩, ⟨.polynomial 53, [33, 66], ⟨59, true, (142371/1000000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (142371/1000000)⟩, ⟨17, true, (146109/1000000)⟩, ⟨158, true, (210003/500000)⟩, ⟨145, true, (71579/250000)⟩, ⟨259, true, (316137/1000000)⟩, ⟨125, true, (370099/1000000)⟩, ⟨89, true, (203607/500000)⟩, ⟨18, true, (398217/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [73, 88, 96, 14, 8, 37], ⟨457, true, (100549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 16, 43, 33, 95, 27, 77], ⟨169, true, (102317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [73, 84, 25, 34, 97, 58, 4], ⟨568, true, (118179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 85, 26, 35, 9, 32, 28], ⟨689, true, (73927/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [61, 50, 51, 36, 47, 88, 54], ⟨468, true, (146973/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [74, 4, 101, 18, 99, 29, 81], ⟨179, true, (963/10000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [73, 81, 53, 102, 72, 47], ⟨78, false, (613431/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [74, 82, 54, 103, 105, 22], ⟨357, true, (15947/100000)⟩⟩]
def state47 : List Endpoint := [⟨357, true, (15947/100000)⟩, ⟨78, false, (613431/1000000)⟩, ⟨179, true, (963/10000)⟩, ⟨468, true, (146973/1000000)⟩, ⟨689, true, (73927/500000)⟩, ⟨568, true, (118179/500000)⟩, ⟨169, true, (102317/1000000)⟩, ⟨457, true, (100549/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [75, 83, 55, 104, 17, 70, 90], ⟨137, false, (473279/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [76, 84, 56, 105, 52, 88, 4], ⟨478, true, (36593/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [77, 85, 57, 106, 105, 7], ⟨578, true, (169147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [77, 8, 104, 53, 44, 18], ⟨16, true, (83317/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [78, 9, 105, 54, 12, 18], ⟨69, true, (170263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [79, 10, 106, 55, 85, 69], ⟨356, false, (25741/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 59, 107, 61, 114, 52, 106], ⟨236, true, (130133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [79, 97, 33, 0, 52, 101, 18], ⟨456, true, (191789/1000000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (191789/1000000)⟩, ⟨236, true, (130133/1000000)⟩, ⟨356, false, (25741/62500)⟩, ⟨69, true, (170263/1000000)⟩, ⟨16, true, (83317/500000)⟩, ⟨578, true, (169147/1000000)⟩, ⟨478, true, (36593/250000)⟩, ⟨137, false, (473279/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨456, true, (191789/1000000)⟩, ⟨236, true, (130133/1000000)⟩, ⟨356, false, (25741/62500)⟩, ⟨69, true, (170263/1000000)⟩, ⟨16, true, (83317/500000)⟩, ⟨578, true, (169147/1000000)⟩, ⟨478, true, (36593/250000)⟩, ⟨137, false, (473279/1000000)⟩, ⟨357, true, (15947/100000)⟩, ⟨179, true, (963/10000)⟩, ⟨468, true, (146973/1000000)⟩, ⟨689, true, (73927/500000)⟩, ⟨568, true, (118179/500000)⟩, ⟨169, true, (102317/1000000)⟩, ⟨457, true, (100549/1000000)⟩, ⟨59, true, (142371/1000000)⟩, ⟨17, true, (146109/1000000)⟩, ⟨259, true, (316137/1000000)⟩, ⟨125, true, (370099/1000000)⟩, ⟨18, true, (398217/1000000)⟩, ⟨25, true, (374997/1000000)⟩, ⟨268, true, (109517/1000000)⟩, ⟨178, true, (157893/1000000)⟩, ⟨47, true, (30251/200000)⟩, ⟨356, true, (22891/125000)⟩, ⟨346, true, (129019/1000000)⟩, ⟨269, true, (113823/1000000)⟩, ⟨126, true, (121599/1000000)⟩, ⟨168, true, (139093/1000000)⟩, ⟨146, true, (117169/500000)⟩, ⟨279, true, (130137/1000000)⟩, ⟨138, true, (130867/1000000)⟩, ⟨36, true, (27737/250000)⟩, ⟨156, true, (153683/500000)⟩, ⟨247, true, (65317/200000)⟩, ⟨56, true, (166967/500000)⟩, ⟨48, true, (332589/1000000)⟩, ⟨347, true, (43437/250000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 38, 46, 48, 51, 52, 58, 59, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [47, 65, 27, 1, 34, 37, 61], ⟨467, true, (140829/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 66, 28, 2, 31, 64, 10], ⟨679, true, (12361/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 31, 29, 75, 77, 69, 33], ⟨368, true, (97019/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [47, 60, 66, 11, 68, 36, 16], ⟨167, true, (30367/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 64, 65, 18, 84, 39, 8], ⟨67, true, (148731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 65, 66, 19, 41, 83, 24], ⟨78, true, (203881/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 66, 67, 20, 31, 30, 71], ⟨367, true, (28733/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 67, 68, 21, 17, 19, 35], ⟨678, true, (78687/500000)⟩⟩]
def state49 : List Endpoint := [⟨678, true, (78687/500000)⟩, ⟨367, true, (28733/250000)⟩, ⟨78, true, (203881/500000)⟩, ⟨67, true, (148731/1000000)⟩, ⟨167, true, (30367/250000)⟩, ⟨368, true, (97019/1000000)⟩, ⟨679, true, (12361/125000)⟩, ⟨467, true, (140829/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [50, 4, 66, 68, 77, 76, 33], ⟨347, true, (43449/250000)⟩⟩, ⟨.polynomial 56, [41, 13, 74], ⟨13, true, (185291/500000)⟩⟩, ⟨.polynomial 78, [33, 89, 24], ⟨45, true, (86201/250000)⟩⟩, ⟨.polynomial 57, [91, 87, 21], ⟨48, true, (332973/1000000)⟩⟩, ⟨.polynomial 58, [91, 7, 70], ⟨56, true, (334731/1000000)⟩⟩, ⟨.polynomial 59, [62, 0, 25], ⟨68, false, (152667/500000)⟩⟩, ⟨.polynomial 59, [63, 1, 90], ⟨568, false, (112173/250000)⟩⟩, ⟨.polynomial 85, [64, 94, 9], ⟨578, false, (375661/1000000)⟩⟩]
def state50 : List Endpoint := [⟨578, false, (375661/1000000)⟩, ⟨568, false, (112173/250000)⟩, ⟨68, false, (152667/500000)⟩, ⟨56, true, (334731/1000000)⟩, ⟨48, true, (332973/1000000)⟩, ⟨45, true, (86201/250000)⟩, ⟨13, true, (185291/500000)⟩, ⟨347, true, (43449/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 60, [20, 92, 44], ⟨18, true, (398727/1000000)⟩⟩, ⟨.polynomial 61, [93, 20, 28], ⟨89, true, (411117/1000000)⟩⟩, ⟨.polynomial 83, [19, 90, 42], ⟨235, true, (406261/1000000)⟩⟩, ⟨.polynomial 62, [20, 89, 12], ⟨237, true, (67613/200000)⟩⟩, ⟨.polynomial 63, [21, 46, 84], ⟨239, true, (84239/250000)⟩⟩, ⟨.polynomial 1, [94, 93, 21], ⟨245, true, (377789/1000000)⟩⟩, ⟨.polynomial 64, [95, 92, 21], ⟨247, true, (326829/1000000)⟩⟩, ⟨.polynomial 86, [93, 44, 15], ⟨278, true, (359891/1000000)⟩⟩]
def state51 : List Endpoint := [⟨278, true, (359891/1000000)⟩, ⟨247, true, (326829/1000000)⟩, ⟨245, true, (377789/1000000)⟩, ⟨239, true, (84239/250000)⟩, ⟨237, true, (67613/200000)⟩, ⟨235, true, (406261/1000000)⟩, ⟨89, true, (411117/1000000)⟩, ⟨18, true, (398727/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 79, [32, 87, 81], ⟨359, true, (34547/100000)⟩⟩, ⟨.polynomial 65, [85, 83, 21], ⟨156, true, (76867/250000)⟩⟩, ⟨.polynomial 66, [86, 31, 48], ⟨158, true, (10501/25000)⟩⟩, ⟨.polynomial 67, [85, 84, 25], ⟨569, true, (35611/125000)⟩⟩, ⟨.polynomial 68, [111, 106, 48, 66, 83], ⟨28, true, (115591/1000000)⟩⟩, ⟨.polynomial 2, [110, 106, 19, 44, 82], ⟨15, true, (140987/1000000)⟩⟩, ⟨.polynomial 3, [111, 106, 68, 17, 79], ⟨36, true, (111037/1000000)⟩⟩, ⟨.polynomial 80, [18, 13, 46, 107, 80], ⟨69, true, (43031/250000)⟩⟩]
def state52 : List Endpoint := [⟨69, true, (43031/250000)⟩, ⟨36, true, (111037/1000000)⟩, ⟨15, true, (140987/1000000)⟩, ⟨28, true, (115591/1000000)⟩, ⟨569, true, (35611/125000)⟩, ⟨158, true, (10501/25000)⟩, ⟨156, true, (76867/250000)⟩, ⟨359, true, (34547/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 69, [98, 29, 71, 97, 34], ⟨138, true, (131669/1000000)⟩⟩, ⟨.polynomial 81, [72, 97, 8, 30, 35], ⟨389, true, (51777/500000)⟩⟩, ⟨.polynomial 70, [23, 105, 113, 12, 90], ⟨457, true, (25153/250000)⟩⟩, ⟨.polynomial 15, [25, 94, 112, 101, 86], ⟨139, true, (7363/62500)⟩⟩, ⟨.polynomial 72, [19, 95, 113, 9, 87], ⟨189, true, (57731/500000)⟩⟩, ⟨.polynomial 73, [105, 46, 1, 98, 44], ⟨149, true, (58893/500000)⟩⟩, ⟨.polynomial 74, [25, 66, 114, 12, 23], ⟨16, true, (83747/500000)⟩⟩, ⟨.polynomial 87, [118, 15, 33, 110, 23], ⟨27, true, (95021/500000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (95021/500000)⟩, ⟨16, true, (83747/500000)⟩, ⟨149, true, (58893/500000)⟩, ⟨189, true, (57731/500000)⟩, ⟨139, true, (7363/62500)⟩, ⟨457, true, (25153/250000)⟩, ⟨389, true, (51777/500000)⟩, ⟨138, true, (131669/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨27, true, (95021/500000)⟩, ⟨16, true, (83747/500000)⟩, ⟨149, true, (58893/500000)⟩, ⟨189, true, (57731/500000)⟩, ⟨139, true, (7363/62500)⟩, ⟨457, true, (25153/250000)⟩, ⟨389, true, (51777/500000)⟩, ⟨138, true, (131669/1000000)⟩, ⟨69, true, (43031/250000)⟩, ⟨36, true, (111037/1000000)⟩, ⟨15, true, (140987/1000000)⟩, ⟨28, true, (115591/1000000)⟩, ⟨569, true, (35611/125000)⟩, ⟨156, true, (76867/250000)⟩, ⟨247, true, (326829/1000000)⟩, ⟨245, true, (377789/1000000)⟩, ⟨239, true, (84239/250000)⟩, ⟨237, true, (67613/200000)⟩, ⟨235, true, (406261/1000000)⟩, ⟨89, true, (411117/1000000)⟩, ⟨18, true, (398727/1000000)⟩, ⟨68, false, (152667/500000)⟩, ⟨56, true, (334731/1000000)⟩, ⟨48, true, (332973/1000000)⟩, ⟨45, true, (86201/250000)⟩, ⟨347, true, (43449/250000)⟩, ⟨678, true, (78687/500000)⟩, ⟨367, true, (28733/250000)⟩, ⟨67, true, (148731/1000000)⟩, ⟨368, true, (97019/1000000)⟩, ⟨578, true, (169147/1000000)⟩, ⟨478, true, (36593/250000)⟩, ⟨689, true, (73927/500000)⟩, ⟨568, true, (118179/500000)⟩, ⟨59, true, (142371/1000000)⟩, ⟨17, true, (146109/1000000)⟩, ⟨259, true, (316137/1000000)⟩, ⟨125, true, (370099/1000000)⟩, ⟨25, true, (374997/1000000)⟩, ⟨346, true, (129019/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 31, 32, 33, 35, 37, 45, 46, 51, 52, 55, 56, 57, 58, 60, 65, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 18, [17, 34, 65, 38, 16, 81, 57], ⟨279, true, (130527/1000000)⟩⟩, ⟨.polynomial 19, [77, 82, 64, 39, 15, 11, 55], ⟨127, true, (184551/1000000)⟩⟩, ⟨.polynomial 20, [72, 24, 69, 26, 41, 12, 59], ⟨146, true, (235093/1000000)⟩⟩, ⟨.polynomial 22, [70, 83, 32, 13, 10, 25, 60], ⟨168, true, (27921/200000)⟩⟩, ⟨.polynomial 82, [41, 82, 17, 15, 78, 24, 55], ⟨126, true, (61067/500000)⟩⟩, ⟨.polynomial 76, [79, 24, 17, 16, 41, 83, 56], ⟨269, true, (22949/200000)⟩⟩, ⟨.polynomial 23, [76, 84, 3, 46, 73, 29, 56], ⟨346, true, (32291/250000)⟩⟩, ⟨.polynomial 24, [75, 85, 20, 47, 74, 87, 57], ⟨356, true, (183141/1000000)⟩⟩]
def state54 : List Endpoint := [⟨356, true, (183141/1000000)⟩, ⟨346, true, (32291/250000)⟩, ⟨269, true, (22949/200000)⟩, ⟨126, true, (61067/500000)⟩, ⟨168, true, (27921/200000)⟩, ⟨146, true, (235093/1000000)⟩, ⟨127, true, (184551/1000000)⟩, ⟨279, true, (130527/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 31, [18, 39, 28, 13, 88, 71, 51], ⟨47, true, (151957/1000000)⟩⟩, ⟨.polynomial 32, [73, 44, 89, 72, 32, 71, 63], ⟨178, true, (158111/1000000)⟩⟩, ⟨.polynomial 84, [95, 43, 28, 88, 48, 39, 67], ⟨268, true, (21951/200000)⟩⟩, ⟨.polynomial 35, [11, 92, 84], ⟨25, true, (188021/500000)⟩⟩, ⟨.polynomial 38, [21, 13, 79], ⟨13, true, (371531/1000000)⟩⟩, ⟨.polynomial 41, [4, 94, 18], ⟨45, true, (345569/1000000)⟩⟩, ⟨.polynomial 44, [15, 92, 10], ⟨18, true, (400099/1000000)⟩⟩, ⟨.polynomial 45, [93, 23, 47], ⟨89, true, (206489/500000)⟩⟩]
def state55 : List Endpoint := [⟨89, true, (206489/500000)⟩, ⟨18, true, (400099/1000000)⟩, ⟨45, true, (345569/1000000)⟩, ⟨13, true, (371531/1000000)⟩, ⟨25, true, (188021/500000)⟩, ⟨268, true, (21951/200000)⟩, ⟨178, true, (158111/1000000)⟩, ⟨47, true, (151957/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 49, [89, 14, 78], ⟨125, true, (370551/1000000)⟩⟩, ⟨.polynomial 50, [90, 16, 76], ⟨259, true, (316527/1000000)⟩⟩, ⟨.polynomial 77, [23, 81, 80], ⟨145, true, (71653/250000)⟩⟩, ⟨.polynomial 51, [81, 49, 9], ⟨158, true, (210129/500000)⟩⟩, ⟨.polynomial 52, [7, 62], ⟨17, true, (29337/200000)⟩⟩, ⟨.polynomial 53, [33, 73], ⟨59, true, (142437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [80, 95, 103, 22, 8, 37], ⟨457, true, (100719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 15, 45, 32, 102, 27, 84], ⟨169, true, (102479/1000000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (102479/1000000)⟩, ⟨457, true, (100719/1000000)⟩, ⟨59, true, (142437/1000000)⟩, ⟨17, true, (29337/200000)⟩, ⟨158, true, (210129/500000)⟩, ⟨145, true, (71653/250000)⟩, ⟨259, true, (316527/1000000)⟩, ⟨125, true, (370551/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [80, 91, 25, 33, 104, 65, 4], ⟨568, true, (236443/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 92, 26, 34, 9, 31, 28], ⟨689, true, (74597/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [68, 53, 54, 35, 49, 95, 57], ⟨468, true, (147121/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [81, 4, 108, 18, 106, 29, 88], ⟨179, true, (4817/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [80, 88, 56, 109, 79, 49], ⟨78, false, (153313/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [81, 89, 57, 110, 112, 21], ⟨357, true, (9967/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [82, 90, 58, 111, 17, 77, 97], ⟨137, false, (473013/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [83, 91, 59, 112, 54, 95, 4], ⟨478, true, (146469/1000000)⟩⟩]
def state57 : List Endpoint := [⟨478, true, (146469/1000000)⟩, ⟨137, false, (473013/1000000)⟩, ⟨357, true, (9967/62500)⟩, ⟨78, false, (153313/250000)⟩, ⟨179, true, (4817/50000)⟩, ⟨468, true, (147121/1000000)⟩, ⟨689, true, (74597/500000)⟩, ⟨568, true, (236443/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨478, true, (146469/1000000)⟩, ⟨137, false, (473013/1000000)⟩, ⟨357, true, (9967/62500)⟩, ⟨78, false, (153313/250000)⟩, ⟨179, true, (4817/50000)⟩, ⟨468, true, (147121/1000000)⟩, ⟨689, true, (74597/500000)⟩, ⟨568, true, (236443/1000000)⟩, ⟨169, true, (102479/1000000)⟩, ⟨457, true, (100719/1000000)⟩, ⟨59, true, (142437/1000000)⟩, ⟨17, true, (29337/200000)⟩, ⟨145, true, (71653/250000)⟩, ⟨259, true, (316527/1000000)⟩, ⟨125, true, (370551/1000000)⟩, ⟨89, true, (206489/500000)⟩, ⟨18, true, (400099/1000000)⟩, ⟨25, true, (188021/500000)⟩, ⟨268, true, (21951/200000)⟩, ⟨178, true, (158111/1000000)⟩, ⟨47, true, (151957/1000000)⟩, ⟨356, true, (183141/1000000)⟩, ⟨346, true, (32291/250000)⟩, ⟨269, true, (22949/200000)⟩, ⟨126, true, (61067/500000)⟩, ⟨168, true, (27921/200000)⟩, ⟨146, true, (235093/1000000)⟩, ⟨279, true, (130527/1000000)⟩, ⟨138, true, (131669/1000000)⟩, ⟨36, true, (111037/1000000)⟩, ⟨15, true, (140987/1000000)⟩, ⟨156, true, (76867/250000)⟩, ⟨247, true, (326829/1000000)⟩, ⟨245, true, (377789/1000000)⟩, ⟨237, true, (67613/200000)⟩, ⟨56, true, (334731/1000000)⟩, ⟨48, true, (332973/1000000)⟩, ⟨347, true, (43449/250000)⟩, ⟨678, true, (78687/500000)⟩, ⟨67, true, (148731/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨156, false, (10100380259/15625000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 39, 41, 42, 45, 46, 47, 49, 54, 55, 57, 58, 60, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [52, 60, 39, 81, 80, 7], ⟨578, true, (169163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [52, 8, 79, 36, 31, 17], ⟨16, true, (167769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [53, 9, 80, 37, 12, 17], ⟨69, true, (86421/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [54, 10, 81, 38, 60, 44], ⟨356, false, (41097/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 42, 82, 43, 89, 38, 81], ⟨236, true, (32541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [54, 72, 29, 0, 38, 76, 17], ⟨456, true, (95943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [55, 73, 30, 1, 38, 43, 69], ⟨467, true, (70469/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 74, 31, 2, 34, 72, 11], ⟨679, true, (98951/1000000)⟩⟩]
def state58 : List Endpoint := [⟨679, true, (98951/1000000)⟩, ⟨467, true, (70469/500000)⟩, ⟨456, true, (95943/500000)⟩, ⟨236, true, (32541/250000)⟩, ⟨356, false, (41097/100000)⟩, ⟨69, true, (86421/500000)⟩, ⟨16, true, (167769/1000000)⟩, ⟨578, true, (169163/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [56, 34, 32, 83, 85, 77, 36], ⟨368, true, (19421/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [55, 68, 74, 11, 76, 40, 17], ⟨167, true, (24303/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 72, 73, 19, 92, 45, 8], ⟨67, true, (149107/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [56, 73, 74, 20, 47, 91, 27], ⟨78, true, (204191/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 74, 75, 21, 34, 33, 79], ⟨367, true, (1437/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 75, 76, 22, 18, 20, 38], ⟨678, true, (39437/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [58, 4, 74, 76, 85, 84, 36], ⟨347, true, (173817/1000000)⟩⟩, ⟨.polynomial 56, [44, 13, 82], ⟨13, true, (185903/500000)⟩⟩]
def state59 : List Endpoint := [⟨13, true, (185903/500000)⟩, ⟨347, true, (173817/1000000)⟩, ⟨678, true, (39437/250000)⟩, ⟨367, true, (1437/12500)⟩, ⟨78, true, (204191/500000)⟩, ⟨67, true, (149107/1000000)⟩, ⟨167, true, (24303/200000)⟩, ⟨368, true, (19421/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 78, [36, 97, 25], ⟨45, true, (86419/250000)⟩⟩, ⟨.polynomial 57, [99, 95, 22], ⟨48, true, (333121/1000000)⟩⟩, ⟨.polynomial 58, [99, 7, 78], ⟨56, true, (335107/1000000)⟩⟩, ⟨.polynomial 59, [70, 0, 26], ⟨68, false, (304873/1000000)⟩⟩, ⟨.polynomial 59, [71, 1, 98], ⟨568, false, (112079/250000)⟩⟩, ⟨.polynomial 85, [72, 102, 9], ⟨578, false, (375041/1000000)⟩⟩, ⟨.polynomial 60, [20, 100, 47], ⟨18, true, (200187/500000)⟩⟩, ⟨.polynomial 61, [101, 20, 29], ⟨89, true, (103759/250000)⟩⟩]
def state60 : List Endpoint := [⟨89, true, (103759/250000)⟩, ⟨18, true, (200187/500000)⟩, ⟨578, false, (375041/1000000)⟩, ⟨568, false, (112079/250000)⟩, ⟨68, false, (304873/1000000)⟩, ⟨56, true, (335107/1000000)⟩, ⟨48, true, (333121/1000000)⟩, ⟨45, true, (86419/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 83, [19, 98, 45], ⟨235, true, (81261/200000)⟩⟩, ⟨.polynomial 62, [20, 97, 12], ⟨237, true, (84531/250000)⟩⟩, ⟨.polynomial 63, [21, 49, 92], ⟨239, true, (337909/1000000)⟩⟩, ⟨.polynomial 1, [102, 101, 21], ⟨245, true, (188943/500000)⟩⟩, ⟨.polynomial 64, [103, 100, 21], ⟨247, true, (163469/500000)⟩⟩, ⟨.polynomial 86, [101, 47, 15], ⟨278, true, (360503/1000000)⟩⟩, ⟨.polynomial 79, [32, 95, 89], ⟨359, true, (5398/15625)⟩⟩, ⟨.polynomial 65, [93, 91, 21], ⟨156, true, (61503/200000)⟩⟩]
def state61 : List Endpoint := [⟨156, true, (61503/200000)⟩, ⟨359, true, (5398/15625)⟩, ⟨278, true, (360503/1000000)⟩, ⟨247, true, (163469/500000)⟩, ⟨245, true, (188943/500000)⟩, ⟨239, true, (337909/1000000)⟩, ⟨237, true, (84531/250000)⟩, ⟨235, true, (81261/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨156, true, (61503/200000)⟩, ⟨359, true, (5398/15625)⟩, ⟨278, true, (360503/1000000)⟩, ⟨247, true, (163469/500000)⟩, ⟨245, true, (188943/500000)⟩, ⟨239, true, (337909/1000000)⟩, ⟨237, true, (84531/250000)⟩, ⟨235, true, (81261/200000)⟩, ⟨89, true, (103759/250000)⟩, ⟨18, true, (200187/500000)⟩, ⟨578, false, (375041/1000000)⟩, ⟨568, false, (112079/250000)⟩, ⟨68, false, (304873/1000000)⟩, ⟨56, true, (335107/1000000)⟩, ⟨48, true, (333121/1000000)⟩, ⟨45, true, (86419/250000)⟩, ⟨13, true, (185903/500000)⟩, ⟨347, true, (173817/1000000)⟩, ⟨678, true, (39437/250000)⟩, ⟨367, true, (1437/12500)⟩, ⟨78, true, (204191/500000)⟩, ⟨67, true, (149107/1000000)⟩, ⟨368, true, (19421/200000)⟩, ⟨679, true, (98951/1000000)⟩, ⟨356, false, (41097/100000)⟩, ⟨578, true, (169163/1000000)⟩, ⟨478, true, (146469/1000000)⟩, ⟨137, false, (473013/1000000)⟩, ⟨179, true, (4817/50000)⟩, ⟨689, true, (74597/500000)⟩, ⟨568, true, (236443/1000000)⟩, ⟨59, true, (142437/1000000)⟩, ⟨17, true, (29337/200000)⟩, ⟨259, true, (316527/1000000)⟩, ⟨125, true, (370551/1000000)⟩, ⟨25, true, (188021/500000)⟩, ⟨178, true, (158111/1000000)⟩, ⟨346, true, (32291/250000)⟩, ⟨168, true, (27921/200000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 31, 32, 33, 36, 38, 39, 42, 43, 45, 46, 49, 51, 54, 57, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 66, [60, 25, 36], ⟨158, true, (210137/500000)⟩⟩, ⟨.polynomial 67, [59, 58, 24], ⟨569, true, (284951/1000000)⟩⟩, ⟨.polynomial 68, [85, 80, 37, 41, 57], ⟨28, true, (28927/250000)⟩⟩, ⟨.polynomial 2, [84, 80, 19, 34, 56], ⟨15, true, (70613/500000)⟩⟩, ⟨.polynomial 3, [85, 80, 43, 17, 53], ⟨36, true, (111079/1000000)⟩⟩, ⟨.polynomial 80, [18, 13, 36, 81, 54], ⟨69, true, (86903/500000)⟩⟩, ⟨.polynomial 69, [72, 28, 46, 71, 30], ⟨138, true, (2641/20000)⟩⟩, ⟨.polynomial 81, [47, 71, 8, 29, 31], ⟨389, true, (2077/20000)⟩⟩]
def state62 : List Endpoint := [⟨389, true, (2077/20000)⟩, ⟨138, true, (2641/20000)⟩, ⟨69, true, (86903/500000)⟩, ⟨36, true, (111079/1000000)⟩, ⟨15, true, (70613/500000)⟩, ⟨28, true, (28927/250000)⟩, ⟨569, true, (284951/1000000)⟩, ⟨158, true, (210137/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 70, [23, 79, 87, 12, 64], ⟨457, true, (100747/1000000)⟩⟩, ⟨.polynomial 15, [25, 68, 86, 75, 60], ⟨139, true, (117981/1000000)⟩⟩, ⟨.polynomial 72, [19, 69, 87, 9, 61], ⟨189, true, (7233/62500)⟩⟩, ⟨.polynomial 73, [79, 39, 1, 72, 38], ⟨149, true, (4717/40000)⟩⟩, ⟨.polynomial 74, [25, 50, 88, 12, 23], ⟨16, true, (168143/1000000)⟩⟩, ⟨.polynomial 87, [92, 15, 33, 84, 23], ⟨27, true, (95331/500000)⟩⟩, ⟨.polynomial 18, [20, 45, 77, 49, 19, 93, 69], ⟨279, true, (5231/40000)⟩⟩, ⟨.polynomial 19, [89, 94, 76, 50, 18, 11, 67], ⟨127, true, (184827/1000000)⟩⟩]
def state63 : List Endpoint := [⟨127, true, (184827/1000000)⟩, ⟨279, true, (5231/40000)⟩, ⟨27, true, (95331/500000)⟩, ⟨16, true, (168143/1000000)⟩, ⟨149, true, (4717/40000)⟩, ⟨189, true, (7233/62500)⟩, ⟨139, true, (117981/1000000)⟩, ⟨457, true, (100747/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 20, [84, 29, 81, 31, 53, 12, 71], ⟨146, true, (58861/250000)⟩⟩, ⟨.polynomial 22, [82, 95, 39, 13, 10, 30, 72], ⟨168, true, (139847/1000000)⟩⟩, ⟨.polynomial 82, [52, 94, 18, 15, 90, 27, 67], ⟨126, true, (30601/250000)⟩⟩, ⟨.polynomial 76, [91, 27, 17, 16, 52, 95, 68], ⟨269, true, (7203/62500)⟩⟩, ⟨.polynomial 23, [88, 96, 3, 59, 85, 34, 68], ⟨346, true, (32307/250000)⟩⟩, ⟨.polynomial 24, [87, 97, 21, 60, 86, 99, 69], ⟨356, true, (183147/1000000)⟩⟩, ⟨.polynomial 31, [18, 48, 31, 13, 100, 83, 64], ⟨47, true, (76141/500000)⟩⟩, ⟨.polynomial 32, [85, 55, 101, 84, 37, 83, 75], ⟨178, true, (2472/15625)⟩⟩]
def state64 : List Endpoint := [⟨178, true, (2472/15625)⟩, ⟨47, true, (76141/500000)⟩, ⟨356, true, (183147/1000000)⟩, ⟨346, true, (32307/250000)⟩, ⟨269, true, (7203/62500)⟩, ⟨126, true, (30601/250000)⟩, ⟨168, true, (139847/1000000)⟩, ⟨146, true, (58861/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 84, [107, 54, 31, 100, 59, 46, 79], ⟨268, true, (109921/1000000)⟩⟩, ⟨.polynomial 35, [11, 104, 96], ⟨25, true, (188331/500000)⟩⟩, ⟨.polynomial 38, [21, 13, 91], ⟨13, true, (186111/500000)⟩⟩, ⟨.polynomial 41, [4, 106, 18], ⟨45, true, (346029/1000000)⟩⟩, ⟨.polynomial 44, [15, 104, 10], ⟨18, true, (40099/100000)⟩⟩, ⟨.polynomial 45, [105, 23, 58], ⟨89, true, (52/125)⟩⟩, ⟨.polynomial 49, [101, 14, 90], ⟨125, true, (370827/1000000)⟩⟩, ⟨.polynomial 50, [102, 16, 88], ⟨259, true, (12671/40000)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (12671/40000)⟩, ⟨125, true, (370827/1000000)⟩, ⟨89, true, (52/125)⟩, ⟨18, true, (40099/100000)⟩, ⟨45, true, (346029/1000000)⟩, ⟨13, true, (186111/500000)⟩, ⟨25, true, (188331/500000)⟩, ⟨268, true, (109921/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 77, [23, 93, 92], ⟨145, true, (286747/1000000)⟩⟩, ⟨.polynomial 51, [93, 58, 9], ⟨158, true, (420371/1000000)⟩⟩, ⟨.polynomial 52, [7, 75], ⟨17, true, (73479/500000)⟩⟩, ⟨.polynomial 53, [33, 85], ⟨59, true, (35617/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [92, 107, 115, 22, 8, 40], ⟨457, true, (25199/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [92, 15, 50, 32, 114, 27, 96], ⟨169, true, (25639/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [92, 103, 25, 33, 116, 78, 4], ⟨568, true, (236483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [93, 104, 26, 34, 9, 31, 28], ⟨689, true, (14987/100000)⟩⟩]
def state66 : List Endpoint := [⟨689, true, (14987/100000)⟩, ⟨568, true, (236483/1000000)⟩, ⟨169, true, (25639/250000)⟩, ⟨457, true, (25199/250000)⟩, ⟨59, true, (35617/250000)⟩, ⟨17, true, (73479/500000)⟩, ⟨158, true, (420371/1000000)⟩, ⟨145, true, (286747/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨689, true, (14987/100000)⟩, ⟨568, true, (236483/1000000)⟩, ⟨169, true, (25639/250000)⟩, ⟨457, true, (25199/250000)⟩, ⟨59, true, (35617/250000)⟩, ⟨17, true, (73479/500000)⟩, ⟨145, true, (286747/1000000)⟩, ⟨259, true, (12671/40000)⟩, ⟨125, true, (370827/1000000)⟩, ⟨89, true, (52/125)⟩, ⟨18, true, (40099/100000)⟩, ⟨13, true, (186111/500000)⟩, ⟨25, true, (188331/500000)⟩, ⟨268, true, (109921/1000000)⟩, ⟨47, true, (76141/500000)⟩, ⟨356, true, (183147/1000000)⟩, ⟨346, true, (32307/250000)⟩, ⟨269, true, (7203/62500)⟩, ⟨126, true, (30601/250000)⟩, ⟨168, true, (139847/1000000)⟩, ⟨146, true, (58861/250000)⟩, ⟨279, true, (5231/40000)⟩, ⟨149, true, (4717/40000)⟩, ⟨138, true, (2641/20000)⟩, ⟨36, true, (111079/1000000)⟩, ⟨15, true, (70613/500000)⟩, ⟨156, true, (61503/200000)⟩, ⟨247, true, (163469/500000)⟩, ⟨245, true, (188943/500000)⟩, ⟨237, true, (84531/250000)⟩, ⟨68, false, (304873/1000000)⟩, ⟨56, true, (335107/1000000)⟩, ⟨48, true, (333121/1000000)⟩, ⟨347, true, (173817/1000000)⟩, ⟨678, true, (39437/250000)⟩, ⟨367, true, (1437/12500)⟩, ⟨67, true, (149107/1000000)⟩, ⟨478, true, (146469/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 28, 33, 35, 36, 40, 43, 44, 46, 52, 53, 54, 57, 58, 59, 61, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [40, 35, 36, 24, 32, 66, 37], ⟨468, true, (7359/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [52, 4, 79, 15, 77, 23, 59], ⟨179, true, (96359/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [51, 59, 38, 80, 50, 32], ⟨78, false, (38323/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [52, 60, 39, 81, 83, 18], ⟨357, true, (159473/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [53, 61, 40, 82, 15, 48, 68], ⟨137, false, (59111/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 62, 41, 83, 37, 66, 4], ⟨478, true, (73253/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [55, 63, 42, 84, 83, 7], ⟨578, true, (16917/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [55, 8, 82, 38, 32, 17], ⟨16, true, (168307/1000000)⟩⟩]
def state67 : List Endpoint := [⟨16, true, (168307/1000000)⟩, ⟨578, true, (16917/100000)⟩, ⟨478, true, (73253/500000)⟩, ⟨137, false, (59111/125000)⟩, ⟨357, true, (159473/1000000)⟩, ⟨78, false, (38323/62500)⟩, ⟨179, true, (96359/1000000)⟩, ⟨468, true, (7359/50000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [56, 9, 83, 39, 12, 17], ⟨69, true, (87089/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [57, 10, 84, 40, 63, 48], ⟨356, false, (51319/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 44, 85, 46, 92, 39, 84], ⟨236, true, (65089/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 75, 29, 0, 39, 79, 17], ⟨456, true, (19193/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 76, 30, 1, 39, 45, 72], ⟨467, true, (14099/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 77, 31, 2, 34, 75, 11], ⟨679, true, (9899/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 34, 32, 86, 88, 80, 37], ⟨368, true, (19429/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [58, 71, 77, 11, 79, 41, 17], ⟨167, true, (121537/1000000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (121537/1000000)⟩, ⟨368, true, (19429/200000)⟩, ⟨679, true, (9899/100000)⟩, ⟨467, true, (14099/100000)⟩, ⟨456, true, (19193/100000)⟩, ⟨236, true, (65089/500000)⟩, ⟨356, false, (51319/125000)⟩, ⟨69, true, (87089/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 75, 76, 19, 95, 47, 8], ⟨67, true, (29857/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 76, 77, 20, 49, 94, 27], ⟨78, true, (204327/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [60, 77, 78, 21, 34, 33, 82], ⟨367, true, (28743/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [61, 78, 79, 22, 18, 20, 38], ⟨678, true, (157923/1000000)⟩⟩, ⟨.polynomial 56, [44, 12, 84], ⟨13, true, (186193/500000)⟩⟩, ⟨.polynomial 78, [35, 99, 24], ⟨45, true, (173039/500000)⟩⟩, ⟨.polynomial 57, [101, 97, 21], ⟨48, true, (16659/50000)⟩⟩, ⟨.polynomial 58, [101, 6, 80], ⟨56, true, (67057/200000)⟩⟩]
def state69 : List Endpoint := [⟨56, true, (67057/200000)⟩, ⟨48, true, (16659/50000)⟩, ⟨45, true, (173039/500000)⟩, ⟨13, true, (186193/500000)⟩, ⟨678, true, (157923/1000000)⟩, ⟨367, true, (28743/250000)⟩, ⟨78, true, (204327/500000)⟩, ⟨67, true, (29857/200000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 59, [72, 0, 25], ⟨68, false, (60931/200000)⟩⟩, ⟨.polynomial 85, [73, 103, 7], ⟨578, false, (374769/1000000)⟩⟩, ⟨.polynomial 60, [18, 101, 45], ⟨18, true, (200577/500000)⟩⟩, ⟨.polynomial 61, [102, 18, 27], ⟨89, true, (52131/125000)⟩⟩, ⟨.polynomial 83, [17, 99, 43], ⟨235, true, (16253/40000)⟩⟩, ⟨.polynomial 62, [18, 98, 10], ⟨237, true, (6763/20000)⟩⟩, ⟨.polynomial 63, [19, 47, 93], ⟨239, true, (169213/500000)⟩⟩, ⟨.polynomial 1, [103, 102, 19], ⟨245, true, (37793/100000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (37793/100000)⟩, ⟨239, true, (169213/500000)⟩, ⟨237, true, (6763/20000)⟩, ⟨235, true, (16253/40000)⟩, ⟨89, true, (52131/125000)⟩, ⟨18, true, (200577/500000)⟩, ⟨578, false, (374769/1000000)⟩, ⟨68, false, (60931/200000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨245, true, (37793/100000)⟩, ⟨239, true, (169213/500000)⟩, ⟨237, true, (6763/20000)⟩, ⟨235, true, (16253/40000)⟩, ⟨89, true, (52131/125000)⟩, ⟨18, true, (200577/500000)⟩, ⟨578, false, (374769/1000000)⟩, ⟨68, false, (60931/200000)⟩, ⟨56, true, (67057/200000)⟩, ⟨48, true, (16659/50000)⟩, ⟨45, true, (173039/500000)⟩, ⟨13, true, (186193/500000)⟩, ⟨678, true, (157923/1000000)⟩, ⟨367, true, (28743/250000)⟩, ⟨78, true, (204327/500000)⟩, ⟨67, true, (29857/200000)⟩, ⟨167, true, (121537/1000000)⟩, ⟨368, true, (19429/200000)⟩, ⟨679, true, (9899/100000)⟩, ⟨467, true, (14099/100000)⟩, ⟨356, false, (51319/125000)⟩, ⟨578, true, (16917/100000)⟩, ⟨478, true, (73253/500000)⟩, ⟨137, false, (59111/125000)⟩, ⟨179, true, (96359/1000000)⟩, ⟨568, true, (236483/1000000)⟩, ⟨59, true, (35617/250000)⟩, ⟨17, true, (73479/500000)⟩, ⟨259, true, (12671/40000)⟩, ⟨125, true, (370827/1000000)⟩, ⟨25, true, (188331/500000)⟩, ⟨268, true, (109921/1000000)⟩, ⟨346, true, (32307/250000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (498784113301/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 25, 26, 27, 30, 33, 36, 37, 39, 40, 44, 45, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 64, [67, 64, 19], ⟨247, true, (32699/100000)⟩⟩, ⟨.polynomial 86, [65, 32, 13], ⟨278, true, (90211/250000)⟩⟩, ⟨.polynomial 65, [56, 54, 18], ⟨156, true, (307537/1000000)⟩⟩, ⟨.polynomial 67, [55, 54, 21], ⟨569, true, (28499/100000)⟩⟩, ⟨.polynomial 68, [81, 76, 34, 37, 53], ⟨28, true, (115777/1000000)⟩⟩, ⟨.polynomial 2, [80, 76, 16, 31, 52], ⟨15, true, (141339/1000000)⟩⟩, ⟨.polynomial 3, [81, 76, 39, 14, 49], ⟨36, true, (111099/1000000)⟩⟩, ⟨.polynomial 88, [1, 77, 15, 12, 50], ⟨16, true, (168463/1000000)⟩⟩]
def state71 : List Endpoint := [⟨16, true, (168463/1000000)⟩, ⟨36, true, (111099/1000000)⟩, ⟨15, true, (141339/1000000)⟩, ⟨28, true, (115777/1000000)⟩, ⟨569, true, (28499/100000)⟩, ⟨156, true, (307537/1000000)⟩, ⟨278, true, (90211/250000)⟩, ⟨247, true, (32699/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 69, [68, 25, 42, 67, 28], ⟨138, true, (13223/100000)⟩⟩, ⟨.polynomial 70, [19, 74, 82, 9, 59], ⟨457, true, (100809/1000000)⟩⟩, ⟨.polynomial 15, [21, 63, 81, 70, 55], ⟨139, true, (118063/1000000)⟩⟩, ⟨.polynomial 73, [73, 35, 0, 66, 34], ⟨149, true, (117991/1000000)⟩⟩, ⟨.polynomial 87, [85, 10, 26, 77, 18], ⟨27, true, (190953/1000000)⟩⟩, ⟨.polynomial 18, [15, 39, 70, 43, 14, 86, 62], ⟨279, true, (130911/1000000)⟩⟩, ⟨.polynomial 19, [82, 87, 69, 44, 13, 8, 60], ⟨127, true, (7399/40000)⟩⟩, ⟨.polynomial 20, [77, 23, 74, 25, 47, 9, 64], ⟨146, true, (29451/125000)⟩⟩]
def state72 : List Endpoint := [⟨146, true, (29451/125000)⟩, ⟨127, true, (7399/40000)⟩, ⟨279, true, (130911/1000000)⟩, ⟨27, true, (190953/1000000)⟩, ⟨149, true, (117991/1000000)⟩, ⟨139, true, (118063/1000000)⟩, ⟨457, true, (100809/1000000)⟩, ⟨138, true, (13223/100000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 22, [75, 88, 33, 10, 7, 24, 65], ⟨168, true, (69981/500000)⟩⟩, ⟨.polynomial 82, [46, 87, 14, 12, 83, 22, 60], ⟨126, true, (122543/1000000)⟩⟩, ⟨.polynomial 76, [84, 22, 14, 13, 46, 88, 61], ⟨269, true, (28879/250000)⟩⟩, ⟨.polynomial 23, [81, 89, 3, 52, 78, 28, 61], ⟨346, true, (129257/1000000)⟩⟩, ⟨.polynomial 24, [80, 90, 17, 53, 79, 92, 62], ⟨356, true, (3663/20000)⟩⟩, ⟨.polynomial 31, [15, 43, 26, 11, 93, 76, 57], ⟨47, true, (76217/500000)⟩⟩, ⟨.polynomial 32, [78, 49, 94, 77, 31, 76, 68], ⟨178, true, (158253/1000000)⟩⟩, ⟨.polynomial 84, [100, 48, 26, 93, 53, 40, 72], ⟨268, true, (110013/1000000)⟩⟩]
def state73 : List Endpoint := [⟨268, true, (110013/1000000)⟩, ⟨178, true, (158253/1000000)⟩, ⟨47, true, (76217/500000)⟩, ⟨356, true, (3663/20000)⟩, ⟨346, true, (129257/1000000)⟩, ⟨269, true, (28879/250000)⟩, ⟨126, true, (122543/1000000)⟩, ⟨168, true, (69981/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 35, [11, 97, 89], ⟨25, true, (376953/1000000)⟩⟩, ⟨.polynomial 38, [18, 17, 84], ⟨13, true, (186281/500000)⟩⟩, ⟨.polynomial 41, [4, 99, 16], ⟨45, true, (346243/1000000)⟩⟩, ⟨.polynomial 44, [19, 97, 10], ⟨18, true, (16057/40000)⟩⟩, ⟨.polynomial 49, [93, 13, 82], ⟨125, true, (14839/40000)⟩⟩, ⟨.polynomial 77, [19, 84, 83], ⟨145, true, (286809/1000000)⟩⟩, ⟨.polynomial 51, [84, 51, 7], ⟨158, true, (420423/1000000)⟩⟩, ⟨.polynomial 52, [5, 66], ⟨17, true, (36773/250000)⟩⟩]
def state74 : List Endpoint := [⟨17, true, (36773/250000)⟩, ⟨158, true, (420423/1000000)⟩, ⟨145, true, (286809/1000000)⟩, ⟨125, true, (14839/40000)⟩, ⟨18, true, (16057/40000)⟩, ⟨45, true, (346243/1000000)⟩, ⟨13, true, (186281/500000)⟩, ⟨25, true, (376953/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 53, [28, 76], ⟨59, true, (17811/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [83, 98, 106, 20, 6, 33], ⟨457, true, (3151/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 13, 42, 27, 105, 23, 87], ⟨169, true, (1603/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [83, 94, 27, 28, 107, 69, 4], ⟨568, true, (236501/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [71, 49, 51, 29, 45, 97, 58], ⟨468, true, (36801/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [83, 3, 110, 15, 108, 25, 90], ⟨179, true, (6023/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [82, 90, 53, 111, 81, 45], ⟨78, false, (76641/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [83, 91, 54, 112, 114, 18], ⟨357, true, (79737/500000)⟩⟩]
def state75 : List Endpoint := [⟨357, true, (79737/500000)⟩, ⟨78, false, (76641/125000)⟩, ⟨179, true, (6023/62500)⟩, ⟨468, true, (36801/250000)⟩, ⟨568, true, (236501/1000000)⟩, ⟨169, true, (1603/15625)⟩, ⟨457, true, (3151/31250)⟩, ⟨59, true, (17811/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨357, true, (79737/500000)⟩, ⟨78, false, (76641/125000)⟩, ⟨179, true, (6023/62500)⟩, ⟨468, true, (36801/250000)⟩, ⟨568, true, (236501/1000000)⟩, ⟨169, true, (1603/15625)⟩, ⟨457, true, (3151/31250)⟩, ⟨59, true, (17811/125000)⟩, ⟨17, true, (36773/250000)⟩, ⟨145, true, (286809/1000000)⟩, ⟨125, true, (14839/40000)⟩, ⟨18, true, (16057/40000)⟩, ⟨13, true, (186281/500000)⟩, ⟨25, true, (376953/1000000)⟩, ⟨268, true, (110013/1000000)⟩, ⟨47, true, (76217/500000)⟩, ⟨356, true, (3663/20000)⟩, ⟨346, true, (129257/1000000)⟩, ⟨269, true, (28879/250000)⟩, ⟨126, true, (122543/1000000)⟩, ⟨168, true, (69981/500000)⟩, ⟨146, true, (29451/125000)⟩, ⟨279, true, (130911/1000000)⟩, ⟨138, true, (13223/100000)⟩, ⟨36, true, (111099/1000000)⟩, ⟨15, true, (141339/1000000)⟩, ⟨156, true, (307537/1000000)⟩, ⟨245, true, (37793/100000)⟩, ⟨237, true, (6763/20000)⟩, ⟨56, true, (67057/200000)⟩, ⟨48, true, (16659/50000)⟩, ⟨678, true, (157923/1000000)⟩, ⟨67, true, (29857/200000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨359, false, (752469/1000000)⟩, ⟨135, false, (875999/1000000)⟩, ⟨124, false, (43802821093/50000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 31, 33, 34, 37, 40, 42, 48, 49, 52, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [44, 52, 32, 72, 12, 39, 59], ⟨137, false, (236413/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [45, 53, 33, 73, 31, 57, 4], ⟨478, true, (146521/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [46, 54, 34, 74, 73, 6], ⟨578, true, (169173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [46, 7, 72, 32, 28, 14], ⟨16, true, (168567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [47, 8, 73, 33, 53, 38], ⟨356, false, (82071/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 36, 74, 37, 81, 33, 73], ⟨236, true, (16273/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [47, 65, 25, 0, 33, 69, 15], ⟨456, true, (3839/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [48, 66, 26, 1, 29, 64, 9], ⟨679, true, (99011/1000000)⟩⟩]
def state76 : List Endpoint := [⟨679, true, (99011/1000000)⟩, ⟨456, true, (3839/20000)⟩, ⟨236, true, (16273/125000)⟩, ⟨356, false, (82071/200000)⟩, ⟨16, true, (168567/1000000)⟩, ⟨578, true, (169173/1000000)⟩, ⟨478, true, (146521/1000000)⟩, ⟨137, false, (236413/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 29, 27, 75, 76, 69, 31], ⟨368, true, (24291/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [47, 60, 66, 9, 68, 35, 14], ⟨167, true, (30387/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [47, 64, 65, 16, 83, 39, 6], ⟨67, true, (14937/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [48, 65, 66, 17, 41, 82, 22], ⟨78, true, (408779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 66, 67, 18, 29, 28, 71], ⟨367, true, (114977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [50, 67, 68, 19, 16, 17, 33], ⟨678, true, (31601/200000)⟩⟩, ⟨.polynomial 56, [38, 10, 73], ⟨13, true, (186333/500000)⟩⟩, ⟨.polynomial 78, [30, 87, 21], ⟨45, true, (173133/500000)⟩⟩]
def state77 : List Endpoint := [⟨45, true, (173133/500000)⟩, ⟨13, true, (186333/500000)⟩, ⟨678, true, (31601/200000)⟩, ⟨367, true, (114977/1000000)⟩, ⟨78, true, (408779/1000000)⟩, ⟨67, true, (14937/100000)⟩, ⟨167, true, (30387/250000)⟩, ⟨368, true, (24291/250000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 57, [89, 85, 19], ⟨48, true, (83301/250000)⟩⟩, ⟨.polynomial 58, [89, 6, 69], ⟨56, true, (33537/100000)⟩⟩, ⟨.polynomial 59, [61, 0, 22], ⟨68, false, (38069/125000)⟩⟩, ⟨.polynomial 85, [62, 91, 7], ⟨578, false, (93661/250000)⟩⟩, ⟨.polynomial 60, [16, 89, 40], ⟨18, true, (401529/1000000)⟩⟩, ⟨.polynomial 62, [15, 85, 8], ⟨237, true, (338161/1000000)⟩⟩, ⟨.polynomial 63, [16, 40, 80], ⟨239, true, (3387/10000)⟩⟩, ⟨.polynomial 1, [90, 89, 16], ⟨245, true, (7559/20000)⟩⟩]
def state78 : List Endpoint := [⟨245, true, (7559/20000)⟩, ⟨239, true, (3387/10000)⟩, ⟨237, true, (338161/1000000)⟩, ⟨18, true, (401529/1000000)⟩, ⟨578, false, (93661/250000)⟩, ⟨68, false, (38069/125000)⟩, ⟨56, true, (33537/100000)⟩, ⟨48, true, (83301/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨245, true, (7559/20000)⟩, ⟨239, true, (3387/10000)⟩, ⟨237, true, (338161/1000000)⟩, ⟨18, true, (401529/1000000)⟩, ⟨578, false, (93661/250000)⟩, ⟨68, false, (38069/125000)⟩, ⟨56, true, (33537/100000)⟩, ⟨48, true, (83301/250000)⟩, ⟨45, true, (173133/500000)⟩, ⟨13, true, (186333/500000)⟩, ⟨678, true, (31601/200000)⟩, ⟨367, true, (114977/1000000)⟩, ⟨78, true, (408779/1000000)⟩, ⟨67, true, (14937/100000)⟩, ⟨167, true, (30387/250000)⟩, ⟨368, true, (24291/250000)⟩, ⟨679, true, (99011/1000000)⟩, ⟨356, false, (82071/200000)⟩, ⟨578, true, (169173/1000000)⟩, ⟨478, true, (146521/1000000)⟩, ⟨137, false, (236413/500000)⟩, ⟨179, true, (6023/62500)⟩, ⟨59, true, (17811/125000)⟩, ⟨17, true, (36773/250000)⟩, ⟨125, true, (14839/40000)⟩, ⟨25, true, (376953/1000000)⟩, ⟨268, true, (110013/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨158, false, (412271598817/500000000000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨18, false, (75283/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨15, false, (65947832717/100000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨35, false, (875999/1000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (464820785251/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (465104995717/1000000000000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 26, 31, 32, 34, 37, 38, 57, 58, 59, 60, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 86, [54, 26, 10], ⟨278, true, (180509/500000)⟩⟩, ⟨.polynomial 65, [46, 44, 15], ⟨156, true, (76887/250000)⟩⟩, ⟨.polynomial 67, [45, 44, 18], ⟨569, true, (285011/1000000)⟩⟩, ⟨.polynomial 68, [69, 64, 28, 30, 43], ⟨28, true, (11581/100000)⟩⟩, ⟨.polynomial 2, [68, 64, 13, 26, 42], ⟨15, true, (35349/250000)⟩⟩, ⟨.polynomial 3, [69, 64, 32, 11, 39], ⟨36, true, (27777/250000)⟩⟩, ⟨.polynomial 88, [1, 65, 12, 9, 40], ⟨16, true, (42163/250000)⟩⟩, ⟨.polynomial 69, [57, 22, 35, 56, 24], ⟨138, true, (26463/200000)⟩⟩]
def state79 : List Endpoint := [⟨138, true, (26463/200000)⟩, ⟨16, true, (42163/250000)⟩, ⟨36, true, (27777/250000)⟩, ⟨15, true, (35349/250000)⟩, ⟨28, true, (11581/100000)⟩, ⟨569, true, (285011/1000000)⟩, ⟨156, true, (76887/250000)⟩, ⟨278, true, (180509/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 70, [16, 63, 70, 8, 49], ⟨457, true, (50419/500000)⟩⟩, ⟨.polynomial 15, [18, 53, 69, 59, 45], ⟨139, true, (59051/500000)⟩⟩, ⟨.polynomial 73, [62, 31, 0, 56, 30], ⟨149, true, (118023/1000000)⟩⟩, ⟨.polynomial 87, [73, 10, 23, 66, 15], ⟨27, true, (191091/1000000)⟩⟩, ⟨.polynomial 18, [14, 34, 60, 37, 13, 74, 52], ⟨279, true, (130981/1000000)⟩⟩, ⟨.polynomial 22, [62, 74, 28, 8, 5, 19, 53], ⟨168, true, (140017/1000000)⟩⟩, ⟨.polynomial 82, [38, 73, 12, 10, 70, 17, 48], ⟨126, true, (30653/250000)⟩⟩, ⟨.polynomial 24, [65, 74, 13, 42, 64, 76, 48], ⟨356, true, (11447/62500)⟩⟩]
def state80 : List Endpoint := [⟨356, true, (11447/62500)⟩, ⟨126, true, (30653/250000)⟩, ⟨168, true, (140017/1000000)⟩, ⟨279, true, (130981/1000000)⟩, ⟨27, true, (191091/1000000)⟩, ⟨149, true, (118023/1000000)⟩, ⟨139, true, (59051/500000)⟩, ⟨457, true, (50419/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 31, [11, 35, 19, 7, 77, 62, 46], ⟨47, true, (152507/1000000)⟩⟩, ⟨.polynomial 32, [64, 40, 78, 63, 24, 62, 54], ⟨178, true, (79137/500000)⟩⟩, ⟨.polynomial 41, [1, 80, 9], ⟨45, true, (69269/200000)⟩⟩, ⟨.polynomial 44, [12, 78, 5], ⟨18, true, (401669/1000000)⟩⟩, ⟨.polynomial 77, [11, 66, 65], ⟨145, true, (143419/500000)⟩⟩, ⟨.polynomial 51, [66, 39, 3], ⟨158, true, (420447/1000000)⟩⟩, ⟨.polynomial 53, [19, 57], ⟨59, true, (71249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [64, 78, 85, 11, 4, 23], ⟨457, true, (100849/1000000)⟩⟩]
def state81 : List Endpoint := [⟨457, true, (100849/1000000)⟩, ⟨59, true, (71249/500000)⟩, ⟨158, true, (420447/1000000)⟩, ⟨145, true, (143419/500000)⟩, ⟨18, true, (401669/1000000)⟩, ⟨45, true, (69269/200000)⟩, ⟨178, true, (79137/500000)⟩, ⟨47, true, (152507/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨457, true, (100849/1000000)⟩, ⟨59, true, (71249/500000)⟩, ⟨158, true, (420447/1000000)⟩, ⟨145, true, (143419/500000)⟩, ⟨18, true, (401669/1000000)⟩, ⟨47, true, (152507/1000000)⟩, ⟨356, true, (11447/62500)⟩, ⟨126, true, (30653/250000)⟩, ⟨168, true, (140017/1000000)⟩, ⟨279, true, (130981/1000000)⟩, ⟨149, true, (118023/1000000)⟩, ⟨16, true, (42163/250000)⟩, ⟨36, true, (27777/250000)⟩, ⟨15, true, (35349/250000)⟩, ⟨245, true, (7559/20000)⟩, ⟨237, true, (338161/1000000)⟩, ⟨68, false, (38069/125000)⟩, ⟨56, true, (33537/100000)⟩, ⟨48, true, (83301/250000)⟩, ⟨678, true, (31601/200000)⟩, ⟨367, true, (114977/1000000)⟩, ⟨67, true, (14937/100000)⟩, ⟨478, true, (146521/1000000)⟩, ⟨38, true, (9791/100000)⟩, ⟨358, true, (49099/500000)⟩, ⟨37, false, (123821/200000)⟩, ⟨145, false, (534895004283/1000000000000)⟩, ⟨123, false, (659469098883/1000000000000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨56, false, (255762225313/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨13, false, (65947832717/100000000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (124001/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 17, 18, 19, 24, 26, 29, 30, 31, 34, 35, 37, 43, 51, 52, 53, 55, 56, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [32, 40, 11, 12, 50, 24, 2], ⟨568, true, (23651/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [26, 21, 22, 13, 19, 42, 23], ⟨468, true, (73607/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [32, 2, 53, 7, 51, 12, 38], ⟨179, true, (24093/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [32, 38, 24, 54, 31, 19], ⟨78, false, (613109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [32, 3, 52, 21, 17, 8], ⟨16, true, (33741/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 24, 53, 26, 60, 20, 52], ⟨236, true, (130187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [33, 46, 13, 0, 20, 48, 9], ⟨456, true, (191959/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [34, 47, 14, 1, 16, 46, 4], ⟨679, true, (99021/1000000)⟩⟩]
def state82 : List Endpoint := [⟨679, true, (99021/1000000)⟩, ⟨456, true, (191959/1000000)⟩, ⟨236, true, (130187/1000000)⟩, ⟨16, true, (33741/200000)⟩, ⟨78, false, (613109/1000000)⟩, ⟨179, true, (24093/250000)⟩, ⟨468, true, (73607/500000)⟩, ⟨568, true, (23651/100000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 45, 46, 8, 60, 25, 3], ⟨67, true, (149413/1000000)⟩⟩, ⟨.polynomial 56, [21, 4, 49], ⟨13, true, (372813/1000000)⟩⟩, ⟨.polynomial 78, [15, 61, 10], ⟨45, true, (86589/250000)⟩⟩, ⟨.polynomial 57, [63, 59, 9], ⟨48, true, (166607/500000)⟩⟩, ⟨.polynomial 58, [63, 3, 47], ⟨56, true, (335413/1000000)⟩⟩, ⟨.polynomial 60, [8, 61, 21], ⟨18, true, (200861/500000)⟩⟩, ⟨.polynomial 83, [8, 59, 20], ⟨235, true, (406339/1000000)⟩⟩, ⟨.polynomial 1, [61, 60, 8], ⟨245, true, (377959/1000000)⟩⟩]
def state83 : List Endpoint := [⟨245, true, (377959/1000000)⟩, ⟨235, true, (406339/1000000)⟩, ⟨18, true, (200861/500000)⟩, ⟨56, true, (335413/1000000)⟩, ⟨48, true, (166607/500000)⟩, ⟨45, true, (86589/250000)⟩, ⟨13, true, (372813/1000000)⟩, ⟨67, true, (149413/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨245, true, (377959/1000000)⟩, ⟨235, true, (406339/1000000)⟩, ⟨18, true, (200861/500000)⟩, ⟨56, true, (335413/1000000)⟩, ⟨48, true, (166607/500000)⟩, ⟨45, true, (86589/250000)⟩, ⟨13, true, (372813/1000000)⟩, ⟨679, true, (99021/1000000)⟩, ⟨59, true, (71249/500000)⟩, ⟨38, true, (9791/100000)⟩, ⟨58, false, (109552761443/125000000000)⟩, ⟨39, false, (832004228653/1000000000000)⟩, ⟨25, false, (41744931329/62500000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 8, 17, 39, 44, 47, 49, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 67, [14, 13, 7], ⟨569, true, (285021/1000000)⟩⟩, ⟨.polynomial 2, [29, 26, 7, 9, 12], ⟨15, true, (70713/500000)⟩⟩, ⟨.polynomial 3, [30, 26, 11, 5, 12], ⟨36, true, (111113/1000000)⟩⟩, ⟨.polynomial 88, [1, 27, 6, 5, 13], ⟨16, true, (168749/1000000)⟩⟩, ⟨.polynomial 70, [9, 25, 31, 4, 16], ⟨457, true, (25213/250000)⟩⟩, ⟨.polynomial 38, [2, 1, 23], ⟨13, true, (186431/500000)⟩⟩, ⟨.polynomial 77, [1, 23, 22], ⟨145, true, (71713/250000)⟩⟩, ⟨.polynomial 89, [0], ⟨134, false, (178287/250000)⟩⟩]
def state84 : List Endpoint := [⟨134, false, (178287/250000)⟩, ⟨145, true, (71713/250000)⟩, ⟨13, true, (186431/500000)⟩, ⟨457, true, (25213/250000)⟩, ⟨16, true, (168749/1000000)⟩, ⟨36, true, (111113/1000000)⟩, ⟨15, true, (70713/500000)⟩, ⟨569, true, (285021/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-186431/500000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-166607/500000),[])]
def factor4 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-406339/1000000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((178287/250000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-285021/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-335413/1000000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (186431/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((186431/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (166607/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((166607/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (406339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((406339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (178287/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((178287/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (285021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((285021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (335413/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((335413/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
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
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((62213/500000),(11191/25000)), ((123819/1000000),(227823/500000)), ((54987/100000),(54431/62500)), ((91489/200000),(422383/500000)), ((91489/200000),(54431/62500)), ((552367/1000000),(437759/500000)), ((72301/250000),(274449/500000)), ((27177/125000),(442261/1000000)), ((276813/1000000),(701603/1000000)), ((578769/1000000),(220/251)), ((149259/200000),1), ((6221/50000),(513449/1000000)), ((123819/1000000),(101433/200000)), ((144543/200000),1)]

def box0 : Box := [((123593/1000000),(90153/200000)), ((12353/100000),(492047/1000000)), ((135043/250000),(875999/1000000)), ((456793/1000000),(873569/1000000)), ((113557/250000),(875999/1000000)), ((109847/200000),(876407/1000000)), ((16577/62500),(276771/500000)), ((216577/1000000),(461053/1000000)), ((133949/500000),(353271/500000)), ((572969/1000000),(220/251)), ((185433/250000),1), ((123593/1000000),(525169/1000000)), ((12353/100000),(129997/250000)), ((356343/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(123593/1000000)⟩, ⟨1,2,true,(135043/250000)⟩, ⟨2,0,false,(90153/200000)⟩, ⟨2,5,true,(109847/200000)⟩, ⟨3,3,true,(456793/1000000)⟩, ⟨4,10,true,(185433/250000)⟩, ⟨4,11,false,(525169/1000000)⟩, ⟨5,11,true,(123593/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((123593/1000000),(90153/200000)), ((12353/100000),(23483/50000)), ((135043/250000),(875999/1000000)), ((456793/1000000),(852681/1000000)), ((113557/250000),(875999/1000000)), ((109847/200000),(876407/1000000)), ((265307/1000000),(8647/15625)), ((216577/1000000),(461053/1000000)), ((133949/500000),(706433/1000000)), ((57693/100000),(220/251)), ((185433/250000),1), ((123593/1000000),(525169/1000000)), ((12353/100000),(102437/200000)), ((179741/250000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(23483/50000)⟩, ⟨7,3,false,(852681/1000000)⟩, ⟨8,13,true,(179741/250000)⟩, ⟨9,12,false,(102437/200000)⟩, ⟨10,6,false,(8647/15625)⟩, ⟨11,6,true,(265307/1000000)⟩, ⟨12,8,false,(706433/1000000)⟩, ⟨13,9,true,(57693/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((123593/1000000),(90153/200000)), ((12353/100000),(18621/40000)), ((135043/250000),(218111/250000)), ((456793/1000000),(852681/1000000)), ((113557/250000),(218111/250000)), ((109847/200000),(875821/1000000)), ((72039/250000),(8647/15625)), ((216593/1000000),(226469/500000)), ((273667/1000000),(706433/1000000)), ((57693/100000),(220/251)), ((185433/250000),1), ((123593/1000000),(525169/1000000)), ((12353/100000),(102437/200000)), ((179741/250000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(226469/500000)⟩, ⟨15,8,true,(273667/1000000)⟩, ⟨16,7,true,(216593/1000000)⟩, ⟨17,1,false,(18621/40000)⟩, ⟨17,6,true,(72039/250000)⟩, ⟨18,2,false,(218111/250000)⟩, ⟨19,4,false,(218111/250000)⟩, ⟨20,5,false,(875821/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31049/250000),(89689/200000)), ((123731/1000000),(18621/40000)), ((136887/250000),(218111/250000)), ((456793/1000000),(852681/1000000)), ((456793/1000000),(218111/250000)), ((137893/250000),(875821/1000000)), ((72039/250000),(8647/15625)), ((216593/1000000),(226469/500000)), ((273667/1000000),(706433/1000000)), ((57693/100000),(220/251)), ((185433/250000),1), ((123593/1000000),(525169/1000000)), ((7727/62500),(102437/200000)), ((179741/250000),1)]
def cutGroup3 : List Cut := [⟨21,12,true,(7727/62500)⟩, ⟨22,1,true,(7727/62500)⟩, ⟨23,4,true,(456793/1000000)⟩, ⟨0,0,true,(31049/250000)⟩, ⟨24,1,true,(123731/1000000)⟩, ⟨1,2,true,(136887/250000)⟩, ⟨2,0,false,(89689/200000)⟩, ⟨2,5,true,(137893/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31049/250000),(89689/200000)), ((123731/1000000),(18621/40000)), ((136887/250000),(174467/200000)), ((456807/1000000),(846663/1000000)), ((456793/1000000),(218111/250000)), ((137893/250000),(875787/1000000)), ((72039/250000),(8647/15625)), ((216593/1000000),(226469/500000)), ((273667/1000000),(706433/1000000)), ((57693/100000),(220/251)), ((744413/1000000),1), ((124213/1000000),(519467/1000000)), ((123731/1000000),(102437/200000)), ((179741/250000),1)]
def cutGroup4 : List Cut := [⟨3,3,true,(456807/1000000)⟩, ⟨3,11,false,(519467/1000000)⟩, ⟨4,10,true,(744413/1000000)⟩, ⟨25,12,true,(123731/1000000)⟩, ⟨5,11,true,(124213/1000000)⟩, ⟨26,2,false,(174467/200000)⟩, ⟨7,3,false,(846663/1000000)⟩, ⟨8,5,false,(875787/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31049/250000),(89689/200000)), ((123731/1000000),(18621/40000)), ((136887/250000),(174467/200000)), ((456807/1000000),(846663/1000000)), ((456793/1000000),(218111/250000)), ((137893/250000),(875787/1000000)), ((72039/250000),(275203/500000)), ((543/2500),(222603/500000)), ((275873/1000000),(351481/500000)), ((115591/200000),(220/251)), ((744413/1000000),1), ((124213/1000000),(519467/1000000)), ((123731/1000000),(254311/500000)), ((144353/200000),1)]
def cutGroup5 : List Cut := [⟨8,13,true,(144353/200000)⟩, ⟨9,12,false,(254311/500000)⟩, ⟨10,6,false,(275203/500000)⟩, ⟨12,8,false,(351481/500000)⟩, ⟨13,9,true,(115591/200000)⟩, ⟨14,7,false,(222603/500000)⟩, ⟨15,8,true,(275873/1000000)⟩, ⟨16,7,true,(543/2500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((124231/1000000),(89689/200000)), ((123731/1000000),(228949/500000)), ((136887/250000),(871269/1000000)), ((456807/1000000),(846663/1000000)), ((456793/1000000),(871269/1000000)), ((137893/250000),(109449/125000)), ((18067/62500),(275203/500000)), ((543/2500),(222603/500000)), ((275873/1000000),(351481/500000)), ((115591/200000),(220/251)), ((744413/1000000),1), ((124231/1000000),(519467/1000000)), ((123731/1000000),(254311/500000)), ((144353/200000),1)]
def cutGroup6 : List Cut := [⟨17,1,false,(228949/500000)⟩, ⟨17,6,true,(18067/62500)⟩, ⟨27,4,false,(174467/200000)⟩, ⟨28,0,true,(124231/1000000)⟩, ⟨29,11,true,(124231/1000000)⟩, ⟨18,2,false,(871269/1000000)⟩, ⟨19,4,false,(871269/1000000)⟩, ⟨20,5,false,(109449/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((24883/200000),(11191/25000)), ((24761/200000),(228949/500000)), ((54987/100000),(871269/1000000)), ((456807/1000000),(846663/1000000)), ((456807/1000000),(871269/1000000)), ((552367/1000000),(109449/125000)), ((18067/62500),(275203/500000)), ((543/2500),(222603/500000)), ((275873/1000000),(351481/500000)), ((115591/200000),(220/251)), ((744413/1000000),1), ((124231/1000000),(519467/1000000)), ((4951/40000),(254311/500000)), ((144353/200000),1)]
def cutGroup7 : List Cut := [⟨21,12,true,(4951/40000)⟩, ⟨22,1,true,(4951/40000)⟩, ⟨23,4,true,(456807/1000000)⟩, ⟨0,0,true,(24883/200000)⟩, ⟨24,1,true,(24761/200000)⟩, ⟨1,2,true,(54987/100000)⟩, ⟨2,0,false,(11191/25000)⟩, ⟨2,5,true,(552367/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((24883/200000),(11191/25000)), ((24761/200000),(228949/500000)), ((54987/100000),(174247/200000)), ((91489/200000),(422383/500000)), ((456807/1000000),(871269/1000000)), ((552367/1000000),(43779/50000)), ((18067/62500),(275203/500000)), ((543/2500),(222603/500000)), ((275873/1000000),(351481/500000)), ((115591/200000),(220/251)), ((149259/200000),1), ((6221/50000),(513449/1000000)), ((24761/200000),(254311/500000)), ((144353/200000),1)]
def cutGroup8 : List Cut := [⟨3,3,true,(91489/200000)⟩, ⟨3,11,false,(513449/1000000)⟩, ⟨4,10,true,(149259/200000)⟩, ⟨25,12,true,(24761/200000)⟩, ⟨5,11,true,(6221/50000)⟩, ⟨26,2,false,(174247/200000)⟩, ⟨7,3,false,(422383/500000)⟩, ⟨8,5,false,(43779/50000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((24883/200000),(11191/25000)), ((24761/200000),(228949/500000)), ((54987/100000),(174247/200000)), ((91489/200000),(422383/500000)), ((456807/1000000),(871269/1000000)), ((552367/1000000),(43779/50000)), ((18067/62500),(274449/500000)), ((27177/125000),(442261/1000000)), ((276813/1000000),(701603/1000000)), ((578769/1000000),(220/251)), ((149259/200000),1), ((6221/50000),(513449/1000000)), ((24761/200000),(101433/200000)), ((144543/200000),1)]
def cutGroup9 : List Cut := [⟨8,13,true,(144543/200000)⟩, ⟨9,12,false,(101433/200000)⟩, ⟨10,6,false,(274449/500000)⟩, ⟨12,8,false,(701603/1000000)⟩, ⟨13,9,true,(578769/1000000)⟩, ⟨14,7,false,(442261/1000000)⟩, ⟨15,8,true,(276813/1000000)⟩, ⟨16,7,true,(27177/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((62213/500000),(11191/25000)), ((24761/200000),(227823/500000)), ((54987/100000),(54431/62500)), ((91489/200000),(422383/500000)), ((456807/1000000),(54431/62500)), ((552367/1000000),(437759/500000)), ((72301/250000),(274449/500000)), ((27177/125000),(442261/1000000)), ((276813/1000000),(701603/1000000)), ((578769/1000000),(220/251)), ((149259/200000),1), ((6221/50000),(513449/1000000)), ((123819/1000000),(101433/200000)), ((144543/200000),1)]
def cutGroup10 : List Cut := [⟨17,1,false,(227823/500000)⟩, ⟨17,6,true,(72301/250000)⟩, ⟨27,4,false,(174247/200000)⟩, ⟨28,0,true,(62213/500000)⟩, ⟨18,2,false,(54431/62500)⟩, ⟨19,4,false,(54431/62500)⟩, ⟨20,5,false,(437759/500000)⟩, ⟨21,12,true,(123819/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨22,1,true,(123819/1000000)⟩, ⟨23,4,true,(91489/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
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
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  exact coordinate_bounds p hbox hs hstate84


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3920329491/20000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-11832784181/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-12922281307/250000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-3802824529/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-669639183/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((16584029091/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-10483063847/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-14500876011/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-111615189079/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-29578849957/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((79746756201/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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
  exact ht19

def seeds : List Endpoint := [⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨259, false, (747077/1000000)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨235, false, (747077/1000000)⟩, ⟨234, false, (315552624491/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨48, false, (360173/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨34, false, (24796732653/31250000000)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨23, false, (8360538707/25000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (30497843347/250000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (33085602623/250000000000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (154051496371/500000000000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (30754315753/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (51270645657/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((51270645657/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (160366580057/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((160366580057/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (16571880941/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((16571880941/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (747077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((747077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (54431/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((54431/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (747077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((747077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27240947441/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27240947441/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (327039680443/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((327039680443/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (747077/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((747077/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (315552624491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((315552624491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (187773/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((187773/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (27361850793/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((27361850793/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (31480653749/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((31480653749/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (10220672163/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((10220672163/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (360173/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((360173/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (412819203297/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((412819203297/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (10220672163/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((10220672163/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54431/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54431/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (24796732653/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((24796732653/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (64152851/100000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((64152851/100000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (8360538707/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((8360538707/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (30497843347/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-30497843347/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (9379004977/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-9379004977/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (33085602623/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-33085602623/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (14678119059/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-14678119059/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (8069/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-8069/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (154051496371/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-154051496371/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (127279042597/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-127279042597/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (30754315753/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-30754315753/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (-1,[56, 369]), (1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 0 8 2 5 6 9
def clause : Clause := [[(-1,[256, 89]), (-1,[569, 28]), (1,[269, 58]), (-1,[259, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,5,1,6,8⟩
def clause : Clause := [[(-1,[15, 68]), (-1,[56, 18]), (1,[58, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.1
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [19, 75, 70], ⟨356, false, (31181/62500)⟩⟩, ⟨.polynomial 1, [57, 54, 36], ⟨245, true, (307991/1000000)⟩⟩, ⟨.polynomial 2, [79, 66, 78, 69, 19], ⟨15, true, (54799/500000)⟩⟩, ⟨.polynomial 3, [80, 66, 77, 73, 15], ⟨36, true, (103347/1000000)⟩⟩, ⟨.polynomial 4, [61, 57, 60, 58, 11], ⟨126, true, (55073/500000)⟩⟩, ⟨.polynomial 5, [87, 49, 82, 64, 14], ⟨38, true, (97969/1000000)⟩⟩, ⟨.polynomial 6, [83, 52, 0, 55, 26], ⟨358, true, (48639/500000)⟩⟩, ⟨.polynomial 7, [85, 49, 3, 55, 25], ⟨346, true, (58967/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (58967/500000)⟩, ⟨358, true, (48639/500000)⟩, ⟨38, true, (97969/1000000)⟩, ⟨126, true, (55073/500000)⟩, ⟨36, true, (103347/1000000)⟩, ⟨15, true, (54799/500000)⟩, ⟨245, true, (307991/1000000)⟩, ⟨356, false, (31181/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [85, 50, 4, 53, 26], ⟨356, true, (4319/25000)⟩⟩, ⟨.polynomial 9, [71, 55, 68, 57, 19], ⟨138, true, (13791/125000)⟩⟩, ⟨.polynomial 10, [87, 38, 7, 53, 14], ⟨59, true, (5461/50000)⟩⟩, ⟨.polynomial 11, [88, 38, 80, 2, 24], ⟨357, true, (40009/250000)⟩⟩, ⟨.polynomial 12, [82, 5, 80, 3, 31], ⟨568, true, (168833/1000000)⟩⟩, ⟨.polynomial 13, [82, 0, 81, 40, 26], ⟨578, true, (159311/1000000)⟩⟩, ⟨.polynomial 14, [90, 50, 11, 62, 18], ⟨14, true, (148489/1000000)⟩⟩, ⟨.polynomial 15, [91, 43, 79, 60, 29], ⟨139, true, (106339/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (106339/1000000)⟩, ⟨14, true, (148489/1000000)⟩, ⟨578, true, (159311/1000000)⟩, ⟨568, true, (168833/1000000)⟩, ⟨357, true, (40009/250000)⟩, ⟨59, true, (5461/50000)⟩, ⟨138, true, (13791/125000)⟩, ⟨356, true, (4319/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 42, 86, 55, 15], ⟨69, true, (27451/250000)⟩⟩, ⟨.polynomial 17, [11, 50, 85, 63, 32], ⟨358, true, (51123/500000)⟩⟩, ⟨.polynomial 18, [78, 7, 56, 98, 76, 87, 37], ⟨279, true, (5911/62500)⟩⟩, ⟨.polynomial 19, [76, 88, 51, 99, 74, 16, 35], ⟨127, true, (7527/50000)⟩⟩, ⟨.polynomial 20, [68, 90, 62, 93, 12, 17, 39], ⟨146, true, (195107/1000000)⟩⟩, ⟨.polynomial 21, [69, 90, 53, 98, 68, 18, 37], ⟨137, true, (177867/1000000)⟩⟩, ⟨.polynomial 22, [64, 90, 62, 19, 12, 92, 41], ⟨168, true, (60579/500000)⟩⟩, ⟨.polynomial 23, [71, 86, 2, 17, 65, 94, 34], ⟨346, true, (14769/125000)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (14769/125000)⟩, ⟨168, true, (60579/500000)⟩, ⟨137, true, (177867/1000000)⟩, ⟨146, true, (195107/1000000)⟩, ⟨127, true, (7527/50000)⟩, ⟨279, true, (5911/62500)⟩, ⟨358, true, (51123/500000)⟩, ⟨69, true, (27451/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [69, 87, 54, 18, 66, 92, 35], ⟨356, true, (180387/1000000)⟩⟩, ⟨.polynomial 25, [101, 78, 67, 105, 21, 79, 34], ⟨16, true, (28021/250000)⟩⟩, ⟨.polynomial 26, [98, 16, 89, 74, 97, 68, 44], ⟨468, true, (30533/250000)⟩⟩, ⟨.polynomial 27, [25, 69, 80, 75, 83, 72, 35], ⟨456, true, (177253/1000000)⟩⟩, ⟨.polynomial 28, [84, 6, 79, 76, 83, 70, 36], ⟨467, true, (131743/1000000)⟩⟩, ⟨.polynomial 29, [109, 61, 81, 14, 98, 86, 31], ⟨27, true, (82127/500000)⟩⟩, ⟨.polynomial 30, [100, 62, 57, 15, 99, 9, 32], ⟨67, true, (54593/500000)⟩⟩, ⟨.polynomial 31, [28, 62, 96, 65, 99, 63, 31], ⟨47, true, (122733/1000000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (122733/1000000)⟩, ⟨67, true, (54593/500000)⟩, ⟨27, true, (82127/500000)⟩, ⟨467, true, (131743/1000000)⟩, ⟨456, true, (177253/1000000)⟩, ⟨468, true, (30533/250000)⟩, ⟨16, true, (28021/250000)⟩, ⟨356, true, (180387/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 98, 100, 64, 103, 61, 48], ⟨178, true, (71839/500000)⟩⟩, ⟨.polynomial 33, [15, 16, 101, 72, 27, 59, 52], ⟨689, true, (59193/500000)⟩⟩, ⟨.polynomial 34, [111, 58, 31, 72, 110, 59, 38], ⟨79, true, (57803/500000)⟩⟩, ⟨.polynomial 35, [5, 104, 87], ⟨25, true, (175127/500000)⟩⟩, ⟨.polynomial 36, [32, 108, 12], ⟨34, true, (314499/1000000)⟩⟩, ⟨.polynomial 37, [56, 106, 25], ⟨37, false, (30893/50000)⟩⟩, ⟨.polynomial 38, [34, 12, 80], ⟨13, true, (308431/1000000)⟩⟩, ⟨.polynomial 39, [35, 8, 80], ⟨37, true, (305533/1000000)⟩⟩]
def state4 : List Endpoint := [⟨37, true, (305533/1000000)⟩, ⟨13, true, (308431/1000000)⟩, ⟨37, false, (30893/50000)⟩, ⟨34, true, (314499/1000000)⟩, ⟨25, true, (175127/500000)⟩, ⟨79, true, (57803/500000)⟩, ⟨689, true, (59193/500000)⟩, ⟨178, true, (71839/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨37, true, (305533/1000000)⟩, ⟨13, true, (308431/1000000)⟩, ⟨37, false, (30893/50000)⟩, ⟨34, true, (314499/1000000)⟩, ⟨25, true, (175127/500000)⟩, ⟨79, true, (57803/500000)⟩, ⟨689, true, (59193/500000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (122733/1000000)⟩, ⟨67, true, (54593/500000)⟩, ⟨27, true, (82127/500000)⟩, ⟨467, true, (131743/1000000)⟩, ⟨456, true, (177253/1000000)⟩, ⟨468, true, (30533/250000)⟩, ⟨16, true, (28021/250000)⟩, ⟨356, true, (180387/1000000)⟩, ⟨168, true, (60579/500000)⟩, ⟨146, true, (195107/1000000)⟩, ⟨127, true, (7527/50000)⟩, ⟨279, true, (5911/62500)⟩, ⟨358, true, (51123/500000)⟩, ⟨69, true, (27451/250000)⟩, ⟨139, true, (106339/1000000)⟩, ⟨578, true, (159311/1000000)⟩, ⟨357, true, (40009/250000)⟩, ⟨138, true, (13791/125000)⟩, ⟨38, true, (97969/1000000)⟩, ⟨126, true, (55073/500000)⟩, ⟨36, true, (103347/1000000)⟩, ⟨15, true, (54799/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨259, false, (747077/1000000)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨235, false, (747077/1000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨48, false, (360173/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨23, false, (8360538707/25000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 28, 30, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 81, 82, 85, 86, 88, 89, 90, 91, 92, 93, 96, 97, 99, 101, 103, 104, 108, 109, 112, 117, 119, 121, 122] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [28, 21, 64], ⟨39, true, (306151/1000000)⟩⟩, ⟨.polynomial 41, [9, 83, 61], ⟨45, true, (308733/1000000)⟩⟩, ⟨.polynomial 42, [85, 81, 15], ⟨48, true, (77033/250000)⟩⟩, ⟨.polynomial 43, [85, 12, 57], ⟨56, true, (147593/500000)⟩⟩, ⟨.polynomial 44, [18, 83, 20], ⟨18, true, (163121/500000)⟩⟩, ⟨.polynomial 45, [84, 26, 11], ⟨89, true, (32119/100000)⟩⟩, ⟨.polynomial 46, [84, 80, 21], ⟨235, true, (366387/1000000)⟩⟩, ⟨.polynomial 47, [82, 81, 19], ⟨245, true, (363253/1000000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (363253/1000000)⟩, ⟨235, true, (366387/1000000)⟩, ⟨89, true, (32119/100000)⟩, ⟨18, true, (163121/500000)⟩, ⟨56, true, (147593/500000)⟩, ⟨48, true, (77033/250000)⟩, ⟨45, true, (308733/1000000)⟩, ⟨39, true, (306151/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [83, 80, 19], ⟨247, true, (317743/1000000)⟩⟩, ⟨.polynomial 49, [82, 27, 65], ⟨125, true, (16827/50000)⟩⟩, ⟨.polynomial 50, [83, 29, 62], ⟨259, true, (4384/15625)⟩⟩, ⟨.polynomial 51, [67, 34, 18], ⟨158, true, (395989/1000000)⟩⟩, ⟨.polynomial 52, [16, 47], ⟨29, true, (9447/100000)⟩⟩, ⟨.polynomial 53, [14, 15], ⟨17, true, (30537/250000)⟩⟩, ⟨.polynomial 54, [67, 56], ⟨59, true, (141629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [64, 88, 97, 25, 102, 63], ⟨37, false, (302457/500000)⟩⟩]
def state6 : List Endpoint := [⟨37, false, (302457/500000)⟩, ⟨59, true, (141629/1000000)⟩, ⟨17, true, (30537/250000)⟩, ⟨29, true, (9447/100000)⟩, ⟨158, true, (395989/1000000)⟩, ⟨259, true, (4384/15625)⟩, ⟨125, true, (16827/50000)⟩, ⟨247, true, (317743/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [65, 89, 98, 26, 66, 55], ⟨237, false, (115791/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [66, 90, 99, 27, 15, 9], ⟨457, true, (19483/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [66, 33, 14, 46, 19, 47], ⟨16, true, (58773/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 34, 15, 47, 16, 87, 78], ⟨468, true, (137559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 35, 16, 48, 100, 42, 75], ⟨169, true, (97521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [69, 45, 103, 21, 101, 43, 76], ⟨179, true, (11803/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [69, 88, 3, 50, 25, 91], ⟨346, true, (118923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [70, 89, 4, 51, 104, 43, 11], ⟨568, true, (58197/250000)⟩⟩]
def state7 : List Endpoint := [⟨568, true, (58197/250000)⟩, ⟨346, true, (118923/1000000)⟩, ⟨179, true, (11803/125000)⟩, ⟨169, true, (97521/1000000)⟩, ⟨468, true, (137559/1000000)⟩, ⟨16, true, (58773/500000)⟩, ⟨457, true, (19483/200000)⟩, ⟨237, false, (115791/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [71, 90, 5, 52, 29, 87, 2], ⟨679, true, (48219/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [72, 91, 6, 53, 19, 87, 76], ⟨689, true, (62721/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [68, 80, 35, 108, 29, 96, 3], ⟨347, true, (3931/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [69, 81, 36, 109, 111, 42], ⟨357, true, (40361/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [70, 82, 37, 110, 29, 62, 94], ⟨137, false, (237589/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [71, 83, 38, 111, 26, 88, 9], ⟨478, true, (35237/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [72, 84, 39, 112, 111, 6], ⟨578, true, (171119/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [72, 7, 110, 27, 115, 57], ⟨36, true, (106741/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (106741/1000000)⟩, ⟨578, true, (171119/1000000)⟩, ⟨478, true, (35237/250000)⟩, ⟨137, false, (237589/500000)⟩, ⟨357, true, (40361/250000)⟩, ⟨347, true, (3931/25000)⟩, ⟨689, true, (62721/500000)⟩, ⟨679, true, (48219/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [73, 8, 111, 28, 119, 25, 109], ⟨236, true, (122037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [74, 9, 112, 29, 81, 53], ⟨356, false, (112579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 100, 61, 1, 26, 104, 95], ⟨456, true, (190363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 101, 62, 2, 26, 8, 93], ⟨467, true, (33943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [19, 101, 108, 3, 121, 37, 22], ⟨16, true, (133749/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [20, 102, 109, 4, 24, 36, 42], ⟨69, true, (2077/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [75, 3, 112, 113, 114, 28], ⟨126, true, (113979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 56, 0, 114, 116, 107, 64], ⟨368, true, (1482/15625)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (1482/15625)⟩, ⟨126, true, (113979/1000000)⟩, ⟨69, true, (2077/15625)⟩, ⟨16, true, (133749/1000000)⟩, ⟨467, true, (33943/250000)⟩, ⟨456, true, (190363/1000000)⟩, ⟨356, false, (112579/250000)⟩, ⟨236, true, (122037/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (1482/15625)⟩, ⟨126, true, (113979/1000000)⟩, ⟨69, true, (2077/15625)⟩, ⟨16, true, (133749/1000000)⟩, ⟨467, true, (33943/250000)⟩, ⟨456, true, (190363/1000000)⟩, ⟨356, false, (112579/250000)⟩, ⟨236, true, (122037/1000000)⟩, ⟨36, true, (106741/1000000)⟩, ⟨578, true, (171119/1000000)⟩, ⟨478, true, (35237/250000)⟩, ⟨137, false, (237589/500000)⟩, ⟨357, true, (40361/250000)⟩, ⟨689, true, (62721/500000)⟩, ⟨679, true, (48219/500000)⟩, ⟨346, true, (118923/1000000)⟩, ⟨179, true, (11803/125000)⟩, ⟨169, true, (97521/1000000)⟩, ⟨468, true, (137559/1000000)⟩, ⟨457, true, (19483/200000)⟩, ⟨37, false, (302457/500000)⟩, ⟨59, true, (141629/1000000)⟩, ⟨17, true, (30537/250000)⟩, ⟨259, true, (4384/15625)⟩, ⟨18, true, (163121/500000)⟩, ⟨56, true, (147593/500000)⟩, ⟨48, true, (77033/250000)⟩, ⟨25, true, (175127/500000)⟩, ⟨178, true, (71839/500000)⟩, ⟨47, true, (122733/1000000)⟩, ⟨356, true, (180387/1000000)⟩, ⟨168, true, (60579/500000)⟩, ⟨358, true, (51123/500000)⟩, ⟨138, true, (13791/125000)⟩, ⟨38, true, (97969/1000000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨235, false, (747077/1000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨48, false, (360173/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 29, 35, 36, 37, 44, 47, 48, 55, 56, 60, 65, 66, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 92, 94, 95, 96, 97, 98, 99, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [38, 54, 61, 12, 63, 58, 17], ⟨167, true, (117131/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [38, 58, 60, 20, 83, 28, 82], ⟨27, true, (85367/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 59, 61, 21, 81, 27, 5], ⟨67, true, (135943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [40, 60, 62, 22, 29, 80, 27], ⟨78, true, (379129/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [41, 61, 63, 23, 19, 34, 67], ⟨367, true, (112871/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [41, 4, 60, 62, 72, 71, 20], ⟨347, true, (171637/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [42, 5, 61, 63, 38, 39, 6], ⟨378, true, (98443/1000000)⟩⟩, ⟨.polynomial 55, [5, 85, 77], ⟨25, true, (178367/500000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (178367/500000)⟩, ⟨378, true, (98443/1000000)⟩, ⟨347, true, (171637/1000000)⟩, ⟨367, true, (112871/1000000)⟩, ⟨78, true, (379129/1000000)⟩, ⟨67, true, (135943/1000000)⟩, ⟨27, true, (85367/500000)⟩, ⟨167, true, (117131/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [16, 87, 23], ⟨34, true, (39833/125000)⟩⟩, ⟨.polynomial 57, [17, 12, 72], ⟨13, true, (33349/100000)⟩⟩, ⟨.polynomial 58, [39, 88, 29], ⟨45, true, (78287/250000)⟩⟩, ⟨.polynomial 59, [90, 86, 29], ⟨48, true, (323559/1000000)⟩⟩, ⟨.polynomial 60, [90, 9, 67], ⟨56, true, (321943/1000000)⟩⟩, ⟨.polynomial 61, [58, 0, 88], ⟨568, false, (460637/1000000)⟩⟩, ⟨.polynomial 62, [17, 89, 45], ⟨18, true, (347907/1000000)⟩⟩, ⟨.polynomial 63, [90, 17, 28], ⟨89, true, (35137/100000)⟩⟩]
def state11 : List Endpoint := [⟨89, true, (35137/100000)⟩, ⟨18, true, (347907/1000000)⟩, ⟨568, false, (460637/1000000)⟩, ⟨56, true, (321943/1000000)⟩, ⟨48, true, (323559/1000000)⟩, ⟨45, true, (78287/250000)⟩, ⟨13, true, (33349/100000)⟩, ⟨34, true, (39833/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [23, 85, 11], ⟨237, true, (81977/250000)⟩⟩, ⟨.polynomial 65, [24, 85, 79], ⟨239, true, (308037/1000000)⟩⟩, ⟨.polynomial 1, [90, 89, 23], ⟨245, true, (376363/1000000)⟩⟩, ⟨.polynomial 66, [91, 88, 23], ⟨247, true, (80443/250000)⟩⟩, ⟨.polynomial 67, [32, 81, 74], ⟨359, true, (86861/250000)⟩⟩, ⟨.polynomial 68, [78, 76, 20], ⟨156, true, (303131/1000000)⟩⟩, ⟨.polynomial 69, [79, 31, 50], ⟨158, true, (407797/1000000)⟩⟩, ⟨.polynomial 70, [78, 77, 37], ⟨569, true, (141219/500000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (141219/500000)⟩, ⟨158, true, (407797/1000000)⟩, ⟨156, true, (303131/1000000)⟩, ⟨359, true, (86861/250000)⟩, ⟨247, true, (80443/250000)⟩, ⟨245, true, (376363/1000000)⟩, ⟨239, true, (308037/1000000)⟩, ⟨237, true, (81977/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [107, 101, 16, 58, 76], ⟨28, true, (114239/1000000)⟩⟩, ⟨.polynomial 2, [105, 101, 15, 46, 75], ⟨15, true, (67689/500000)⟩⟩, ⟨.polynomial 3, [106, 101, 60, 13, 71], ⟨36, true, (21947/200000)⟩⟩, ⟨.polynomial 5, [110, 59, 107, 101, 70], ⟨38, true, (1239/12500)⟩⟩, ⟨.polynomial 7, [19, 91, 1, 94, 79], ⟨346, true, (62051/500000)⟩⟩, ⟨.polynomial 72, [93, 29, 61, 92, 35], ⟨138, true, (7493/62500)⟩⟩, ⟨.polynomial 73, [62, 92, 9, 30, 36], ⟨389, true, (11787/125000)⟩⟩, ⟨.polynomial 74, [20, 101, 109, 12, 84], ⟨457, true, (19991/200000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (19991/200000)⟩, ⟨389, true, (11787/125000)⟩, ⟨138, true, (7493/62500)⟩, ⟨346, true, (62051/500000)⟩, ⟨38, true, (1239/12500)⟩, ⟨36, true, (21947/200000)⟩, ⟨15, true, (67689/500000)⟩, ⟨28, true, (114239/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [22, 91, 54, 98, 43], ⟨14, true, (186009/1000000)⟩⟩, ⟨.polynomial 15, [23, 89, 109, 97, 80], ⟨139, true, (114087/1000000)⟩⟩, ⟨.polynomial 76, [19, 90, 110, 11, 81], ⟨189, true, (53721/500000)⟩⟩, ⟨.polynomial 77, [101, 51, 1, 94, 46], ⟨149, true, (7229/62500)⟩⟩, ⟨.polynomial 78, [23, 67, 111, 14, 22], ⟨16, true, (72939/500000)⟩⟩, ⟨.polynomial 79, [24, 50, 112, 13, 23], ⟨69, true, (28939/200000)⟩⟩, ⟨.polynomial 17, [10, 98, 115, 103, 86], ⟨358, true, (20479/200000)⟩⟩, ⟨.polynomial 18, [22, 60, 100, 31, 21, 117, 91], ⟨279, true, (62157/500000)⟩⟩]
def state14 : List Endpoint := [⟨279, true, (62157/500000)⟩, ⟨358, true, (20479/200000)⟩, ⟨69, true, (28939/200000)⟩, ⟨16, true, (72939/500000)⟩, ⟨149, true, (7229/62500)⟩, ⟨189, true, (53721/500000)⟩, ⟨139, true, (114087/1000000)⟩, ⟨14, true, (186009/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨279, true, (62157/500000)⟩, ⟨358, true, (20479/200000)⟩, ⟨69, true, (28939/200000)⟩, ⟨16, true, (72939/500000)⟩, ⟨149, true, (7229/62500)⟩, ⟨189, true, (53721/500000)⟩, ⟨139, true, (114087/1000000)⟩, ⟨14, true, (186009/1000000)⟩, ⟨457, true, (19991/200000)⟩, ⟨389, true, (11787/125000)⟩, ⟨138, true, (7493/62500)⟩, ⟨346, true, (62051/500000)⟩, ⟨38, true, (1239/12500)⟩, ⟨36, true, (21947/200000)⟩, ⟨15, true, (67689/500000)⟩, ⟨28, true, (114239/1000000)⟩, ⟨569, true, (141219/500000)⟩, ⟨156, true, (303131/1000000)⟩, ⟨247, true, (80443/250000)⟩, ⟨245, true, (376363/1000000)⟩, ⟨237, true, (81977/250000)⟩, ⟨89, true, (35137/100000)⟩, ⟨18, true, (347907/1000000)⟩, ⟨56, true, (321943/1000000)⟩, ⟨48, true, (323559/1000000)⟩, ⟨45, true, (78287/250000)⟩, ⟨25, true, (178367/500000)⟩, ⟨378, true, (98443/1000000)⟩, ⟨347, true, (171637/1000000)⟩, ⟨367, true, (112871/1000000)⟩, ⟨78, true, (379129/1000000)⟩, ⟨67, true, (135943/1000000)⟩, ⟨368, true, (1482/15625)⟩, ⟨126, true, (113979/1000000)⟩, ⟨578, true, (171119/1000000)⟩, ⟨478, true, (35237/250000)⟩, ⟨689, true, (62721/500000)⟩, ⟨37, false, (302457/500000)⟩, ⟨17, true, (30537/250000)⟩, ⟨259, true, (4384/15625)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨235, false, (747077/1000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨48, false, (360173/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 37, 40, 41, 49, 50, 53, 60, 62, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [76, 81, 63, 26, 18, 14, 54], ⟨127, true, (179833/1000000)⟩⟩, ⟨.polynomial 20, [71, 24, 68, 26, 12, 15, 58], ⟨146, true, (56591/250000)⟩⟩, ⟨.polynomial 21, [72, 83, 65, 85, 30, 16, 56], ⟨137, true, (190521/1000000)⟩⟩, ⟨.polynomial 22, [70, 83, 35, 17, 13, 26, 60], ⟨168, true, (33293/250000)⟩⟩, ⟨.polynomial 80, [78, 25, 20, 19, 43, 82, 54], ⟨269, true, (25993/250000)⟩⟩, ⟨.polynomial 23, [75, 83, 3, 17, 72, 29, 54], ⟨346, true, (128093/1000000)⟩⟩, ⟨.polynomial 24, [74, 84, 23, 18, 73, 86, 55], ⟨356, true, (183999/1000000)⟩⟩, ⟨.polynomial 28, [82, 4, 79, 77, 25, 74, 54], ⟨467, true, (17453/125000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (17453/125000)⟩, ⟨356, true, (183999/1000000)⟩, ⟨346, true, (128093/1000000)⟩, ⟨269, true, (25993/250000)⟩, ⟨168, true, (33293/250000)⟩, ⟨137, true, (190521/1000000)⟩, ⟨146, true, (56591/250000)⟩, ⟨127, true, (179833/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [34, 71, 81, 15, 89, 84, 50], ⟨27, true, (184467/1000000)⟩⟩, ⟨.polynomial 31, [23, 44, 31, 17, 89, 72, 49], ⟨47, true, (14433/100000)⟩⟩, ⟨.polynomial 32, [74, 48, 90, 73, 34, 72, 64], ⟨178, true, (38403/250000)⟩⟩, ⟨.polynomial 35, [2, 92, 84], ⟨25, true, (370467/1000000)⟩⟩, ⟨.polynomial 38, [25, 15, 79], ⟨13, true, (348613/1000000)⟩⟩, ⟨.polynomial 41, [3, 94, 21], ⟨45, true, (67457/200000)⟩⟩, ⟨.polynomial 44, [17, 92, 10], ⟨18, true, (7441/20000)⟩⟩, ⟨.polynomial 45, [93, 17, 51], ⟨89, true, (363137/1000000)⟩⟩]
def state16 : List Endpoint := [⟨89, true, (363137/1000000)⟩, ⟨18, true, (7441/20000)⟩, ⟨45, true, (67457/200000)⟩, ⟨13, true, (348613/1000000)⟩, ⟨25, true, (370467/1000000)⟩, ⟨178, true, (38403/250000)⟩, ⟨47, true, (14433/100000)⟩, ⟨27, true, (184467/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [91, 88, 8], ⟨247, true, (40703/125000)⟩⟩, ⟨.polynomial 49, [90, 16, 79], ⟨125, true, (365833/1000000)⟩⟩, ⟨.polynomial 50, [91, 18, 77], ⟨259, true, (155157/500000)⟩⟩, ⟨.polynomial 81, [27, 82, 81], ⟨145, true, (57191/200000)⟩⟩, ⟨.polynomial 51, [82, 54, 9], ⟨158, true, (417731/1000000)⟩⟩, ⟨.polynomial 53, [8, 58], ⟨17, true, (142473/1000000)⟩⟩, ⟨.polynomial 54, [38, 73], ⟨59, true, (1147/8000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [81, 96, 104, 14, 38, 73], ⟨78, false, (15129/25000)⟩⟩]
def state17 : List Endpoint := [⟨78, false, (15129/25000)⟩, ⟨59, true, (1147/8000)⟩, ⟨17, true, (142473/1000000)⟩, ⟨158, true, (417731/1000000)⟩, ⟨145, true, (57191/200000)⟩, ⟨259, true, (155157/500000)⟩, ⟨125, true, (365833/1000000)⟩, ⟨247, true, (40703/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [82, 97, 105, 15, 10, 43], ⟨457, true, (51727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [82, 18, 48, 38, 12, 39], ⟨16, true, (145929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 19, 49, 39, 105, 32, 87], ⟨169, true, (20159/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [83, 94, 1, 40, 107, 28, 6], ⟨568, true, (119703/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [84, 95, 2, 41, 58, 55, 17], ⟨678, true, (36901/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 96, 3, 42, 13, 38, 34], ⟨689, true, (134723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [67, 59, 61, 43, 54, 99, 65], ⟨468, true, (72359/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [85, 6, 112, 21, 110, 35, 92], ⟨179, true, (48027/500000)⟩⟩]
def state18 : List Endpoint := [⟨179, true, (48027/500000)⟩, ⟨468, true, (72359/500000)⟩, ⟨689, true, (134723/1000000)⟩, ⟨678, true, (36901/250000)⟩, ⟨568, true, (119703/500000)⟩, ⟨169, true, (20159/200000)⟩, ⟨16, true, (145929/1000000)⟩, ⟨457, true, (51727/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨179, true, (48027/500000)⟩, ⟨468, true, (72359/500000)⟩, ⟨689, true, (134723/1000000)⟩, ⟨678, true, (36901/250000)⟩, ⟨568, true, (119703/500000)⟩, ⟨169, true, (20159/200000)⟩, ⟨457, true, (51727/500000)⟩, ⟨78, false, (15129/25000)⟩, ⟨59, true, (1147/8000)⟩, ⟨17, true, (142473/1000000)⟩, ⟨145, true, (57191/200000)⟩, ⟨259, true, (155157/500000)⟩, ⟨125, true, (365833/1000000)⟩, ⟨247, true, (40703/125000)⟩, ⟨89, true, (363137/1000000)⟩, ⟨18, true, (7441/20000)⟩, ⟨13, true, (348613/1000000)⟩, ⟨25, true, (370467/1000000)⟩, ⟨178, true, (38403/250000)⟩, ⟨47, true, (14433/100000)⟩, ⟨356, true, (183999/1000000)⟩, ⟨346, true, (128093/1000000)⟩, ⟨269, true, (25993/250000)⟩, ⟨168, true, (33293/250000)⟩, ⟨146, true, (56591/250000)⟩, ⟨279, true, (62157/500000)⟩, ⟨358, true, (20479/200000)⟩, ⟨138, true, (7493/62500)⟩, ⟨38, true, (1239/12500)⟩, ⟨15, true, (67689/500000)⟩, ⟨156, true, (303131/1000000)⟩, ⟨245, true, (376363/1000000)⟩, ⟨237, true, (81977/250000)⟩, ⟨56, true, (321943/1000000)⟩, ⟨48, true, (323559/1000000)⟩, ⟨347, true, (171637/1000000)⟩, ⟨67, true, (135943/1000000)⟩, ⟨126, true, (113979/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨235, false, (747077/1000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨48, false, (360173/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 30, 32, 33, 42, 44, 46, 49, 51, 52, 55, 56, 60, 63, 65, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [50, 59, 36, 80, 82, 20], ⟨357, true, (162111/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [51, 60, 37, 81, 17, 44, 67], ⟨137, false, (467759/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 61, 38, 82, 36, 65, 3], ⟨478, true, (72559/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [53, 62, 39, 83, 82, 7], ⟨578, true, (172341/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [53, 8, 81, 37, 86, 32], ⟨36, true, (110159/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [54, 9, 82, 38, 34, 20], ⟨16, true, (75589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [55, 10, 83, 39, 14, 20], ⟨69, true, (148751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [56, 11, 84, 40, 63, 33], ⟨356, false, (420523/1000000)⟩⟩]
def state19 : List Endpoint := [⟨356, false, (420523/1000000)⟩, ⟨69, true, (148751/1000000)⟩, ⟨16, true, (75589/500000)⟩, ⟨36, true, (110159/1000000)⟩, ⟨578, true, (172341/1000000)⟩, ⟨478, true, (72559/500000)⟩, ⟨137, false, (467759/1000000)⟩, ⟨357, true, (162111/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 11, 85, 44, 92, 40, 84], ⟨236, true, (1291/10000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [55, 75, 46, 0, 40, 79, 19], ⟨456, true, (195219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [56, 76, 47, 1, 23, 45, 72], ⟨467, true, (69889/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 77, 48, 2, 36, 75, 11], ⟨679, true, (19611/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 2, 85, 86, 87, 24], ⟨126, true, (117927/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 37, 0, 87, 89, 81, 40], ⟨368, true, (23967/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 72, 78, 13, 80, 44, 19], ⟨167, true, (120849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [56, 76, 77, 21, 96, 48, 9], ⟨67, true, (144499/1000000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (144499/1000000)⟩, ⟨167, true, (120849/1000000)⟩, ⟨368, true, (23967/250000)⟩, ⟨126, true, (117927/1000000)⟩, ⟨679, true, (19611/200000)⟩, ⟨467, true, (69889/500000)⟩, ⟨456, true, (195219/1000000)⟩, ⟨236, true, (1291/10000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [57, 77, 78, 22, 37, 36, 82], ⟨367, true, (115113/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [58, 78, 79, 23, 18, 21, 40], ⟨678, true, (153827/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [58, 3, 77, 79, 88, 87, 39], ⟨347, true, (177809/1000000)⟩⟩, ⟨.polynomial 57, [14, 13, 85], ⟨13, true, (354337/1000000)⟩⟩, ⟨.polynomial 58, [39, 100, 26], ⟨45, true, (21299/62500)⟩⟩, ⟨.polynomial 59, [102, 98, 22], ⟨48, true, (165359/500000)⟩⟩, ⟨.polynomial 60, [102, 6, 81], ⟨56, true, (330499/1000000)⟩⟩, ⟨.polynomial 61, [72, 0, 100], ⟨568, false, (452081/1000000)⟩⟩]
def state21 : List Endpoint := [⟨568, false, (452081/1000000)⟩, ⟨56, true, (330499/1000000)⟩, ⟨48, true, (165359/500000)⟩, ⟨45, true, (21299/62500)⟩, ⟨13, true, (354337/1000000)⟩, ⟨347, true, (177809/1000000)⟩, ⟨678, true, (153827/1000000)⟩, ⟨367, true, (115113/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 62, [18, 101, 47], ⟨18, true, (7547/20000)⟩⟩, ⟨.polynomial 63, [102, 18, 27], ⟨89, true, (188237/500000)⟩⟩, ⟨.polynomial 64, [17, 97, 9], ⟨237, true, (337213/1000000)⟩⟩, ⟨.polynomial 65, [18, 49, 92], ⟨239, true, (40759/125000)⟩⟩, ⟨.polynomial 1, [102, 101, 18], ⟨245, true, (381219/1000000)⟩⟩, ⟨.polynomial 66, [103, 100, 18], ⟨247, true, (162889/500000)⟩⟩, ⟨.polynomial 67, [29, 94, 88], ⟨359, true, (348111/1000000)⟩⟩, ⟨.polynomial 68, [92, 90, 16], ⟨156, true, (306849/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (306849/1000000)⟩, ⟨359, true, (348111/1000000)⟩, ⟨247, true, (162889/500000)⟩, ⟨245, true, (381219/1000000)⟩, ⟨239, true, (40759/125000)⟩, ⟨237, true, (337213/1000000)⟩, ⟨89, true, (188237/500000)⟩, ⟨18, true, (7547/20000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨156, true, (306849/1000000)⟩, ⟨359, true, (348111/1000000)⟩, ⟨247, true, (162889/500000)⟩, ⟨245, true, (381219/1000000)⟩, ⟨239, true, (40759/125000)⟩, ⟨237, true, (337213/1000000)⟩, ⟨89, true, (188237/500000)⟩, ⟨18, true, (7547/20000)⟩, ⟨568, false, (452081/1000000)⟩, ⟨56, true, (330499/1000000)⟩, ⟨48, true, (165359/500000)⟩, ⟨45, true, (21299/62500)⟩, ⟨13, true, (354337/1000000)⟩, ⟨347, true, (177809/1000000)⟩, ⟨678, true, (153827/1000000)⟩, ⟨367, true, (115113/1000000)⟩, ⟨67, true, (144499/1000000)⟩, ⟨368, true, (23967/250000)⟩, ⟨679, true, (19611/200000)⟩, ⟨356, false, (420523/1000000)⟩, ⟨578, true, (172341/1000000)⟩, ⟨478, true, (72559/500000)⟩, ⟨137, false, (467759/1000000)⟩, ⟨179, true, (48027/500000)⟩, ⟨689, true, (134723/1000000)⟩, ⟨59, true, (1147/8000)⟩, ⟨17, true, (142473/1000000)⟩, ⟨259, true, (155157/500000)⟩, ⟨125, true, (365833/1000000)⟩, ⟨25, true, (370467/1000000)⟩, ⟨178, true, (38403/250000)⟩, ⟨346, true, (128093/1000000)⟩, ⟨168, true, (33293/250000)⟩, ⟨358, true, (20479/200000)⟩, ⟨38, true, (1239/12500)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨235, false, (747077/1000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨48, false, (360173/500000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 24, 28, 29, 30, 32, 34, 40, 41, 43, 44, 49, 50, 53, 55, 58, 60, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 69, [57, 20, 30], ⟨158, true, (418953/1000000)⟩⟩, ⟨.polynomial 70, [56, 55, 19], ⟨569, true, (56811/200000)⟩⟩, ⟨.polynomial 71, [82, 77, 31, 36, 54], ⟨28, true, (58137/500000)⟩⟩, ⟨.polynomial 2, [81, 77, 15, 28, 53], ⟨15, true, (17463/125000)⟩⟩, ⟨.polynomial 3, [82, 77, 38, 13, 49], ⟨36, true, (111127/1000000)⟩⟩, ⟨.polynomial 82, [14, 11, 30, 78, 50], ⟨69, true, (157333/1000000)⟩⟩, ⟨.polynomial 5, [86, 39, 84, 78, 49], ⟨38, true, (99139/1000000)⟩⟩, ⟨.polynomial 72, [70, 24, 40, 69, 26], ⟨138, true, (129553/1000000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (129553/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨69, true, (157333/1000000)⟩, ⟨36, true, (111127/1000000)⟩, ⟨15, true, (17463/125000)⟩, ⟨28, true, (58137/500000)⟩, ⟨569, true, (56811/200000)⟩, ⟨158, true, (418953/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 73, [41, 69, 9, 25, 27], ⟨389, true, (25501/250000)⟩⟩, ⟨.polynomial 74, [20, 77, 85, 12, 62], ⟨457, true, (52333/500000)⟩⟩, ⟨.polynomial 75, [22, 68, 36, 75, 32], ⟨14, true, (213513/1000000)⟩⟩, ⟨.polynomial 15, [23, 67, 85, 74, 58], ⟨139, true, (2341/20000)⟩⟩, ⟨.polynomial 76, [19, 68, 86, 11, 59], ⟨189, true, (56607/500000)⟩⟩, ⟨.polynomial 77, [78, 36, 1, 71, 35], ⟨149, true, (29931/250000)⟩⟩, ⟨.polynomial 78, [23, 46, 87, 14, 22], ⟨16, true, (1003/6250)⟩⟩, ⟨.polynomial 17, [8, 74, 90, 79, 63], ⟨358, true, (102397/1000000)⟩⟩]
def state24 : List Endpoint := [⟨358, true, (102397/1000000)⟩, ⟨16, true, (1003/6250)⟩, ⟨149, true, (29931/250000)⟩, ⟨189, true, (56607/500000)⟩, ⟨139, true, (2341/20000)⟩, ⟨14, true, (213513/1000000)⟩, ⟨457, true, (52333/500000)⟩, ⟨389, true, (25501/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [21, 41, 76, 45, 20, 92, 68], ⟨279, true, (16237/125000)⟩⟩, ⟨.polynomial 19, [88, 93, 75, 46, 19, 13, 66], ⟨127, true, (2883/15625)⟩⟩, ⟨.polynomial 20, [83, 27, 80, 29, 49, 14, 70], ⟨146, true, (117593/500000)⟩⟩, ⟨.polynomial 21, [84, 95, 77, 97, 32, 15, 68], ⟨137, true, (192847/1000000)⟩⟩, ⟨.polynomial 22, [82, 95, 37, 16, 12, 29, 72], ⟨168, true, (34663/250000)⟩⟩, ⟨.polynomial 83, [49, 94, 21, 18, 90, 28, 66], ⟨126, true, (59843/500000)⟩⟩, ⟨.polynomial 80, [91, 28, 20, 19, 49, 95, 67], ⟨269, true, (110669/1000000)⟩⟩, ⟨.polynomial 23, [88, 96, 4, 16, 85, 33, 67], ⟨346, true, (2603/20000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (2603/20000)⟩, ⟨269, true, (110669/1000000)⟩, ⟨126, true, (59843/500000)⟩, ⟨168, true, (34663/250000)⟩, ⟨137, true, (192847/1000000)⟩, ⟨146, true, (117593/500000)⟩, ⟨127, true, (2883/15625)⟩, ⟨279, true, (16237/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [87, 97, 24, 17, 86, 99, 68], ⟨356, true, (92249/500000)⟩⟩, ⟨.polynomial 28, [95, 5, 92, 90, 27, 87, 67], ⟨467, true, (35131/250000)⟩⟩, ⟨.polynomial 29, [55, 84, 94, 15, 102, 97, 64], ⟨27, true, (95849/500000)⟩⟩, ⟨.polynomial 31, [23, 48, 34, 17, 102, 85, 63], ⟨47, true, (75769/500000)⟩⟩, ⟨.polynomial 32, [87, 54, 103, 86, 38, 85, 77], ⟨178, true, (157317/1000000)⟩⟩, ⟨.polynomial 35, [2, 105, 97], ⟨25, true, (188849/500000)⟩⟩, ⟨.polynomial 38, [25, 15, 92], ⟨13, true, (364607/1000000)⟩⟩, ⟨.polynomial 41, [3, 107, 21], ⟨45, true, (87301/250000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (87301/250000)⟩, ⟨13, true, (364607/1000000)⟩, ⟨25, true, (188849/500000)⟩, ⟨178, true, (157317/1000000)⟩, ⟨47, true, (75769/500000)⟩, ⟨27, true, (95849/500000)⟩, ⟨467, true, (35131/250000)⟩, ⟨356, true, (92249/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 44, [17, 105, 11], ⟨18, true, (98033/250000)⟩⟩, ⟨.polynomial 45, [106, 27, 57], ⟨89, true, (12033/31250)⟩⟩, ⟨.polynomial 48, [104, 101, 8], ⟨247, true, (81631/250000)⟩⟩, ⟨.polynomial 49, [103, 17, 92], ⟨125, true, (23157/62500)⟩⟩, ⟨.polynomial 50, [104, 19, 90], ⟨259, true, (39487/125000)⟩⟩, ⟨.polynomial 81, [27, 95, 94], ⟨145, true, (145333/500000)⟩⟩, ⟨.polynomial 51, [95, 58, 9], ⟨158, true, (211329/500000)⟩⟩, ⟨.polynomial 53, [8, 74], ⟨17, true, (149009/1000000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (149009/1000000)⟩, ⟨158, true, (211329/500000)⟩, ⟨145, true, (145333/500000)⟩, ⟨259, true, (39487/125000)⟩, ⟨125, true, (23157/62500)⟩, ⟨247, true, (81631/250000)⟩, ⟨89, true, (12033/31250)⟩, ⟨18, true, (98033/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨17, true, (149009/1000000)⟩, ⟨158, true, (211329/500000)⟩, ⟨145, true, (145333/500000)⟩, ⟨259, true, (39487/125000)⟩, ⟨125, true, (23157/62500)⟩, ⟨247, true, (81631/250000)⟩, ⟨89, true, (12033/31250)⟩, ⟨18, true, (98033/250000)⟩, ⟨45, true, (87301/250000)⟩, ⟨13, true, (364607/1000000)⟩, ⟨25, true, (188849/500000)⟩, ⟨178, true, (157317/1000000)⟩, ⟨47, true, (75769/500000)⟩, ⟨27, true, (95849/500000)⟩, ⟨356, true, (92249/500000)⟩, ⟨346, true, (2603/20000)⟩, ⟨269, true, (110669/1000000)⟩, ⟨126, true, (59843/500000)⟩, ⟨168, true, (34663/250000)⟩, ⟨146, true, (117593/500000)⟩, ⟨279, true, (16237/125000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨16, true, (1003/6250)⟩, ⟨149, true, (29931/250000)⟩, ⟨189, true, (56607/500000)⟩, ⟨139, true, (2341/20000)⟩, ⟨389, true, (25501/250000)⟩, ⟨138, true, (129553/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨36, true, (111127/1000000)⟩, ⟨15, true, (17463/125000)⟩, ⟨28, true, (58137/500000)⟩, ⟨569, true, (56811/200000)⟩, ⟨156, true, (306849/1000000)⟩, ⟨245, true, (381219/1000000)⟩, ⟨237, true, (337213/1000000)⟩, ⟨56, true, (330499/1000000)⟩, ⟨48, true, (165359/500000)⟩, ⟨347, true, (177809/1000000)⟩, ⟨678, true, (153827/1000000)⟩, ⟨367, true, (115113/1000000)⟩, ⟨67, true, (144499/1000000)⟩, ⟨478, true, (72559/500000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 36, 37, 38, 40, 43, 45, 49, 50, 53, 54, 55, 56, 61, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 54, [32, 53], ⟨59, true, (28839/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [60, 75, 83, 14, 32, 53], ⟨78, false, (120973/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [61, 76, 84, 15, 10, 36], ⟨457, true, (52943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 17, 39, 32, 83, 28, 65], ⟨169, true, (51063/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [61, 72, 26, 33, 85, 25, 5], ⟨568, true, (60229/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [62, 73, 27, 34, 11, 31, 29], ⟨689, true, (144151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [49, 46, 47, 35, 43, 76, 48], ⟨468, true, (147811/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 4, 89, 19, 87, 30, 69], ⟨179, true, (96601/1000000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (96601/1000000)⟩, ⟨468, true, (147811/1000000)⟩, ⟨689, true, (144151/1000000)⟩, ⟨568, true, (60229/250000)⟩, ⟨169, true, (51063/500000)⟩, ⟨457, true, (52943/500000)⟩, ⟨78, false, (120973/200000)⟩, ⟨59, true, (28839/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [61, 69, 49, 90, 92, 22], ⟨357, true, (162203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [62, 70, 50, 91, 18, 57, 77], ⟨137, false, (232403/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [63, 71, 51, 92, 47, 75, 3], ⟨478, true, (147011/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 72, 52, 93, 92, 6], ⟨578, true, (8631/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [64, 7, 91, 48, 96, 40], ⟨36, true, (55567/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [65, 8, 92, 49, 43, 20], ⟨16, true, (81427/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 9, 93, 50, 13, 20], ⟨69, true, (8033/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [67, 10, 94, 51, 73, 36], ⟨356, false, (102753/250000)⟩⟩]
def state29 : List Endpoint := [⟨356, false, (102753/250000)⟩, ⟨69, true, (8033/50000)⟩, ⟨16, true, (81427/500000)⟩, ⟨36, true, (55567/500000)⟩, ⟨578, true, (8631/50000)⟩, ⟨478, true, (147011/1000000)⟩, ⟨137, false, (232403/500000)⟩, ⟨357, true, (162203/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 55, 95, 57, 102, 51, 94], ⟨236, true, (32637/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [67, 85, 34, 0, 51, 89, 19], ⟨456, true, (197197/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [68, 86, 35, 1, 23, 56, 82], ⟨467, true, (70861/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 87, 36, 2, 39, 85, 11], ⟨679, true, (24741/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 39, 37, 96, 98, 90, 47], ⟨368, true, (96899/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [68, 81, 87, 12, 89, 54, 17], ⟨167, true, (60801/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [68, 85, 86, 19, 105, 58, 8], ⟨67, true, (74299/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [69, 86, 87, 20, 38, 37, 91], ⟨367, true, (115561/1000000)⟩⟩]
def state30 : List Endpoint := [⟨367, true, (115561/1000000)⟩, ⟨67, true, (74299/500000)⟩, ⟨167, true, (60801/500000)⟩, ⟨368, true, (96899/1000000)⟩, ⟨679, true, (24741/250000)⟩, ⟨467, true, (70861/500000)⟩, ⟨456, true, (197197/1000000)⟩, ⟨236, true, (32637/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨367, true, (115561/1000000)⟩, ⟨67, true, (74299/500000)⟩, ⟨167, true, (60801/500000)⟩, ⟨368, true, (96899/1000000)⟩, ⟨679, true, (24741/250000)⟩, ⟨467, true, (70861/500000)⟩, ⟨456, true, (197197/1000000)⟩, ⟨236, true, (32637/250000)⟩, ⟨356, false, (102753/250000)⟩, ⟨69, true, (8033/50000)⟩, ⟨16, true, (81427/500000)⟩, ⟨36, true, (55567/500000)⟩, ⟨578, true, (8631/50000)⟩, ⟨478, true, (147011/1000000)⟩, ⟨137, false, (232403/500000)⟩, ⟨357, true, (162203/1000000)⟩, ⟨179, true, (96601/1000000)⟩, ⟨468, true, (147811/1000000)⟩, ⟨689, true, (144151/1000000)⟩, ⟨568, true, (60229/250000)⟩, ⟨457, true, (52943/500000)⟩, ⟨59, true, (28839/200000)⟩, ⟨17, true, (149009/1000000)⟩, ⟨259, true, (39487/125000)⟩, ⟨125, true, (23157/62500)⟩, ⟨25, true, (188849/500000)⟩, ⟨178, true, (157317/1000000)⟩, ⟨47, true, (75769/500000)⟩, ⟨346, true, (2603/20000)⟩, ⟨269, true, (110669/1000000)⟩, ⟨168, true, (34663/250000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 27, 28, 34, 35, 36, 39, 40, 42, 45, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [36, 53, 54, 20, 17, 19, 30], ⟨678, true, (9887/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [36, 3, 52, 54, 63, 62, 29], ⟨347, true, (35727/200000)⟩⟩, ⟨.polynomial 57, [13, 12, 60], ⟨13, true, (91747/250000)⟩⟩, ⟨.polynomial 58, [30, 75, 23], ⟨45, true, (43803/125000)⟩⟩, ⟨.polynomial 59, [77, 73, 21], ⟨48, true, (333811/1000000)⟩⟩, ⟨.polynomial 60, [77, 6, 56], ⟨56, true, (167299/500000)⟩⟩, ⟨.polynomial 61, [48, 0, 75], ⟨568, false, (223991/500000)⟩⟩, ⟨.polynomial 62, [17, 76, 37], ⟨18, true, (197253/500000)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (197253/500000)⟩, ⟨568, false, (223991/500000)⟩, ⟨56, true, (167299/500000)⟩, ⟨48, true, (333811/1000000)⟩, ⟨45, true, (43803/125000)⟩, ⟨13, true, (91747/250000)⟩, ⟨347, true, (35727/200000)⟩, ⟨678, true, (9887/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 63, [77, 17, 26], ⟨89, true, (397811/1000000)⟩⟩, ⟨.polynomial 64, [16, 72, 9], ⟨237, true, (339109/1000000)⟩⟩, ⟨.polynomial 65, [17, 39, 67], ⟨239, true, (334217/1000000)⟩⟩, ⟨.polynomial 1, [77, 76, 17], ⟨245, true, (383197/1000000)⟩⟩, ⟨.polynomial 66, [78, 75, 17], ⟨247, true, (163861/500000)⟩⟩, ⟨.polynomial 67, [28, 69, 63], ⟨359, true, (348203/1000000)⟩⟩, ⟨.polynomial 68, [67, 65, 16], ⟨156, true, (153801/500000)⟩⟩, ⟨.polynomial 69, [68, 27, 41], ⟨158, true, (422937/1000000)⟩⟩]
def state32 : List Endpoint := [⟨158, true, (422937/1000000)⟩, ⟨156, true, (153801/500000)⟩, ⟨359, true, (348203/1000000)⟩, ⟨247, true, (163861/500000)⟩, ⟨245, true, (383197/1000000)⟩, ⟨239, true, (334217/1000000)⟩, ⟨237, true, (339109/1000000)⟩, ⟨89, true, (397811/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [67, 66, 20], ⟨569, true, (71241/250000)⟩⟩, ⟨.polynomial 71, [93, 88, 42, 49, 65], ⟨28, true, (23421/200000)⟩⟩, ⟨.polynomial 2, [92, 88, 15, 39, 64], ⟨15, true, (28453/200000)⟩⟩, ⟨.polynomial 3, [93, 88, 51, 13, 61], ⟨36, true, (55799/500000)⟩⟩, ⟨.polynomial 82, [14, 11, 41, 89, 62], ⟨69, true, (167337/1000000)⟩⟩, ⟨.polynomial 72, [80, 24, 52, 79, 29], ⟨138, true, (133727/1000000)⟩⟩, ⟨.polynomial 73, [53, 79, 8, 25, 30], ⟨389, true, (5263/50000)⟩⟩, ⟨.polynomial 74, [19, 87, 95, 11, 72], ⟨457, true, (2127/20000)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (2127/20000)⟩, ⟨389, true, (5263/50000)⟩, ⟨138, true, (133727/1000000)⟩, ⟨69, true, (167337/1000000)⟩, ⟨36, true, (55799/500000)⟩, ⟨15, true, (28453/200000)⟩, ⟨28, true, (23421/200000)⟩, ⟨569, true, (71241/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 75, [21, 78, 46, 85, 38], ⟨14, true, (112003/500000)⟩⟩, ⟨.polynomial 15, [22, 77, 95, 84, 69], ⟨139, true, (118849/1000000)⟩⟩, ⟨.polynomial 76, [18, 78, 96, 10, 70], ⟨189, true, (5811/50000)⟩⟩, ⟨.polynomial 77, [88, 43, 1, 81, 41], ⟨149, true, (121397/1000000)⟩⟩, ⟨.polynomial 78, [22, 58, 97, 13, 21], ⟨16, true, (20927/125000)⟩⟩, ⟨.polynomial 18, [19, 50, 85, 54, 18, 101, 77], ⟨279, true, (132169/1000000)⟩⟩, ⟨.polynomial 19, [97, 102, 84, 55, 17, 11, 75], ⟨127, true, (187097/1000000)⟩⟩, ⟨.polynomial 20, [92, 25, 89, 27, 59, 12, 79], ⟨146, true, (239139/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (239139/1000000)⟩, ⟨127, true, (187097/1000000)⟩, ⟨279, true, (132169/1000000)⟩, ⟨16, true, (20927/125000)⟩, ⟨149, true, (121397/1000000)⟩, ⟨189, true, (5811/50000)⟩, ⟨139, true, (118849/1000000)⟩, ⟨14, true, (112003/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [90, 103, 35, 13, 10, 26, 80], ⟨168, true, (35329/250000)⟩⟩, ⟨.polynomial 83, [57, 102, 18, 15, 98, 25, 75], ⟨126, true, (122397/1000000)⟩⟩, ⟨.polynomial 80, [99, 25, 17, 16, 57, 103, 76], ⟨269, true, (113919/1000000)⟩⟩, ⟨.polynomial 23, [96, 104, 3, 67, 93, 30, 76], ⟨346, true, (26211/200000)⟩⟩, ⟨.polynomial 24, [95, 105, 21, 68, 94, 107, 77], ⟨356, true, (184597/1000000)⟩⟩, ⟨.polynomial 29, [62, 91, 101, 12, 109, 104, 73], ⟨27, true, (194807/1000000)⟩⟩, ⟨.polynomial 31, [19, 51, 30, 14, 109, 92, 72], ⟨47, true, (77659/500000)⟩⟩, ⟨.polynomial 32, [94, 61, 110, 93, 34, 92, 84], ⟨178, true, (79307/500000)⟩⟩]
def state35 : List Endpoint := [⟨178, true, (79307/500000)⟩, ⟨47, true, (77659/500000)⟩, ⟨27, true, (194807/1000000)⟩, ⟨356, true, (184597/1000000)⟩, ⟨346, true, (26211/200000)⟩, ⟨269, true, (113919/1000000)⟩, ⟨126, true, (122397/1000000)⟩, ⟨168, true, (35329/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨178, true, (79307/500000)⟩, ⟨47, true, (77659/500000)⟩, ⟨27, true, (194807/1000000)⟩, ⟨356, true, (184597/1000000)⟩, ⟨346, true, (26211/200000)⟩, ⟨269, true, (113919/1000000)⟩, ⟨126, true, (122397/1000000)⟩, ⟨168, true, (35329/250000)⟩, ⟨146, true, (239139/1000000)⟩, ⟨127, true, (187097/1000000)⟩, ⟨279, true, (132169/1000000)⟩, ⟨16, true, (20927/125000)⟩, ⟨149, true, (121397/1000000)⟩, ⟨189, true, (5811/50000)⟩, ⟨139, true, (118849/1000000)⟩, ⟨457, true, (2127/20000)⟩, ⟨389, true, (5263/50000)⟩, ⟨138, true, (133727/1000000)⟩, ⟨69, true, (167337/1000000)⟩, ⟨36, true, (55799/500000)⟩, ⟨15, true, (28453/200000)⟩, ⟨28, true, (23421/200000)⟩, ⟨569, true, (71241/250000)⟩, ⟨156, true, (153801/500000)⟩, ⟨247, true, (163861/500000)⟩, ⟨245, true, (383197/1000000)⟩, ⟨237, true, (339109/1000000)⟩, ⟨56, true, (167299/500000)⟩, ⟨48, true, (333811/1000000)⟩, ⟨347, true, (35727/200000)⟩, ⟨678, true, (9887/62500)⟩, ⟨367, true, (115561/1000000)⟩, ⟨67, true, (74299/500000)⟩, ⟨578, true, (8631/50000)⟩, ⟨478, true, (147011/1000000)⟩, ⟨689, true, (144151/1000000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 34, 35, 38, 39, 40, 41, 52, 53, 58, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [2, 77, 69], ⟨25, true, (380807/1000000)⟩⟩, ⟨.polynomial 38, [20, 12, 64], ⟨13, true, (186007/500000)⟩⟩, ⟨.polynomial 41, [3, 79, 17], ⟨45, true, (88667/250000)⟩⟩, ⟨.polynomial 44, [14, 77, 10], ⟨18, true, (100433/250000)⟩⟩, ⟨.polynomial 45, [78, 22, 39], ⟨89, true, (50561/125000)⟩⟩, ⟨.polynomial 49, [74, 14, 63], ⟨125, true, (373097/1000000)⟩⟩, ⟨.polynomial 50, [75, 16, 61], ⟨259, true, (318169/1000000)⟩⟩, ⟨.polynomial 81, [22, 66, 65], ⟨145, true, (5847/20000)⟩⟩]
def state36 : List Endpoint := [⟨145, true, (5847/20000)⟩, ⟨259, true, (318169/1000000)⟩, ⟨125, true, (373097/1000000)⟩, ⟨89, true, (50561/125000)⟩, ⟨18, true, (100433/250000)⟩, ⟨45, true, (88667/250000)⟩, ⟨13, true, (186007/500000)⟩, ⟨25, true, (380807/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [66, 41, 8], ⟨158, true, (212117/500000)⟩⟩, ⟨.polynomial 53, [7, 47], ⟨17, true, (38009/250000)⟩⟩, ⟨.polynomial 54, [32, 58], ⟨59, true, (144657/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [65, 80, 88, 13, 32, 58], ⟨78, false, (120949/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [66, 81, 89, 14, 9, 37], ⟨457, true, (21393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 16, 40, 32, 88, 27, 70], ⟨169, true, (102931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [66, 77, 25, 33, 90, 50, 5], ⟨568, true, (48283/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 78, 26, 34, 10, 31, 28], ⟨689, true, (18709/125000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (18709/125000)⟩, ⟨568, true, (48283/200000)⟩, ⟨169, true, (102931/1000000)⟩, ⟨457, true, (21393/200000)⟩, ⟨78, false, (120949/200000)⟩, ⟨59, true, (144657/1000000)⟩, ⟨17, true, (38009/250000)⟩, ⟨158, true, (212117/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [54, 47, 48, 35, 44, 81, 50], ⟨468, true, (18621/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [67, 4, 94, 18, 92, 29, 74], ⟨179, true, (96827/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [66, 74, 50, 95, 97, 21], ⟨357, true, (162221/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [67, 75, 51, 96, 17, 62, 82], ⟨137, false, (231719/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [68, 76, 52, 97, 48, 80, 3], ⟨478, true, (36949/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [69, 77, 53, 98, 97, 6], ⟨578, true, (21589/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [69, 7, 96, 49, 42, 18], ⟨16, true, (16863/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [70, 8, 97, 50, 12, 18], ⟨69, true, (169937/1000000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (169937/1000000)⟩, ⟨16, true, (16863/100000)⟩, ⟨578, true, (21589/125000)⟩, ⟨478, true, (36949/250000)⟩, ⟨137, false, (231719/500000)⟩, ⟨357, true, (162221/1000000)⟩, ⟨179, true, (96827/1000000)⟩, ⟨468, true, (18621/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [71, 9, 98, 51, 77, 60], ⟨356, false, (81291/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 55, 99, 57, 106, 51, 98], ⟨236, true, (130847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [71, 89, 32, 0, 51, 93, 18], ⟨456, true, (197889/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [72, 90, 33, 1, 51, 56, 86], ⟨467, true, (71199/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 91, 34, 2, 38, 89, 10], ⟨679, true, (49667/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [73, 37, 35, 100, 102, 94, 46], ⟨368, true, (19469/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [72, 85, 91, 11, 93, 53, 16], ⟨167, true, (121871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 89, 90, 18, 109, 58, 8], ⟨67, true, (4707/31250)⟩⟩]
def state39 : List Endpoint := [⟨67, true, (4707/31250)⟩, ⟨167, true, (121871/1000000)⟩, ⟨368, true, (19469/200000)⟩, ⟨679, true, (49667/500000)⟩, ⟨467, true, (71199/500000)⟩, ⟨456, true, (197889/1000000)⟩, ⟨236, true, (130847/1000000)⟩, ⟨356, false, (81291/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨67, true, (4707/31250)⟩, ⟨167, true, (121871/1000000)⟩, ⟨368, true, (19469/200000)⟩, ⟨679, true, (49667/500000)⟩, ⟨467, true, (71199/500000)⟩, ⟨456, true, (197889/1000000)⟩, ⟨236, true, (130847/1000000)⟩, ⟨356, false, (81291/200000)⟩, ⟨69, true, (169937/1000000)⟩, ⟨16, true, (16863/100000)⟩, ⟨578, true, (21589/125000)⟩, ⟨478, true, (36949/250000)⟩, ⟨137, false, (231719/500000)⟩, ⟨357, true, (162221/1000000)⟩, ⟨179, true, (96827/1000000)⟩, ⟨468, true, (18621/125000)⟩, ⟨689, true, (18709/125000)⟩, ⟨568, true, (48283/200000)⟩, ⟨457, true, (21393/200000)⟩, ⟨59, true, (144657/1000000)⟩, ⟨17, true, (38009/250000)⟩, ⟨259, true, (318169/1000000)⟩, ⟨125, true, (373097/1000000)⟩, ⟨25, true, (380807/1000000)⟩, ⟨178, true, (79307/500000)⟩, ⟨47, true, (77659/500000)⟩, ⟨356, true, (184597/1000000)⟩, ⟨346, true, (26211/200000)⟩, ⟨269, true, (113919/1000000)⟩, ⟨168, true, (35329/250000)⟩, ⟨36, true, (55799/500000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 25, 26, 31, 32, 33, 35, 36, 37, 39, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [36, 53, 54, 18, 27, 26, 58], ⟨367, true, (115737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [37, 54, 55, 19, 16, 18, 30], ⟨678, true, (40053/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [37, 3, 53, 55, 64, 63, 29], ⟨347, true, (89383/500000)⟩⟩, ⟨.polynomial 57, [33, 12, 61], ⟨13, true, (93307/250000)⟩⟩, ⟨.polynomial 58, [29, 76, 22], ⟨45, true, (355283/1000000)⟩⟩, ⟨.polynomial 59, [78, 74, 20], ⟨48, true, (41871/125000)⟩⟩, ⟨.polynomial 60, [78, 6, 57], ⟨56, true, (21039/62500)⟩⟩, ⟨.polynomial 61, [49, 0, 76], ⟨568, false, (111489/250000)⟩⟩]
def state40 : List Endpoint := [⟨568, false, (111489/250000)⟩, ⟨56, true, (21039/62500)⟩, ⟨48, true, (41871/125000)⟩, ⟨45, true, (355283/1000000)⟩, ⟨13, true, (93307/250000)⟩, ⟨347, true, (89383/500000)⟩, ⟨678, true, (40053/250000)⟩, ⟨367, true, (115737/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 62, [17, 77, 37], ⟨18, true, (201473/500000)⟩⟩, ⟨.polynomial 63, [78, 17, 25], ⟨89, true, (412609/1000000)⟩⟩, ⟨.polynomial 64, [16, 73, 9], ⟨237, true, (5306/15625)⟩⟩, ⟨.polynomial 65, [17, 39, 68], ⟨239, true, (168883/500000)⟩⟩, ⟨.polynomial 1, [78, 77, 17], ⟨245, true, (383889/1000000)⟩⟩, ⟨.polynomial 66, [79, 76, 17], ⟨247, true, (164199/500000)⟩⟩, ⟨.polynomial 67, [27, 70, 64], ⟨359, true, (348221/1000000)⟩⟩, ⟨.polynomial 68, [68, 66, 16], ⟨156, true, (307871/1000000)⟩⟩]
def state41 : List Endpoint := [⟨156, true, (307871/1000000)⟩, ⟨359, true, (348221/1000000)⟩, ⟨247, true, (164199/500000)⟩, ⟨245, true, (383889/1000000)⟩, ⟨239, true, (168883/500000)⟩, ⟨237, true, (5306/15625)⟩, ⟨89, true, (412609/1000000)⟩, ⟨18, true, (201473/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 69, [69, 26, 40], ⟨158, true, (212163/500000)⟩⟩, ⟨.polynomial 70, [68, 67, 20], ⟨569, true, (142667/500000)⟩⟩, ⟨.polynomial 71, [94, 89, 41, 50, 66], ⟨28, true, (117459/1000000)⟩⟩, ⟨.polynomial 2, [93, 89, 15, 38, 65], ⟨15, true, (35891/250000)⟩⟩, ⟨.polynomial 82, [13, 10, 39, 89, 62], ⟨69, true, (34799/200000)⟩⟩, ⟨.polynomial 72, [80, 23, 52, 79, 28], ⟨138, true, (135741/1000000)⟩⟩, ⟨.polynomial 73, [53, 79, 7, 24, 29], ⟨389, true, (106827/1000000)⟩⟩, ⟨.polynomial 74, [18, 87, 95, 10, 72], ⟨457, true, (21431/200000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (21431/200000)⟩, ⟨389, true, (106827/1000000)⟩, ⟨138, true, (135741/1000000)⟩, ⟨69, true, (34799/200000)⟩, ⟨15, true, (35891/250000)⟩, ⟨28, true, (117459/1000000)⟩, ⟨569, true, (142667/500000)⟩, ⟨158, true, (212163/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 75, [20, 78, 44, 85, 36], ⟨14, true, (228987/1000000)⟩⟩, ⟨.polynomial 15, [21, 77, 95, 84, 69], ⟨139, true, (14967/125000)⟩⟩, ⟨.polynomial 76, [17, 78, 96, 9, 70], ⟨189, true, (117617/1000000)⟩⟩, ⟨.polynomial 77, [88, 41, 1, 81, 39], ⟨149, true, (122163/1000000)⟩⟩, ⟨.polynomial 84, [21, 30, 97, 54, 20], ⟨36, true, (4479/40000)⟩⟩, ⟨.polynomial 78, [22, 58, 98, 13, 21], ⟨16, true, (85437/500000)⟩⟩, ⟨.polynomial 18, [19, 49, 86, 53, 18, 102, 78], ⟨279, true, (133139/1000000)⟩⟩, ⟨.polynomial 19, [98, 103, 85, 54, 17, 11, 76], ⟨127, true, (188273/1000000)⟩⟩]
def state43 : List Endpoint := [⟨127, true, (188273/1000000)⟩, ⟨279, true, (133139/1000000)⟩, ⟨16, true, (85437/500000)⟩, ⟨36, true, (4479/40000)⟩, ⟨149, true, (122163/1000000)⟩, ⟨189, true, (117617/1000000)⟩, ⟨139, true, (14967/125000)⟩, ⟨14, true, (228987/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 20, [93, 25, 90, 27, 59, 12, 80], ⟨146, true, (120547/500000)⟩⟩, ⟨.polynomial 22, [91, 104, 35, 13, 11, 26, 81], ⟨168, true, (4457/31250)⟩⟩, ⟨.polynomial 83, [56, 103, 18, 15, 99, 25, 76], ⟨126, true, (7733/62500)⟩⟩, ⟨.polynomial 80, [100, 25, 17, 16, 56, 104, 77], ⟨269, true, (115897/1000000)⟩⟩, ⟨.polynomial 23, [97, 105, 3, 68, 94, 30, 77], ⟨346, true, (2054/15625)⟩⟩, ⟨.polynomial 24, [96, 106, 21, 69, 95, 108, 78], ⟨356, true, (184633/1000000)⟩⟩, ⟨.polynomial 29, [61, 92, 102, 13, 110, 105, 74], ⟨27, true, (7849/40000)⟩⟩, ⟨.polynomial 31, [19, 50, 30, 15, 110, 93, 73], ⟨47, true, (157177/1000000)⟩⟩]
def state44 : List Endpoint := [⟨47, true, (157177/1000000)⟩, ⟨27, true, (7849/40000)⟩, ⟨356, true, (184633/1000000)⟩, ⟨346, true, (2054/15625)⟩, ⟨269, true, (115897/1000000)⟩, ⟨126, true, (7733/62500)⟩, ⟨168, true, (4457/31250)⟩, ⟨146, true, (120547/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨47, true, (157177/1000000)⟩, ⟨27, true, (7849/40000)⟩, ⟨356, true, (184633/1000000)⟩, ⟨346, true, (2054/15625)⟩, ⟨269, true, (115897/1000000)⟩, ⟨126, true, (7733/62500)⟩, ⟨168, true, (4457/31250)⟩, ⟨146, true, (120547/500000)⟩, ⟨127, true, (188273/1000000)⟩, ⟨279, true, (133139/1000000)⟩, ⟨16, true, (85437/500000)⟩, ⟨36, true, (4479/40000)⟩, ⟨149, true, (122163/1000000)⟩, ⟨189, true, (117617/1000000)⟩, ⟨139, true, (14967/125000)⟩, ⟨457, true, (21431/200000)⟩, ⟨389, true, (106827/1000000)⟩, ⟨138, true, (135741/1000000)⟩, ⟨69, true, (34799/200000)⟩, ⟨15, true, (35891/250000)⟩, ⟨28, true, (117459/1000000)⟩, ⟨569, true, (142667/500000)⟩, ⟨156, true, (307871/1000000)⟩, ⟨247, true, (164199/500000)⟩, ⟨245, true, (383889/1000000)⟩, ⟨237, true, (5306/15625)⟩, ⟨56, true, (21039/62500)⟩, ⟨48, true, (41871/125000)⟩, ⟨347, true, (89383/500000)⟩, ⟨678, true, (40053/250000)⟩, ⟨367, true, (115737/1000000)⟩, ⟨67, true, (4707/31250)⟩, ⟨578, true, (21589/125000)⟩, ⟨478, true, (36949/250000)⟩, ⟨689, true, (18709/125000)⟩, ⟨17, true, (38009/250000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 29, 33, 34, 37, 38, 39, 40, 50, 51, 56, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [60, 35, 76, 59, 27, 58, 50], ⟨178, true, (79589/500000)⟩⟩, ⟨.polynomial 35, [2, 78, 70], ⟨25, true, (15289/40000)⟩⟩, ⟨.polynomial 38, [13, 12, 65], ⟨13, true, (375849/1000000)⟩⟩, ⟨.polynomial 41, [3, 80, 18], ⟨45, true, (89333/250000)⟩⟩, ⟨.polynomial 44, [14, 78, 10], ⟨18, true, (203249/500000)⟩⟩, ⟨.polynomial 45, [79, 23, 39], ⟨89, true, (416667/1000000)⟩⟩, ⟨.polynomial 49, [75, 14, 64], ⟨125, true, (374273/1000000)⟩⟩, ⟨.polynomial 50, [76, 16, 62], ⟨259, true, (319139/1000000)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (319139/1000000)⟩, ⟨125, true, (374273/1000000)⟩, ⟨89, true, (416667/1000000)⟩, ⟨18, true, (203249/500000)⟩, ⟨45, true, (89333/250000)⟩, ⟨13, true, (375849/1000000)⟩, ⟨25, true, (15289/40000)⟩, ⟨178, true, (79589/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 81, [23, 67, 66], ⟨145, true, (58631/200000)⟩⟩, ⟨.polynomial 51, [67, 41, 8], ⟨158, true, (42489/100000)⟩⟩, ⟨.polynomial 53, [7, 48], ⟨17, true, (38401/250000)⟩⟩, ⟨.polynomial 54, [32, 59], ⟨59, true, (28969/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [66, 81, 89, 13, 32, 59], ⟨78, false, (604693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [67, 82, 90, 14, 9, 37], ⟨457, true, (26863/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 16, 40, 25, 89, 28, 71], ⟨169, true, (51667/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [67, 78, 25, 26, 91, 51, 5], ⟨568, true, (241713/1000000)⟩⟩]
def state46 : List Endpoint := [⟨568, true, (241713/1000000)⟩, ⟨169, true, (51667/500000)⟩, ⟨457, true, (26863/250000)⟩, ⟨78, false, (604693/1000000)⟩, ⟨59, true, (28969/200000)⟩, ⟨17, true, (38401/250000)⟩, ⟨158, true, (42489/100000)⟩, ⟨145, true, (58631/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [68, 79, 26, 27, 10, 32, 29], ⟨689, true, (6109/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [55, 47, 48, 28, 44, 82, 50], ⟨468, true, (74719/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [68, 4, 95, 18, 93, 30, 75], ⟨179, true, (9693/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [67, 75, 50, 96, 98, 21], ⟨357, true, (40557/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [68, 76, 51, 97, 17, 63, 83], ⟨137, false, (46273/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 77, 52, 98, 48, 81, 3], ⟨478, true, (2314/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [70, 78, 53, 99, 98, 6], ⟨578, true, (172767/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [70, 7, 97, 49, 42, 18], ⟨16, true, (17153/100000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (17153/100000)⟩, ⟨578, true, (172767/1000000)⟩, ⟨478, true, (2314/15625)⟩, ⟨137, false, (46273/100000)⟩, ⟨357, true, (40557/250000)⟩, ⟨179, true, (9693/100000)⟩, ⟨468, true, (74719/500000)⟩, ⟨689, true, (6109/40000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [71, 8, 98, 50, 12, 18], ⟨69, true, (7023/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [72, 9, 99, 51, 78, 61], ⟨356, false, (404203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 55, 100, 57, 107, 51, 99], ⟨236, true, (130923/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [72, 90, 32, 0, 51, 94, 18], ⟨456, true, (198167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [73, 91, 33, 1, 51, 56, 87], ⟨467, true, (142693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 92, 34, 2, 38, 90, 10], ⟨679, true, (99493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 37, 35, 101, 103, 95, 47], ⟨368, true, (97559/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [73, 86, 92, 11, 94, 53, 16], ⟨167, true, (15249/125000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (15249/125000)⟩, ⟨368, true, (97559/1000000)⟩, ⟨679, true, (99493/1000000)⟩, ⟨467, true, (142693/1000000)⟩, ⟨456, true, (198167/1000000)⟩, ⟨236, true, (130923/1000000)⟩, ⟨356, false, (404203/1000000)⟩, ⟨69, true, (7023/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨167, true, (15249/125000)⟩, ⟨368, true, (97559/1000000)⟩, ⟨679, true, (99493/1000000)⟩, ⟨467, true, (142693/1000000)⟩, ⟨456, true, (198167/1000000)⟩, ⟨236, true, (130923/1000000)⟩, ⟨356, false, (404203/1000000)⟩, ⟨69, true, (7023/40000)⟩, ⟨16, true, (17153/100000)⟩, ⟨578, true, (172767/1000000)⟩, ⟨478, true, (2314/15625)⟩, ⟨137, false, (46273/100000)⟩, ⟨357, true, (40557/250000)⟩, ⟨179, true, (9693/100000)⟩, ⟨468, true, (74719/500000)⟩, ⟨689, true, (6109/40000)⟩, ⟨568, true, (241713/1000000)⟩, ⟨457, true, (26863/250000)⟩, ⟨59, true, (28969/200000)⟩, ⟨17, true, (38401/250000)⟩, ⟨259, true, (319139/1000000)⟩, ⟨125, true, (374273/1000000)⟩, ⟨25, true, (15289/40000)⟩, ⟨178, true, (79589/500000)⟩, ⟨47, true, (157177/1000000)⟩, ⟨356, true, (184633/1000000)⟩, ⟨346, true, (2054/15625)⟩, ⟨269, true, (115897/1000000)⟩, ⟨168, true, (4457/31250)⟩, ⟨36, true, (4479/40000)⟩, ⟨56, true, (21039/62500)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 24, 25, 30, 31, 32, 34, 35, 36, 38, 43, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [36, 53, 54, 17, 73, 30, 8], ⟨67, true, (151637/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [37, 54, 55, 18, 27, 26, 59], ⟨367, true, (57907/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [38, 55, 56, 19, 16, 18, 30], ⟨678, true, (40299/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [38, 3, 54, 56, 65, 64, 29], ⟨347, true, (22353/125000)⟩⟩, ⟨.polynomial 57, [33, 12, 62], ⟨13, true, (75301/200000)⟩⟩, ⟨.polynomial 58, [29, 77, 22], ⟨45, true, (357629/1000000)⟩⟩, ⟨.polynomial 59, [79, 75, 20], ⟨48, true, (167719/500000)⟩⟩, ⟨.polynomial 60, [79, 6, 58], ⟨56, true, (337637/1000000)⟩⟩]
def state49 : List Endpoint := [⟨56, true, (337637/1000000)⟩, ⟨48, true, (167719/500000)⟩, ⟨45, true, (357629/1000000)⟩, ⟨13, true, (75301/200000)⟩, ⟨347, true, (22353/125000)⟩, ⟨678, true, (40299/250000)⟩, ⟨367, true, (57907/500000)⟩, ⟨67, true, (151637/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [50, 0, 77], ⟨568, false, (444943/1000000)⟩⟩, ⟨.polynomial 62, [17, 78, 37], ⟨18, true, (203577/500000)⟩⟩, ⟨.polynomial 63, [79, 17, 25], ⟨89, true, (4213/10000)⟩⟩, ⟨.polynomial 64, [16, 74, 9], ⟨237, true, (339737/1000000)⟩⟩, ⟨.polynomial 65, [17, 39, 69], ⟨239, true, (16991/50000)⟩⟩, ⟨.polynomial 1, [79, 78, 17], ⟨245, true, (384167/1000000)⟩⟩, ⟨.polynomial 66, [80, 77, 17], ⟨247, true, (328693/1000000)⟩⟩, ⟨.polynomial 67, [27, 71, 65], ⟨359, true, (87057/250000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (87057/250000)⟩, ⟨247, true, (328693/1000000)⟩, ⟨245, true, (384167/1000000)⟩, ⟨239, true, (16991/50000)⟩, ⟨237, true, (339737/1000000)⟩, ⟨89, true, (4213/10000)⟩, ⟨18, true, (203577/500000)⟩, ⟨568, false, (444943/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 68, [69, 67, 16], ⟨156, true, (38499/125000)⟩⟩, ⟨.polynomial 69, [70, 26, 40], ⟨158, true, (84989/200000)⟩⟩, ⟨.polynomial 70, [69, 68, 20], ⟨569, true, (285493/1000000)⟩⟩, ⟨.polynomial 71, [95, 90, 41, 51, 67], ⟨28, true, (5881/50000)⟩⟩, ⟨.polynomial 2, [94, 90, 15, 38, 66], ⟨15, true, (144223/1000000)⟩⟩, ⟨.polynomial 82, [13, 10, 39, 90, 63], ⟨69, true, (44461/250000)⟩⟩, ⟨.polynomial 72, [81, 23, 53, 80, 28], ⟨138, true, (68373/500000)⟩⟩, ⟨.polynomial 73, [54, 80, 7, 24, 29], ⟨389, true, (13451/125000)⟩⟩]
def state51 : List Endpoint := [⟨389, true, (13451/125000)⟩, ⟨138, true, (68373/500000)⟩, ⟨69, true, (44461/250000)⟩, ⟨15, true, (144223/1000000)⟩, ⟨28, true, (5881/50000)⟩, ⟨569, true, (285493/1000000)⟩, ⟨158, true, (84989/200000)⟩, ⟨156, true, (38499/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [18, 88, 96, 10, 73], ⟨457, true, (21507/200000)⟩⟩, ⟨.polynomial 75, [20, 79, 44, 86, 36], ⟨14, true, (57897/250000)⟩⟩, ⟨.polynomial 15, [21, 78, 96, 85, 70], ⟨139, true, (60101/500000)⟩⟩, ⟨.polynomial 76, [17, 79, 97, 9, 71], ⟨189, true, (118303/1000000)⟩⟩, ⟨.polynomial 77, [89, 41, 1, 82, 39], ⟨149, true, (30637/250000)⟩⟩, ⟨.polynomial 84, [21, 30, 98, 54, 20], ⟨36, true, (56311/500000)⟩⟩, ⟨.polynomial 78, [22, 58, 99, 13, 21], ⟨16, true, (86301/500000)⟩⟩, ⟨.polynomial 18, [19, 49, 87, 53, 18, 103, 79], ⟨279, true, (16701/125000)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (16701/125000)⟩, ⟨16, true, (86301/500000)⟩, ⟨36, true, (56311/500000)⟩, ⟨149, true, (30637/250000)⟩, ⟨189, true, (118303/1000000)⟩, ⟨139, true, (60101/500000)⟩, ⟨14, true, (57897/250000)⟩, ⟨457, true, (21507/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 19, [99, 104, 86, 54, 17, 11, 77], ⟨127, true, (4721/25000)⟩⟩, ⟨.polynomial 20, [94, 25, 91, 27, 59, 12, 81], ⟨146, true, (242057/1000000)⟩⟩, ⟨.polynomial 22, [92, 105, 35, 13, 11, 26, 82], ⟨168, true, (1791/12500)⟩⟩, ⟨.polynomial 83, [56, 104, 18, 15, 100, 25, 77], ⟨126, true, (124373/1000000)⟩⟩, ⟨.polynomial 80, [101, 25, 17, 16, 56, 105, 78], ⟨269, true, (116997/1000000)⟩⟩, ⟨.polynomial 23, [98, 106, 3, 69, 95, 30, 78], ⟨346, true, (131641/1000000)⟩⟩, ⟨.polynomial 24, [97, 107, 21, 70, 96, 109, 79], ⟨356, true, (184649/1000000)⟩⟩, ⟨.polynomial 29, [61, 93, 103, 13, 111, 106, 75], ⟨27, true, (19693/100000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (19693/100000)⟩, ⟨356, true, (184649/1000000)⟩, ⟨346, true, (131641/1000000)⟩, ⟨269, true, (116997/1000000)⟩, ⟨126, true, (124373/1000000)⟩, ⟨168, true, (1791/12500)⟩, ⟨146, true, (242057/1000000)⟩, ⟨127, true, (4721/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨27, true, (19693/100000)⟩, ⟨356, true, (184649/1000000)⟩, ⟨346, true, (131641/1000000)⟩, ⟨269, true, (116997/1000000)⟩, ⟨126, true, (124373/1000000)⟩, ⟨168, true, (1791/12500)⟩, ⟨146, true, (242057/1000000)⟩, ⟨127, true, (4721/25000)⟩, ⟨279, true, (16701/125000)⟩, ⟨16, true, (86301/500000)⟩, ⟨36, true, (56311/500000)⟩, ⟨149, true, (30637/250000)⟩, ⟨189, true, (118303/1000000)⟩, ⟨139, true, (60101/500000)⟩, ⟨457, true, (21507/200000)⟩, ⟨389, true, (13451/125000)⟩, ⟨138, true, (68373/500000)⟩, ⟨69, true, (44461/250000)⟩, ⟨15, true, (144223/1000000)⟩, ⟨28, true, (5881/50000)⟩, ⟨569, true, (285493/1000000)⟩, ⟨156, true, (38499/125000)⟩, ⟨247, true, (328693/1000000)⟩, ⟨245, true, (384167/1000000)⟩, ⟨237, true, (339737/1000000)⟩, ⟨18, true, (203577/500000)⟩, ⟨56, true, (337637/1000000)⟩, ⟨48, true, (167719/500000)⟩, ⟨347, true, (22353/125000)⟩, ⟨678, true, (40299/250000)⟩, ⟨367, true, (57907/500000)⟩, ⟨67, true, (151637/1000000)⟩, ⟨578, true, (172767/1000000)⟩, ⟨478, true, (2314/15625)⟩, ⟨689, true, (6109/40000)⟩, ⟨17, true, (38401/250000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 30, 32, 33, 36, 37, 38, 39, 49, 50, 55, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 31, [18, 33, 25, 14, 76, 59, 39], ⟨47, true, (158087/1000000)⟩⟩, ⟨.polynomial 32, [61, 36, 77, 60, 28, 59, 51], ⟨178, true, (159453/1000000)⟩⟩, ⟨.polynomial 35, [2, 79, 71], ⟨25, true, (38293/100000)⟩⟩, ⟨.polynomial 38, [13, 12, 66], ⟨13, true, (23639/62500)⟩⟩, ⟨.polynomial 41, [3, 81, 18], ⟨45, true, (179311/500000)⟩⟩, ⟨.polynomial 44, [14, 79, 10], ⟨18, true, (204441/500000)⟩⟩, ⟨.polynomial 45, [80, 23, 40], ⟨89, true, (423569/1000000)⟩⟩, ⟨.polynomial 49, [76, 14, 65], ⟨125, true, (9371/25000)⟩⟩]
def state54 : List Endpoint := [⟨125, true, (9371/25000)⟩, ⟨89, true, (423569/1000000)⟩, ⟨18, true, (204441/500000)⟩, ⟨45, true, (179311/500000)⟩, ⟨13, true, (23639/62500)⟩, ⟨25, true, (38293/100000)⟩, ⟨178, true, (159453/1000000)⟩, ⟨47, true, (158087/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 50, [77, 16, 63], ⟨259, true, (39951/125000)⟩⟩, ⟨.polynomial 81, [23, 68, 67], ⟨145, true, (58707/200000)⟩⟩, ⟨.polynomial 51, [68, 42, 8], ⟨158, true, (21261/50000)⟩⟩, ⟨.polynomial 53, [7, 49], ⟨17, true, (77287/500000)⟩⟩, ⟨.polynomial 54, [32, 60], ⟨59, true, (5797/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [67, 82, 90, 13, 32, 60], ⟨78, false, (60467/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [68, 83, 91, 14, 9, 37], ⟨457, true, (107679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 16, 41, 25, 90, 28, 72], ⟨169, true, (20709/200000)⟩⟩]
def state55 : List Endpoint := [⟨169, true, (20709/200000)⟩, ⟨457, true, (107679/1000000)⟩, ⟨78, false, (60467/100000)⟩, ⟨59, true, (5797/40000)⟩, ⟨17, true, (77287/500000)⟩, ⟨158, true, (21261/50000)⟩, ⟨145, true, (58707/200000)⟩, ⟨259, true, (39951/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [68, 79, 25, 26, 92, 52, 5], ⟨568, true, (242089/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 80, 26, 27, 10, 32, 29], ⟨689, true, (154371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [56, 48, 49, 28, 45, 83, 51], ⟨468, true, (149673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [69, 4, 96, 18, 94, 30, 76], ⟨179, true, (48491/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [68, 76, 51, 97, 99, 21], ⟨357, true, (162231/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [69, 77, 52, 98, 17, 64, 84], ⟨137, false, (462291/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [70, 78, 53, 99, 49, 82, 3], ⟨478, true, (148227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [71, 79, 54, 100, 99, 6], ⟨578, true, (43209/250000)⟩⟩]
def state56 : List Endpoint := [⟨578, true, (43209/250000)⟩, ⟨478, true, (148227/1000000)⟩, ⟨137, false, (462291/1000000)⟩, ⟨357, true, (162231/1000000)⟩, ⟨179, true, (48491/500000)⟩, ⟨468, true, (149673/1000000)⟩, ⟨689, true, (154371/1000000)⟩, ⟨568, true, (242089/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [71, 7, 98, 50, 42, 18], ⟨16, true, (172989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [72, 8, 99, 51, 12, 18], ⟨69, true, (22341/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [73, 9, 100, 52, 79, 62], ⟨356, false, (403077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 56, 101, 58, 108, 51, 100], ⟨236, true, (32737/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [73, 91, 32, 0, 51, 95, 18], ⟨456, true, (198289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 92, 33, 1, 51, 57, 88], ⟨467, true, (142831/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 93, 34, 2, 38, 91, 10], ⟨679, true, (99571/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 37, 35, 102, 104, 96, 47], ⟨368, true, (97667/1000000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (97667/1000000)⟩, ⟨679, true, (99571/1000000)⟩, ⟨467, true, (142831/1000000)⟩, ⟨456, true, (198289/1000000)⟩, ⟨236, true, (32737/250000)⟩, ⟨356, false, (403077/1000000)⟩, ⟨69, true, (22341/125000)⟩, ⟨16, true, (172989/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨368, true, (97667/1000000)⟩, ⟨679, true, (99571/1000000)⟩, ⟨467, true, (142831/1000000)⟩, ⟨456, true, (198289/1000000)⟩, ⟨236, true, (32737/250000)⟩, ⟨356, false, (403077/1000000)⟩, ⟨69, true, (22341/125000)⟩, ⟨16, true, (172989/1000000)⟩, ⟨578, true, (43209/250000)⟩, ⟨478, true, (148227/1000000)⟩, ⟨137, false, (462291/1000000)⟩, ⟨357, true, (162231/1000000)⟩, ⟨179, true, (48491/500000)⟩, ⟨468, true, (149673/1000000)⟩, ⟨689, true, (154371/1000000)⟩, ⟨568, true, (242089/1000000)⟩, ⟨169, true, (20709/200000)⟩, ⟨457, true, (107679/1000000)⟩, ⟨59, true, (5797/40000)⟩, ⟨17, true, (77287/500000)⟩, ⟨259, true, (39951/125000)⟩, ⟨125, true, (9371/25000)⟩, ⟨25, true, (38293/100000)⟩, ⟨178, true, (159453/1000000)⟩, ⟨47, true, (158087/1000000)⟩, ⟨356, true, (184649/1000000)⟩, ⟨346, true, (131641/1000000)⟩, ⟨269, true, (116997/1000000)⟩, ⟨168, true, (1791/12500)⟩, ⟨36, true, (56311/500000)⟩, ⟨156, true, (38499/125000)⟩, ⟨56, true, (337637/1000000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨156, false, (160366580057/250000000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 29, 30, 31, 33, 34, 35, 37, 42, 53, 58, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [38, 51, 57, 11, 59, 30, 16], ⟨167, true, (122053/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [38, 55, 56, 18, 75, 32, 8], ⟨67, true, (9509/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [39, 56, 57, 19, 28, 27, 61], ⟨367, true, (115849/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [40, 57, 58, 20, 16, 18, 31], ⟨678, true, (161729/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [40, 3, 56, 58, 67, 66, 30], ⟨347, true, (178851/1000000)⟩⟩, ⟨.polynomial 57, [34, 12, 64], ⟨13, true, (378611/1000000)⟩⟩, ⟨.polynomial 58, [30, 79, 23], ⟨45, true, (179383/500000)⟩⟩, ⟨.polynomial 59, [81, 77, 20], ⟨48, true, (335673/1000000)⟩⟩]
def state58 : List Endpoint := [⟨48, true, (335673/1000000)⟩, ⟨45, true, (179383/500000)⟩, ⟨13, true, (378611/1000000)⟩, ⟨347, true, (178851/1000000)⟩, ⟨678, true, (161729/1000000)⟩, ⟨367, true, (115849/1000000)⟩, ⟨67, true, (9509/62500)⟩, ⟨167, true, (122053/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [81, 6, 60], ⟨56, true, (10567/31250)⟩⟩, ⟨.polynomial 61, [52, 0, 79], ⟨568, false, (111109/250000)⟩⟩, ⟨.polynomial 62, [17, 80, 38], ⟨18, true, (409269/1000000)⟩⟩, ⟨.polynomial 63, [81, 17, 25], ⟨89, true, (426099/1000000)⟩⟩, ⟨.polynomial 64, [16, 76, 9], ⟨237, true, (339797/1000000)⟩⟩, ⟨.polynomial 65, [17, 40, 71], ⟨239, true, (68189/200000)⟩⟩, ⟨.polynomial 1, [81, 80, 17], ⟨245, true, (384289/1000000)⟩⟩, ⟨.polynomial 66, [82, 79, 17], ⟨247, true, (328831/1000000)⟩⟩]
def state59 : List Endpoint := [⟨247, true, (328831/1000000)⟩, ⟨245, true, (384289/1000000)⟩, ⟨239, true, (68189/200000)⟩, ⟨237, true, (339797/1000000)⟩, ⟨89, true, (426099/1000000)⟩, ⟨18, true, (409269/1000000)⟩, ⟨568, false, (111109/250000)⟩, ⟨56, true, (10567/31250)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [27, 73, 67], ⟨359, true, (348231/1000000)⟩⟩, ⟨.polynomial 68, [71, 69, 16], ⟨156, true, (308053/1000000)⟩⟩, ⟨.polynomial 69, [72, 26, 41], ⟨158, true, (425289/1000000)⟩⟩, ⟨.polynomial 70, [71, 70, 20], ⟨569, true, (285571/1000000)⟩⟩, ⟨.polynomial 71, [97, 92, 42, 53, 69], ⟨28, true, (1177/10000)⟩⟩, ⟨.polynomial 2, [96, 92, 15, 39, 68], ⟨15, true, (14463/100000)⟩⟩, ⟨.polynomial 82, [13, 10, 40, 92, 65], ⟨69, true, (3599/20000)⟩⟩, ⟨.polynomial 72, [83, 23, 55, 82, 28], ⟨138, true, (137253/1000000)⟩⟩]
def state60 : List Endpoint := [⟨138, true, (137253/1000000)⟩, ⟨69, true, (3599/20000)⟩, ⟨15, true, (14463/100000)⟩, ⟨28, true, (1177/10000)⟩, ⟨569, true, (285571/1000000)⟩, ⟨158, true, (425289/1000000)⟩, ⟨156, true, (308053/1000000)⟩, ⟨359, true, (348231/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 73, [56, 82, 7, 24, 29], ⟨389, true, (108003/1000000)⟩⟩, ⟨.polynomial 74, [18, 90, 98, 10, 75], ⟨457, true, (107717/1000000)⟩⟩, ⟨.polynomial 75, [20, 81, 45, 88, 36], ⟨14, true, (233217/1000000)⟩⟩, ⟨.polynomial 15, [21, 80, 98, 87, 72], ⟨139, true, (60251/500000)⟩⟩, ⟨.polynomial 76, [17, 81, 99, 9, 73], ⟨189, true, (118653/1000000)⟩⟩, ⟨.polynomial 77, [91, 41, 1, 84, 39], ⟨149, true, (122777/1000000)⟩⟩, ⟨.polynomial 84, [21, 30, 100, 55, 20], ⟨36, true, (112947/1000000)⟩⟩, ⟨.polynomial 78, [22, 59, 101, 13, 21], ⟨16, true, (86737/500000)⟩⟩]
def state61 : List Endpoint := [⟨16, true, (86737/500000)⟩, ⟨36, true, (112947/1000000)⟩, ⟨149, true, (122777/1000000)⟩, ⟨189, true, (118653/1000000)⟩, ⟨139, true, (60251/500000)⟩, ⟨14, true, (233217/1000000)⟩, ⟨457, true, (107717/1000000)⟩, ⟨389, true, (108003/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 18, [19, 50, 89, 54, 18, 105, 81], ⟨279, true, (26769/200000)⟩⟩, ⟨.polynomial 19, [101, 106, 88, 55, 17, 11, 79], ⟨127, true, (94579/500000)⟩⟩, ⟨.polynomial 20, [96, 25, 93, 27, 60, 12, 83], ⟨146, true, (15159/62500)⟩⟩, ⟨.polynomial 22, [94, 107, 35, 13, 11, 26, 84], ⟨168, true, (7181/50000)⟩⟩, ⟨.polynomial 83, [57, 106, 18, 15, 102, 25, 79], ⟨126, true, (62347/500000)⟩⟩, ⟨.polynomial 80, [103, 25, 17, 16, 57, 107, 80], ⟨269, true, (117593/1000000)⟩⟩, ⟨.polynomial 23, [100, 108, 3, 71, 97, 30, 80], ⟨346, true, (26347/200000)⟩⟩, ⟨.polynomial 24, [99, 109, 21, 72, 98, 111, 81], ⟨356, true, (184657/1000000)⟩⟩]
def state62 : List Endpoint := [⟨356, true, (184657/1000000)⟩, ⟨346, true, (26347/200000)⟩, ⟨269, true, (117593/1000000)⟩, ⟨126, true, (62347/500000)⟩, ⟨168, true, (7181/50000)⟩, ⟨146, true, (15159/62500)⟩, ⟨127, true, (94579/500000)⟩, ⟨279, true, (26769/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨356, true, (184657/1000000)⟩, ⟨346, true, (26347/200000)⟩, ⟨269, true, (117593/1000000)⟩, ⟨126, true, (62347/500000)⟩, ⟨168, true, (7181/50000)⟩, ⟨146, true, (15159/62500)⟩, ⟨127, true, (94579/500000)⟩, ⟨279, true, (26769/200000)⟩, ⟨16, true, (86737/500000)⟩, ⟨36, true, (112947/1000000)⟩, ⟨149, true, (122777/1000000)⟩, ⟨189, true, (118653/1000000)⟩, ⟨139, true, (60251/500000)⟩, ⟨14, true, (233217/1000000)⟩, ⟨457, true, (107717/1000000)⟩, ⟨389, true, (108003/1000000)⟩, ⟨138, true, (137253/1000000)⟩, ⟨69, true, (3599/20000)⟩, ⟨15, true, (14463/100000)⟩, ⟨28, true, (1177/10000)⟩, ⟨569, true, (285571/1000000)⟩, ⟨156, true, (308053/1000000)⟩, ⟨247, true, (328831/1000000)⟩, ⟨245, true, (384289/1000000)⟩, ⟨237, true, (339797/1000000)⟩, ⟨18, true, (409269/1000000)⟩, ⟨56, true, (10567/31250)⟩, ⟨48, true, (335673/1000000)⟩, ⟨347, true, (178851/1000000)⟩, ⟨678, true, (161729/1000000)⟩, ⟨367, true, (115849/1000000)⟩, ⟨67, true, (9509/62500)⟩, ⟨578, true, (43209/250000)⟩, ⟨478, true, (148227/1000000)⟩, ⟨689, true, (154371/1000000)⟩, ⟨17, true, (77287/500000)⟩, ⟨25, true, (38293/100000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 29, 31, 32, 35, 36, 37, 38, 48, 49, 54, 59, 62, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 29, [36, 59, 69, 13, 77, 72, 41], ⟨27, true, (9867/50000)⟩⟩, ⟨.polynomial 31, [19, 34, 26, 15, 77, 60, 41], ⟨47, true, (19819/125000)⟩⟩, ⟨.polynomial 32, [62, 37, 78, 61, 29, 60, 52], ⟨178, true, (31923/200000)⟩⟩, ⟨.polynomial 35, [2, 80, 72], ⟨25, true, (19167/50000)⟩⟩, ⟨.polynomial 38, [13, 12, 67], ⟨13, true, (379421/1000000)⟩⟩, ⟨.polynomial 41, [3, 82, 19], ⟨45, true, (359269/1000000)⟩⟩, ⟨.polynomial 44, [14, 80, 10], ⟨18, true, (205047/500000)⟩⟩, ⟨.polynomial 45, [81, 24, 41], ⟨89, true, (427321/1000000)⟩⟩]
def state63 : List Endpoint := [⟨89, true, (427321/1000000)⟩, ⟨18, true, (205047/500000)⟩, ⟨45, true, (359269/1000000)⟩, ⟨13, true, (379421/1000000)⟩, ⟨25, true, (19167/50000)⟩, ⟨178, true, (31923/200000)⟩, ⟨47, true, (19819/125000)⟩, ⟨27, true, (9867/50000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 49, [77, 14, 66], ⟨125, true, (187579/500000)⟩⟩, ⟨.polynomial 50, [78, 16, 64], ⟨259, true, (63969/200000)⟩⟩, ⟨.polynomial 81, [24, 69, 68], ⟨145, true, (293717/1000000)⟩⟩, ⟨.polynomial 51, [69, 43, 8], ⟨158, true, (425451/1000000)⟩⟩, ⟨.polynomial 53, [7, 51], ⟨17, true, (19383/125000)⟩⟩, ⟨.polynomial 54, [33, 61], ⟨59, true, (28993/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [68, 83, 91, 13, 33, 61], ⟨78, false, (302329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [69, 84, 92, 14, 9, 38], ⟨457, true, (10779/100000)⟩⟩]
def state64 : List Endpoint := [⟨457, true, (10779/100000)⟩, ⟨78, false, (302329/500000)⟩, ⟨59, true, (28993/200000)⟩, ⟨17, true, (19383/125000)⟩, ⟨158, true, (425451/1000000)⟩, ⟨145, true, (293717/1000000)⟩, ⟨259, true, (63969/200000)⟩, ⟨125, true, (187579/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 16, 42, 25, 91, 28, 73], ⟨169, true, (51839/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [69, 80, 25, 26, 93, 54, 5], ⟨568, true, (242289/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 81, 26, 27, 10, 33, 29], ⟨689, true, (3881/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [58, 49, 50, 28, 46, 84, 52], ⟨468, true, (74893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [70, 4, 97, 18, 95, 30, 77], ⟨179, true, (97013/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [69, 77, 52, 98, 100, 21], ⟨357, true, (20279/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [70, 78, 53, 99, 17, 65, 85], ⟨137, false, (46207/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [71, 79, 54, 100, 50, 83, 3], ⟨478, true, (148291/1000000)⟩⟩]
def state65 : List Endpoint := [⟨478, true, (148291/1000000)⟩, ⟨137, false, (46207/100000)⟩, ⟨357, true, (20279/125000)⟩, ⟨179, true, (97013/1000000)⟩, ⟨468, true, (74893/500000)⟩, ⟨689, true, (3881/25000)⟩, ⟨568, true, (242289/1000000)⟩, ⟨169, true, (51839/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [72, 80, 55, 101, 100, 6], ⟨578, true, (172873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [72, 7, 99, 51, 43, 18], ⟨16, true, (86869/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [73, 8, 100, 52, 12, 18], ⟨69, true, (90213/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [74, 9, 101, 53, 80, 64], ⟨356, false, (402513/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 57, 102, 59, 109, 52, 101], ⟨236, true, (65479/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [74, 92, 32, 0, 52, 96, 18], ⟨456, true, (39669/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [75, 93, 33, 1, 52, 58, 89], ⟨467, true, (71449/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 94, 34, 2, 38, 92, 10], ⟨679, true, (99611/1000000)⟩⟩]
def state66 : List Endpoint := [⟨679, true, (99611/1000000)⟩, ⟨467, true, (71449/500000)⟩, ⟨456, true, (39669/200000)⟩, ⟨236, true, (65479/500000)⟩, ⟨356, false, (402513/1000000)⟩, ⟨69, true, (90213/500000)⟩, ⟨16, true, (86869/500000)⟩, ⟨578, true, (172873/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨679, true, (99611/1000000)⟩, ⟨467, true, (71449/500000)⟩, ⟨456, true, (39669/200000)⟩, ⟨236, true, (65479/500000)⟩, ⟨356, false, (402513/1000000)⟩, ⟨69, true, (90213/500000)⟩, ⟨16, true, (86869/500000)⟩, ⟨578, true, (172873/1000000)⟩, ⟨478, true, (148291/1000000)⟩, ⟨137, false, (46207/100000)⟩, ⟨357, true, (20279/125000)⟩, ⟨179, true, (97013/1000000)⟩, ⟨468, true, (74893/500000)⟩, ⟨689, true, (3881/25000)⟩, ⟨568, true, (242289/1000000)⟩, ⟨169, true, (51839/500000)⟩, ⟨457, true, (10779/100000)⟩, ⟨59, true, (28993/200000)⟩, ⟨17, true, (19383/125000)⟩, ⟨259, true, (63969/200000)⟩, ⟨125, true, (187579/500000)⟩, ⟨25, true, (19167/50000)⟩, ⟨47, true, (19819/125000)⟩, ⟨356, true, (184657/1000000)⟩, ⟨346, true, (26347/200000)⟩, ⟨269, true, (117593/1000000)⟩, ⟨126, true, (62347/500000)⟩, ⟨168, true, (7181/50000)⟩, ⟨146, true, (15159/62500)⟩, ⟨36, true, (112947/1000000)⟩, ⟨138, true, (137253/1000000)⟩, ⟨156, true, (308053/1000000)⟩, ⟨56, true, (10567/31250)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 28, 30, 32, 33, 34, 35, 36, 37, 41, 48, 53, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [40, 28, 26, 67, 69, 61, 30], ⟨368, true, (97721/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [39, 52, 58, 11, 60, 32, 16], ⟨167, true, (122089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 56, 57, 18, 76, 34, 8], ⟨67, true, (76201/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 57, 58, 19, 27, 26, 62], ⟨367, true, (115867/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [41, 58, 59, 20, 16, 18, 31], ⟨678, true, (32401/200000)⟩⟩, ⟨.polynomial 57, [34, 11, 64], ⟨13, true, (75937/200000)⟩⟩, ⟨.polynomial 58, [28, 79, 22], ⟨45, true, (179671/500000)⟩⟩, ⟨.polynomial 59, [81, 77, 19], ⟨48, true, (167893/500000)⟩⟩]
def state67 : List Endpoint := [⟨48, true, (167893/500000)⟩, ⟨45, true, (179671/500000)⟩, ⟨13, true, (75937/200000)⟩, ⟨678, true, (32401/200000)⟩, ⟨367, true, (115867/1000000)⟩, ⟨67, true, (76201/500000)⟩, ⟨167, true, (122089/1000000)⟩, ⟨368, true, (97721/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 60, [81, 5, 60], ⟨56, true, (169201/500000)⟩⟩, ⟨.polynomial 61, [52, 0, 79], ⟨568, false, (222089/500000)⟩⟩, ⟨.polynomial 62, [16, 80, 37], ⟨18, true, (205179/500000)⟩⟩, ⟨.polynomial 63, [81, 16, 24], ⟨89, true, (214333/500000)⟩⟩, ⟨.polynomial 64, [15, 76, 8], ⟨237, true, (13593/40000)⟩⟩, ⟨.polynomial 65, [16, 38, 71], ⟨239, true, (341551/1000000)⟩⟩, ⟨.polynomial 1, [81, 80, 16], ⟨245, true, (76869/200000)⟩⟩, ⟨.polynomial 66, [82, 79, 16], ⟨247, true, (164449/500000)⟩⟩]
def state68 : List Endpoint := [⟨247, true, (164449/500000)⟩, ⟨245, true, (76869/200000)⟩, ⟨239, true, (341551/1000000)⟩, ⟨237, true, (13593/40000)⟩, ⟨89, true, (214333/500000)⟩, ⟨18, true, (205179/500000)⟩, ⟨568, false, (222089/500000)⟩, ⟨56, true, (169201/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 68, [70, 68, 14], ⟨156, true, (308089/1000000)⟩⟩, ⟨.polynomial 70, [69, 68, 17], ⟨569, true, (285611/1000000)⟩⟩, ⟨.polynomial 71, [95, 90, 39, 52, 67], ⟨28, true, (117747/1000000)⟩⟩, ⟨.polynomial 2, [94, 90, 13, 36, 66], ⟨15, true, (144837/1000000)⟩⟩, ⟨.polynomial 85, [0, 90, 11, 9, 63], ⟨16, true, (86991/500000)⟩⟩, ⟨.polynomial 72, [81, 20, 54, 80, 25], ⟨138, true, (137509/1000000)⟩⟩, ⟨.polynomial 74, [15, 87, 95, 7, 72], ⟨457, true, (107809/1000000)⟩⟩, ⟨.polynomial 75, [17, 78, 41, 85, 32], ⟨14, true, (117021/500000)⟩⟩]
def state69 : List Endpoint := [⟨14, true, (117021/500000)⟩, ⟨457, true, (107809/1000000)⟩, ⟨138, true, (137509/1000000)⟩, ⟨16, true, (86991/500000)⟩, ⟨15, true, (144837/1000000)⟩, ⟨28, true, (117747/1000000)⟩, ⟨569, true, (285611/1000000)⟩, ⟨156, true, (308089/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 15, [18, 77, 95, 84, 69], ⟨139, true, (60327/500000)⟩⟩, ⟨.polynomial 77, [87, 36, 0, 80, 34], ⟨149, true, (61449/500000)⟩⟩, ⟨.polynomial 84, [17, 25, 96, 49, 16], ⟨36, true, (14139/125000)⟩⟩, ⟨.polynomial 18, [14, 44, 84, 48, 13, 100, 76], ⟨279, true, (66987/500000)⟩⟩, ⟨.polynomial 19, [96, 101, 83, 49, 12, 8, 74], ⟨127, true, (94663/500000)⟩⟩, ⟨.polynomial 20, [91, 20, 88, 22, 53, 9, 78], ⟨146, true, (242791/1000000)⟩⟩, ⟨.polynomial 22, [89, 102, 29, 10, 8, 21, 79], ⟨168, true, (143793/1000000)⟩⟩, ⟨.polynomial 83, [51, 101, 14, 12, 97, 20, 74], ⟨126, true, (24973/200000)⟩⟩]
def state70 : List Endpoint := [⟨126, true, (24973/200000)⟩, ⟨168, true, (143793/1000000)⟩, ⟨146, true, (242791/1000000)⟩, ⟨127, true, (94663/500000)⟩, ⟨279, true, (66987/500000)⟩, ⟨36, true, (14139/125000)⟩, ⟨149, true, (61449/500000)⟩, ⟨139, true, (60327/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨126, true, (24973/200000)⟩, ⟨168, true, (143793/1000000)⟩, ⟨146, true, (242791/1000000)⟩, ⟨127, true, (94663/500000)⟩, ⟨279, true, (66987/500000)⟩, ⟨36, true, (14139/125000)⟩, ⟨149, true, (61449/500000)⟩, ⟨139, true, (60327/500000)⟩, ⟨14, true, (117021/500000)⟩, ⟨457, true, (107809/1000000)⟩, ⟨138, true, (137509/1000000)⟩, ⟨16, true, (86991/500000)⟩, ⟨15, true, (144837/1000000)⟩, ⟨28, true, (117747/1000000)⟩, ⟨569, true, (285611/1000000)⟩, ⟨156, true, (308089/1000000)⟩, ⟨245, true, (76869/200000)⟩, ⟨237, true, (13593/40000)⟩, ⟨89, true, (214333/500000)⟩, ⟨18, true, (205179/500000)⟩, ⟨56, true, (169201/500000)⟩, ⟨48, true, (167893/500000)⟩, ⟨678, true, (32401/200000)⟩, ⟨367, true, (115867/1000000)⟩, ⟨67, true, (76201/500000)⟩, ⟨578, true, (172873/1000000)⟩, ⟨478, true, (148291/1000000)⟩, ⟨17, true, (19383/125000)⟩, ⟨259, true, (63969/200000)⟩, ⟨25, true, (19167/50000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨359, false, (747077/1000000)⟩, ⟨135, false, (54431/62500)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 27, 28, 29, 39, 40, 50, 51, 53, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 80, [63, 18, 14, 13, 28, 67, 40], ⟨269, true, (14739/125000)⟩⟩, ⟨.polynomial 23, [60, 68, 3, 32, 57, 22, 40], ⟨346, true, (131781/1000000)⟩⟩, ⟨.polynomial 24, [59, 69, 17, 33, 58, 71, 41], ⟨356, true, (184661/1000000)⟩⟩, ⟨.polynomial 29, [32, 55, 65, 11, 73, 68, 37], ⟨27, true, (49389/250000)⟩⟩, ⟨.polynomial 31, [16, 30, 23, 13, 73, 56, 37], ⟨47, true, (15879/100000)⟩⟩, ⟨.polynomial 32, [58, 32, 74, 57, 26, 56, 48], ⟨178, true, (159697/1000000)⟩⟩, ⟨.polynomial 35, [2, 76, 68], ⟨25, true, (95889/250000)⟩⟩, ⟨.polynomial 38, [12, 18, 63], ⟨13, true, (190047/500000)⟩⟩]
def state71 : List Endpoint := [⟨13, true, (190047/500000)⟩, ⟨25, true, (95889/250000)⟩, ⟨178, true, (159697/1000000)⟩, ⟨47, true, (15879/100000)⟩, ⟨27, true, (49389/250000)⟩, ⟨356, true, (184661/1000000)⟩, ⟨346, true, (131781/1000000)⟩, ⟨269, true, (14739/125000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 41, [3, 78, 17], ⟨45, true, (359599/1000000)⟩⟩, ⟨.polynomial 44, [20, 76, 10], ⟨18, true, (16431/40000)⟩⟩, ⟨.polynomial 49, [72, 13, 61], ⟨125, true, (187663/500000)⟩⟩, ⟨.polynomial 81, [20, 63, 62], ⟨145, true, (293809/1000000)⟩⟩, ⟨.polynomial 51, [63, 37, 6], ⟨158, true, (42557/100000)⟩⟩, ⟨.polynomial 53, [5, 45], ⟨17, true, (155339/1000000)⟩⟩, ⟨.polynomial 54, [28, 55], ⟨59, true, (28997/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [62, 77, 85, 11, 28, 55], ⟨78, false, (604651/1000000)⟩⟩]
def state72 : List Endpoint := [⟨78, false, (604651/1000000)⟩, ⟨59, true, (28997/200000)⟩, ⟨17, true, (155339/1000000)⟩, ⟨158, true, (42557/100000)⟩, ⟨145, true, (293809/1000000)⟩, ⟨125, true, (187663/500000)⟩, ⟨18, true, (16431/40000)⟩, ⟨45, true, (359599/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [63, 78, 86, 12, 7, 32], ⟨457, true, (53923/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 14, 37, 22, 85, 24, 67], ⟨169, true, (20749/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [63, 74, 29, 23, 87, 48, 5], ⟨568, true, (242391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [51, 42, 43, 24, 40, 77, 45], ⟨468, true, (74921/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [63, 3, 90, 15, 88, 26, 70], ⟨179, true, (97029/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [62, 70, 45, 91, 93, 18], ⟨357, true, (162233/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [63, 71, 46, 92, 14, 58, 78], ⟨137, false, (230973/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [64, 72, 47, 93, 44, 76, 3], ⟨478, true, (74161/500000)⟩⟩]
def state73 : List Endpoint := [⟨478, true, (74161/500000)⟩, ⟨137, false, (230973/500000)⟩, ⟨357, true, (162233/1000000)⟩, ⟨179, true, (97029/1000000)⟩, ⟨468, true, (74921/500000)⟩, ⟨568, true, (242391/1000000)⟩, ⟨169, true, (20749/200000)⟩, ⟨457, true, (53923/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [65, 73, 48, 94, 93, 5], ⟨578, true, (43223/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [65, 6, 92, 45, 37, 15], ⟨16, true, (2721/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [66, 7, 93, 46, 72, 56], ⟨356, false, (402227/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 49, 94, 51, 101, 44, 93], ⟨236, true, (130963/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [66, 84, 28, 0, 44, 88, 16], ⟨456, true, (198373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 85, 29, 1, 33, 83, 8], ⟨679, true, (6227/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 32, 30, 94, 96, 88, 40], ⟨368, true, (24437/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [66, 79, 85, 9, 87, 46, 13], ⟨167, true, (30527/250000)⟩⟩]
def state74 : List Endpoint := [⟨167, true, (30527/250000)⟩, ⟨368, true, (24437/250000)⟩, ⟨679, true, (6227/62500)⟩, ⟨456, true, (198373/1000000)⟩, ⟨236, true, (130963/1000000)⟩, ⟨356, false, (402227/1000000)⟩, ⟨16, true, (2721/15625)⟩, ⟨578, true, (43223/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨167, true, (30527/250000)⟩, ⟨368, true, (24437/250000)⟩, ⟨679, true, (6227/62500)⟩, ⟨456, true, (198373/1000000)⟩, ⟨236, true, (130963/1000000)⟩, ⟨356, false, (402227/1000000)⟩, ⟨16, true, (2721/15625)⟩, ⟨578, true, (43223/250000)⟩, ⟨478, true, (74161/500000)⟩, ⟨137, false, (230973/500000)⟩, ⟨179, true, (97029/1000000)⟩, ⟨468, true, (74921/500000)⟩, ⟨568, true, (242391/1000000)⟩, ⟨457, true, (53923/500000)⟩, ⟨59, true, (28997/200000)⟩, ⟨17, true, (155339/1000000)⟩, ⟨125, true, (187663/500000)⟩, ⟨25, true, (95889/250000)⟩, ⟨47, true, (15879/100000)⟩, ⟨356, true, (184661/1000000)⟩, ⟨346, true, (131781/1000000)⟩, ⟨269, true, (14739/125000)⟩, ⟨168, true, (143793/1000000)⟩, ⟨36, true, (14139/125000)⟩, ⟨56, true, (169201/500000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨38, true, (99139/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨158, false, (51270645657/62500000000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨18, false, (187773/250000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨15, false, (10220672163/15625000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨35, false, (54431/62500)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (9379004977/20000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (14678119059/31250000000)⟩, ⟨345, true, (8069/62500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (127279042597/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 17, 18, 21, 25, 27, 29, 30, 31, 33, 37, 52, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 44, 45, 13, 64, 24, 6], ⟨67, true, (76269/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [30, 45, 46, 14, 21, 20, 50], ⟨367, true, (927/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [31, 46, 47, 15, 13, 14, 24], ⟨678, true, (32429/200000)⟩⟩, ⟨.polynomial 57, [26, 9, 52], ⟨13, true, (11883/31250)⟩⟩, ⟨.polynomial 58, [22, 67, 17], ⟨45, true, (89909/250000)⟩⟩, ⟨.polynomial 59, [69, 65, 16], ⟨48, true, (167921/500000)⟩⟩, ⟨.polynomial 60, [69, 5, 48], ⟨56, true, (169269/500000)⟩⟩, ⟨.polynomial 61, [40, 0, 67], ⟨568, false, (222021/500000)⟩⟩]
def state75 : List Endpoint := [⟨568, false, (222021/500000)⟩, ⟨56, true, (169269/500000)⟩, ⟨48, true, (167921/500000)⟩, ⟨45, true, (89909/250000)⟩, ⟨13, true, (11883/31250)⟩, ⟨678, true, (32429/200000)⟩, ⟨367, true, (927/8000)⟩, ⟨67, true, (76269/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 62, [14, 68, 30], ⟨18, true, (410937/1000000)⟩⟩, ⟨.polynomial 64, [13, 63, 7], ⟨237, true, (169919/500000)⟩⟩, ⟨.polynomial 65, [14, 31, 58], ⟨239, true, (547/1600)⟩⟩, ⟨.polynomial 1, [68, 67, 14], ⟨245, true, (384373/1000000)⟩⟩, ⟨.polynomial 68, [56, 54, 12], ⟨156, true, (77027/250000)⟩⟩, ⟨.polynomial 70, [55, 54, 15], ⟨569, true, (4463/15625)⟩⟩, ⟨.polynomial 71, [81, 76, 31, 40, 53], ⟨28, true, (29443/250000)⟩⟩, ⟨.polynomial 2, [80, 76, 11, 29, 52], ⟨15, true, (72473/500000)⟩⟩]
def state76 : List Endpoint := [⟨15, true, (72473/500000)⟩, ⟨28, true, (29443/250000)⟩, ⟨569, true, (4463/15625)⟩, ⟨156, true, (77027/250000)⟩, ⟨245, true, (384373/1000000)⟩, ⟨239, true, (547/1600)⟩, ⟨237, true, (169919/500000)⟩, ⟨18, true, (410937/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 85, [0, 76, 9, 7, 49], ⟨16, true, (87141/500000)⟩⟩, ⟨.polynomial 72, [67, 18, 42, 66, 22], ⟨138, true, (68819/500000)⟩⟩, ⟨.polynomial 74, [13, 73, 81, 6, 58], ⟨457, true, (6741/62500)⟩⟩, ⟨.polynomial 75, [15, 64, 34, 71, 28], ⟨14, true, (469/2000)⟩⟩, ⟨.polynomial 15, [16, 63, 81, 70, 55], ⟨139, true, (24147/200000)⟩⟩, ⟨.polynomial 77, [73, 31, 0, 66, 30], ⟨149, true, (30741/250000)⟩⟩, ⟨.polynomial 84, [15, 23, 82, 41, 14], ⟨36, true, (56599/500000)⟩⟩, ⟨.polynomial 18, [13, 37, 70, 40, 12, 86, 62], ⟨279, true, (134041/1000000)⟩⟩]
def state77 : List Endpoint := [⟨279, true, (134041/1000000)⟩, ⟨36, true, (56599/500000)⟩, ⟨149, true, (30741/250000)⟩, ⟨139, true, (24147/200000)⟩, ⟨14, true, (469/2000)⟩, ⟨457, true, (6741/62500)⟩, ⟨138, true, (68819/500000)⟩, ⟨16, true, (87141/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 20, [76, 17, 73, 19, 44, 8, 63], ⟨146, true, (6073/25000)⟩⟩, ⟨.polynomial 22, [74, 87, 26, 9, 7, 18, 64], ⟨168, true, (143881/1000000)⟩⟩, ⟨.polynomial 83, [42, 86, 13, 11, 82, 17, 59], ⟨126, true, (31239/250000)⟩⟩, ⟨.polynomial 24, [77, 87, 14, 53, 76, 89, 59], ⟨356, true, (23083/125000)⟩⟩, ⟨.polynomial 29, [45, 73, 83, 8, 91, 86, 57], ⟨27, true, (98837/500000)⟩⟩, ⟨.polynomial 31, [13, 37, 20, 10, 91, 74, 57], ⟨47, true, (79457/500000)⟩⟩, ⟨.polynomial 32, [76, 45, 92, 75, 24, 74, 66], ⟨178, true, (159741/1000000)⟩⟩, ⟨.polynomial 41, [1, 94, 12], ⟨45, true, (35977/100000)⟩⟩]
def state78 : List Endpoint := [⟨45, true, (35977/100000)⟩, ⟨178, true, (159741/1000000)⟩, ⟨47, true, (79457/500000)⟩, ⟨27, true, (98837/500000)⟩, ⟨356, true, (23083/125000)⟩, ⟨126, true, (31239/250000)⟩, ⟨168, true, (143881/1000000)⟩, ⟨146, true, (6073/25000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨45, true, (35977/100000)⟩, ⟨178, true, (159741/1000000)⟩, ⟨47, true, (79457/500000)⟩, ⟨27, true, (98837/500000)⟩, ⟨356, true, (23083/125000)⟩, ⟨126, true, (31239/250000)⟩, ⟨168, true, (143881/1000000)⟩, ⟨146, true, (6073/25000)⟩, ⟨279, true, (134041/1000000)⟩, ⟨36, true, (56599/500000)⟩, ⟨149, true, (30741/250000)⟩, ⟨457, true, (6741/62500)⟩, ⟨138, true, (68819/500000)⟩, ⟨16, true, (87141/500000)⟩, ⟨15, true, (72473/500000)⟩, ⟨28, true, (29443/250000)⟩, ⟨569, true, (4463/15625)⟩, ⟨245, true, (384373/1000000)⟩, ⟨237, true, (169919/500000)⟩, ⟨56, true, (169269/500000)⟩, ⟨48, true, (167921/500000)⟩, ⟨678, true, (32429/200000)⟩, ⟨367, true, (927/8000)⟩, ⟨67, true, (76269/500000)⟩, ⟨578, true, (43223/250000)⟩, ⟨478, true, (74161/500000)⟩, ⟨358, true, (102397/1000000)⟩, ⟨37, false, (302457/500000)⟩, ⟨145, false, (16571880941/31250000000)⟩, ⟨124, false, (27240947441/31250000000)⟩, ⟨123, false, (327039680443/500000000000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨56, false, (31480653749/62500000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨13, false, (10220672163/15625000000)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (8069/62500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 22, 25, 26, 29, 30, 31, 39, 40, 57, 59, 61, 62, 63, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 79, 81, 83, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 44, [13, 50, 6], ⟨18, true, (411163/1000000)⟩⟩, ⟨.polynomial 81, [12, 42, 41], ⟨145, true, (9183/31250)⟩⟩, ⟨.polynomial 51, [42, 26, 3], ⟨158, true, (425633/1000000)⟩⟩, ⟨.polynomial 54, [19, 35], ⟨59, true, (36249/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [40, 50, 57, 7, 19, 35], ⟨78, false, (75581/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [41, 51, 58, 8, 5, 22], ⟨457, true, (863/8000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [41, 49, 19, 15, 58, 32, 3], ⟨568, true, (48489/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 29, 30, 16, 27, 51, 32], ⟨468, true, (14987/100000)⟩⟩]
def state79 : List Endpoint := [⟨468, true, (14987/100000)⟩, ⟨568, true, (48489/200000)⟩, ⟨457, true, (863/8000)⟩, ⟨78, false, (75581/125000)⟩, ⟨59, true, (36249/250000)⟩, ⟨158, true, (425633/1000000)⟩, ⟨145, true, (9183/31250)⟩, ⟨18, true, (411163/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [41, 2, 61, 10, 59, 18, 47], ⟨179, true, (48519/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [40, 2, 59, 28, 23, 8], ⟨16, true, (174369/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [5, 31, 60, 33, 67, 28, 59], ⟨236, true, (26193/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [41, 54, 16, 0, 28, 56, 9], ⟨456, true, (198387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [42, 55, 17, 1, 20, 54, 3], ⟨679, true, (99643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 20, 18, 61, 62, 57, 25], ⟨368, true, (48881/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 54, 55, 8, 68, 33, 4], ⟨67, true, (38153/250000)⟩⟩, ⟨.polynomial 57, [24, 5, 58], ⟨13, true, (380567/1000000)⟩⟩]
def state80 : List Endpoint := [⟨13, true, (380567/1000000)⟩, ⟨67, true, (38153/250000)⟩, ⟨368, true, (48881/500000)⟩, ⟨679, true, (99643/1000000)⟩, ⟨456, true, (198387/1000000)⟩, ⟨236, true, (26193/200000)⟩, ⟨16, true, (174369/1000000)⟩, ⟨179, true, (48519/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨13, true, (380567/1000000)⟩, ⟨67, true, (38153/250000)⟩, ⟨368, true, (48881/500000)⟩, ⟨679, true, (99643/1000000)⟩, ⟨456, true, (198387/1000000)⟩, ⟨16, true, (174369/1000000)⟩, ⟨468, true, (14987/100000)⟩, ⟨457, true, (863/8000)⟩, ⟨59, true, (36249/250000)⟩, ⟨47, true, (79457/500000)⟩, ⟨356, true, (23083/125000)⟩, ⟨168, true, (143881/1000000)⟩, ⟨58, false, (27361850793/31250000000)⟩, ⟨39, false, (412819203297/500000000000)⟩, ⟨25, false, (64152851/100000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 6, 8, 10, 12, 18, 20, 22, 47, 50, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 58, [9, 29, 7], ⟨45, true, (359789/1000000)⟩⟩, ⟨.polynomial 59, [31, 27, 7], ⟨48, true, (33587/100000)⟩⟩, ⟨.polynomial 60, [31, 3, 18], ⟨56, true, (84653/250000)⟩⟩, ⟨.polynomial 61, [15, 0, 29], ⟨568, false, (6937/15625)⟩⟩, ⟨.polynomial 62, [9, 30, 15], ⟨18, true, (329/800)⟩⟩, ⟨.polynomial 1, [29, 28, 9], ⟨245, true, (384387/1000000)⟩⟩, ⟨.polynomial 70, [22, 21, 9], ⟨569, true, (285643/1000000)⟩⟩, ⟨.polynomial 2, [38, 34, 7, 15, 20], ⟨15, true, (72503/500000)⟩⟩]
def state81 : List Endpoint := [⟨15, true, (72503/500000)⟩, ⟨569, true, (285643/1000000)⟩, ⟨245, true, (384387/1000000)⟩, ⟨18, true, (329/800)⟩, ⟨568, false, (6937/15625)⟩, ⟨56, true, (84653/250000)⟩, ⟨48, true, (33587/100000)⟩, ⟨45, true, (359789/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 85, [0, 34, 5, 3, 20], ⟨16, true, (43611/250000)⟩⟩, ⟨.polynomial 74, [8, 31, 38, 3, 23], ⟨457, true, (2697/25000)⟩⟩, ⟨.polynomial 84, [7, 12, 36, 20, 6], ⟨36, true, (28311/250000)⟩⟩, ⟨.polynomial 38, [0, 2, 31], ⟨13, true, (23793/62500)⟩⟩, ⟨.polynomial 81, [2, 31, 30], ⟨145, true, (7347/25000)⟩⟩, ⟨.polynomial 86, [0], ⟨134, false, (17653/25000)⟩⟩]
def state82 : List Endpoint := [⟨134, false, (17653/25000)⟩, ⟨145, true, (7347/25000)⟩, ⟨13, true, (23793/62500)⟩, ⟨36, true, (28311/250000)⟩, ⟨457, true, (2697/25000)⟩, ⟨16, true, (43611/250000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-23793/62500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-33587/100000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((17653/25000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-285643/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-84653/250000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]),(-1,[3])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (23793/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((23793/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (33587/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((33587/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (17653/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((17653/25000):ℚ):ℝ) at he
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
  · have he := hb (⟨569, true, (285643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((285643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (84653/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((84653/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((627/5000),(10873/25000)), ((62071/500000),(223777/500000)), ((561297/1000000),(216351/250000)), ((461057/1000000),(816349/1000000)), ((461057/1000000),(216351/250000)), ((17659/31250),(874541/1000000)), ((290679/1000000),(543473/1000000)), ((218389/1000000),(422003/1000000)), ((287557/1000000),(27837/40000)), ((58569/100000),(220/251)), ((376793/500000),1), ((62697/500000),(241127/500000)), ((62071/500000),(250223/500000)), ((734857/1000000),1)]

def box0 : Box := [((24897/200000),(109599/250000)), ((123829/1000000),(227823/500000)), ((550641/1000000),(54431/62500)), ((46029/100000),(422383/500000)), ((91489/200000),(54431/62500)), ((561607/1000000),(437759/500000)), ((72301/250000),(274449/500000)), ((27177/125000),(442261/1000000)), ((276813/1000000),(701603/1000000)), ((578769/1000000),(220/251)), ((374427/500000),1), ((6221/50000),(15903/31250)), ((123819/1000000),(101433/200000)), ((144543/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24897/200000)⟩, ⟨1,1,true,(123829/1000000)⟩, ⟨2,2,true,(550641/1000000)⟩, ⟨3,0,false,(109599/250000)⟩, ⟨3,5,true,(561607/1000000)⟩, ⟨4,3,true,(46029/100000)⟩, ⟨4,11,false,(15903/31250)⟩, ⟨5,10,true,(374427/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24897/200000),(109599/250000)), ((123829/1000000),(227823/500000)), ((550641/1000000),(217721/250000)), ((46029/100000),(824053/1000000)), ((91489/200000),(54431/62500)), ((561607/1000000),(437759/500000)), ((72301/250000),(137099/250000)), ((27177/125000),(442261/1000000)), ((276813/1000000),(701163/1000000)), ((578769/1000000),(220/251)), ((374427/500000),1), ((62243/500000),(15903/31250)), ((123829/1000000),(505897/1000000)), ((365363/500000),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(123829/1000000)⟩, ⟨7,11,true,(62243/500000)⟩, ⟨8,2,false,(217721/250000)⟩, ⟨9,3,false,(824053/1000000)⟩, ⟨10,13,true,(365363/500000)⟩, ⟨11,12,false,(505897/1000000)⟩, ⟨12,6,false,(137099/250000)⟩, ⟨13,8,false,(701163/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24897/200000),(109599/250000)), ((123829/1000000),(454827/1000000)), ((550641/1000000),(867061/1000000)), ((46029/100000),(824053/1000000)), ((91489/200000),(217721/250000)), ((561607/1000000),(437759/500000)), ((57877/200000),(137099/250000)), ((43497/200000),(433849/1000000)), ((283843/1000000),(701163/1000000)), ((583567/1000000),(220/251)), ((374427/500000),1), ((62243/500000),(15903/31250)), ((123829/1000000),(505897/1000000)), ((365363/500000),1)]
def cutGroup2 : List Cut := [⟨14,9,true,(583567/1000000)⟩, ⟨15,7,false,(433849/1000000)⟩, ⟨16,8,true,(283843/1000000)⟩, ⟨17,7,true,(43497/200000)⟩, ⟨18,1,false,(454827/1000000)⟩, ⟨18,6,true,(57877/200000)⟩, ⟨19,4,false,(217721/250000)⟩, ⟨20,2,false,(867061/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125147/1000000),(109599/250000)), ((24809/200000),(454827/1000000)), ((279453/500000),(867061/1000000)), ((46029/100000),(824053/1000000)), ((46029/100000),(867061/1000000)), ((561607/1000000),(874871/1000000)), ((57877/200000),(137099/250000)), ((43497/200000),(433849/1000000)), ((283843/1000000),(701163/1000000)), ((583567/1000000),(220/251)), ((374427/500000),1), ((62243/500000),(15903/31250)), ((3873/31250),(505897/1000000)), ((365363/500000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(867061/1000000)⟩, ⟨22,5,false,(874871/1000000)⟩, ⟨23,12,true,(3873/31250)⟩, ⟨24,1,true,(3873/31250)⟩, ⟨25,4,true,(46029/100000)⟩, ⟨0,0,true,(125147/1000000)⟩, ⟨1,1,true,(24809/200000)⟩, ⟨2,2,true,(279453/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125147/1000000),(54477/125000)), ((24809/200000),(454827/1000000)), ((279453/500000),(216733/250000)), ((115089/250000),(824053/1000000)), ((46029/100000),(867061/1000000)), ((282101/500000),(874871/1000000)), ((57877/200000),(137099/250000)), ((43497/200000),(433849/1000000)), ((283843/1000000),(701163/1000000)), ((583567/1000000),(220/251)), ((75163/100000),1), ((25033/200000),(488183/1000000)), ((24809/200000),(505897/1000000)), ((365363/500000),1)]
def cutGroup4 : List Cut := [⟨3,0,false,(54477/125000)⟩, ⟨3,5,true,(282101/500000)⟩, ⟨4,3,true,(115089/250000)⟩, ⟨4,11,false,(488183/1000000)⟩, ⟨5,10,true,(75163/100000)⟩, ⟨6,12,true,(24809/200000)⟩, ⟨7,11,true,(25033/200000)⟩, ⟨8,2,false,(216733/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((125147/1000000),(54477/125000)), ((24809/200000),(454827/1000000)), ((279453/500000),(216733/250000)), ((115089/250000),(204531/250000)), ((46029/100000),(867061/1000000)), ((282101/500000),(174967/200000)), ((57877/200000),(272553/500000)), ((43497/200000),(425557/1000000)), ((283843/1000000),(697399/1000000)), ((584779/1000000),(220/251)), ((75163/100000),1), ((25033/200000),(488183/1000000)), ((24809/200000),(50203/100000)), ((733807/1000000),1)]
def cutGroup5 : List Cut := [⟨9,3,false,(204531/250000)⟩, ⟨10,5,false,(174967/200000)⟩, ⟨10,13,true,(733807/1000000)⟩, ⟨11,12,false,(50203/100000)⟩, ⟨12,6,false,(272553/500000)⟩, ⟨13,8,false,(697399/1000000)⟩, ⟨14,9,true,(584779/1000000)⟩, ⟨15,7,false,(425557/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((125187/1000000),(54477/125000)), ((24809/200000),(449823/1000000)), ((279453/500000),(865789/1000000)), ((115089/250000),(204531/250000)), ((46029/100000),(216733/250000)), ((282101/500000),(174967/200000)), ((290397/1000000),(272553/500000)), ((27269/125000),(425557/1000000)), ((286371/1000000),(697399/1000000)), ((584779/1000000),(220/251)), ((75163/100000),1), ((125187/1000000),(488183/1000000)), ((24809/200000),(50203/100000)), ((733807/1000000),1)]
def cutGroup6 : List Cut := [⟨16,8,true,(286371/1000000)⟩, ⟨17,7,true,(27269/125000)⟩, ⟨18,1,false,(449823/1000000)⟩, ⟨18,6,true,(290397/1000000)⟩, ⟨19,4,false,(216733/250000)⟩, ⟨26,0,true,(125187/1000000)⟩, ⟨27,11,true,(125187/1000000)⟩, ⟨20,2,false,(865789/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31347/250000),(54477/125000)), ((124127/1000000),(449823/1000000)), ((561297/1000000),(865789/1000000)), ((115089/250000),(204531/250000)), ((115089/250000),(865789/1000000)), ((282101/500000),(43731/50000)), ((290397/1000000),(272553/500000)), ((27269/125000),(425557/1000000)), ((286371/1000000),(697399/1000000)), ((584779/1000000),(220/251)), ((75163/100000),1), ((125187/1000000),(488183/1000000)), ((124093/1000000),(50203/100000)), ((733807/1000000),1)]
def cutGroup7 : List Cut := [⟨21,4,false,(865789/1000000)⟩, ⟨22,5,false,(43731/50000)⟩, ⟨23,12,true,(124093/1000000)⟩, ⟨24,1,true,(124093/1000000)⟩, ⟨25,4,true,(115089/250000)⟩, ⟨0,0,true,(31347/250000)⟩, ⟨1,1,true,(124127/1000000)⟩, ⟨2,2,true,(561297/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31347/250000),(10873/25000)), ((124127/1000000),(449823/1000000)), ((561297/1000000),(865749/1000000)), ((461057/1000000),(204531/250000)), ((115089/250000),(865789/1000000)), ((17659/31250),(43731/50000)), ((290397/1000000),(272553/500000)), ((27269/125000),(425557/1000000)), ((286371/1000000),(697399/1000000)), ((584779/1000000),(220/251)), ((376793/500000),1), ((62697/500000),(241127/500000)), ((124127/1000000),(50203/100000)), ((733807/1000000),1)]
def cutGroup8 : List Cut := [⟨3,0,false,(10873/25000)⟩, ⟨3,5,true,(17659/31250)⟩, ⟨4,3,true,(461057/1000000)⟩, ⟨4,11,false,(241127/500000)⟩, ⟨5,10,true,(376793/500000)⟩, ⟨6,12,true,(124127/1000000)⟩, ⟨7,11,true,(62697/500000)⟩, ⟨8,2,false,(865749/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31347/250000),(10873/25000)), ((124127/1000000),(449823/1000000)), ((561297/1000000),(865749/1000000)), ((461057/1000000),(816349/1000000)), ((460921/1000000),(865789/1000000)), ((17659/31250),(437303/500000)), ((290397/1000000),(543473/1000000)), ((27269/125000),(425557/1000000)), ((286371/1000000),(27837/40000)), ((58569/100000),(220/251)), ((376793/500000),1), ((62697/500000),(241127/500000)), ((124127/1000000),(250223/500000)), ((734857/1000000),1)]
def cutGroup9 : List Cut := [⟨9,3,false,(816349/1000000)⟩, ⟨10,5,false,(437303/500000)⟩, ⟨10,13,true,(734857/1000000)⟩, ⟨11,4,true,(460921/1000000)⟩, ⟨11,12,false,(250223/500000)⟩, ⟨12,6,false,(543473/1000000)⟩, ⟨13,8,false,(27837/40000)⟩, ⟨14,9,true,(58569/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((627/5000),(10873/25000)), ((124127/1000000),(223777/500000)), ((561297/1000000),(216351/250000)), ((461057/1000000),(816349/1000000)), ((460921/1000000),(865749/1000000)), ((17659/31250),(437303/500000)), ((290679/1000000),(543473/1000000)), ((218389/1000000),(422003/1000000)), ((287557/1000000),(27837/40000)), ((58569/100000),(220/251)), ((376793/500000),1), ((62697/500000),(241127/500000)), ((124127/1000000),(250223/500000)), ((734857/1000000),1)]
def cutGroup10 : List Cut := [⟨15,7,false,(422003/1000000)⟩, ⟨16,8,true,(287557/1000000)⟩, ⟨17,7,true,(218389/1000000)⟩, ⟨18,1,false,(223777/500000)⟩, ⟨18,6,true,(290679/1000000)⟩, ⟨19,4,false,(865749/1000000)⟩, ⟨26,0,true,(627/5000)⟩, ⟨20,2,false,(216351/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,4,false,(216351/250000)⟩, ⟨22,5,false,(874541/1000000)⟩, ⟨23,12,true,(62071/500000)⟩, ⟨24,1,true,(62071/500000)⟩, ⟨25,4,true,(461057/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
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
  exact coordinate_bounds p hbox hs hstate82


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRmmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRmmmpmpmp
