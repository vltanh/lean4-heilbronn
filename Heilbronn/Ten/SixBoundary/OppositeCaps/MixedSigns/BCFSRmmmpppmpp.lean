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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRmmmpppmp

/-! The scalar contradiction of the BC/FS route Rmmmpppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpp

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (7,0,9) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-134444805441/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((35641820931/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((181229310607/5500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((55756293263/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1301010213/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((89396288441/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-251003757/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-15234269343/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((66286503527/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,8,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩]) ht9 (by rfl)
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨345, false, (1405471581/2500000000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨235, false, (187711/250000)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (19394429397/200000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (14171117513/50000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (56632919169/200000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (469339945393/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((469339945393/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (28107926339/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((28107926339/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (187711/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((187711/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174893/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174893/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1405471581/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1405471581/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (187711/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((187711/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (207906860449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((207906860449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (41115654307/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41115654307/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (187711/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((187711/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (174395460309/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((174395460309/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (16446413041/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((16446413041/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (208518379699/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((208518379699/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16446413041/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16446413041/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174893/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174893/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (82800776041/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((82800776041/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1490559433553/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1490559433553/2750000000000))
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
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (19394429397/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-19394429397/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (341901599/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-341901599/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (21892073661/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21892073661/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25107/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25107/200000))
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
    floor_seed hs (2,5,1) true (14171117513/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-14171117513/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (29667162919/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-29667162919/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (56632919169/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmmmpppmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-56632919169/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (-1,[369, 25]), (1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 3 4 5
def clause : Clause := [[(-1,[34, 579]), (-1,[345, 79]), (1,[45, 379]), (-1,[35, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (7,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(1,[35, 69]), (-1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (-1,[56, 136]), (1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (-1,[569, 23]), (1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C86

namespace C87
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    signed_clause hs C86.terms (by
      have h := p.upper_area.2
      norm_num [C86.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    signed_clause hs C95.terms (by
      have h := p.upper_area.1
      norm_num [C95.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 23], ⟨367, false, (54923/200000)⟩⟩, ⟨.polynomial 1, [52, 50, 35], ⟨245, true, (70743/250000)⟩⟩, ⟨.polynomial 2, [69, 60, 68, 61, 15], ⟨15, true, (10849/100000)⟩⟩, ⟨.polynomial 3, [55, 52, 54, 53, 10], ⟨126, true, (51089/500000)⟩⟩, ⟨.polynomial 4, [71, 44, 68, 46, 20], ⟨358, true, (120247/1000000)⟩⟩, ⟨.polynomial 5, [73, 43, 70, 46, 19], ⟨346, true, (101927/1000000)⟩⟩, ⟨.polynomial 6, [73, 44, 71, 45, 20], ⟨356, true, (159977/1000000)⟩⟩, ⟨.polynomial 7, [48, 39, 47, 42, 11], ⟨148, true, (118583/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (118583/1000000)⟩, ⟨356, true, (159977/1000000)⟩, ⟨346, true, (101927/1000000)⟩, ⟨358, true, (120247/1000000)⟩, ⟨126, true, (51089/500000)⟩, ⟨15, true, (10849/100000)⟩, ⟨245, true, (70743/250000)⟩, ⟨367, false, (54923/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [50, 37, 49, 39, 9], ⟨349, true, (238069/1000000)⟩⟩, ⟨.polynomial 9, [76, 57, 69, 64, 27], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 10, [77, 41, 69, 52, 22], ⟨359, true, (297537/1000000)⟩⟩, ⟨.polynomial 11, [78, 35, 8, 0, 14], ⟨59, true, (110721/1000000)⟩⟩, ⟨.polynomial 12, [78, 47, 9, 53, 15], ⟨14, true, (17917/125000)⟩⟩, ⟨.polynomial 13, [79, 37, 71, 52, 24], ⟨139, true, (101309/1000000)⟩⟩, ⟨.polynomial 14, [56, 72, 49, 77, 55, 2, 17], ⟨49, true, (157803/1000000)⟩⟩, ⟨.polynomial 15, [81, 64, 53, 87, 80, 65, 24], ⟨16, true, (104219/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (104219/1000000)⟩, ⟨49, true, (157803/1000000)⟩, ⟨139, true, (101309/1000000)⟩, ⟨14, true, (17917/125000)⟩, ⟨59, true, (110721/1000000)⟩, ⟨359, true, (297537/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨349, true, (238069/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [81, 63, 52, 88, 79, 65, 25], ⟨69, true, (103671/1000000)⟩⟩, ⟨.polynomial 17, [50, 63, 38, 69, 44, 67, 17], ⟨127, true, (33729/200000)⟩⟩, ⟨.polynomial 18, [45, 85, 74, 60, 3, 8, 20], ⟨47, true, (12907/100000)⟩⟩, ⟨.polynomial 19, [17, 57, 68, 60, 70, 58, 27], ⟨456, true, (163769/1000000)⟩⟩, ⟨.polynomial 20, [0, 6, 42, 61, 51, 58, 23], ⟨469, true, (188339/1000000)⟩⟩, ⟨.polynomial 21, [93, 51, 69, 8, 81, 73, 22], ⟨27, true, (29679/200000)⟩⟩, ⟨.polynomial 22, [89, 50, 17, 3, 86, 55, 32], ⟨347, true, (121573/1000000)⟩⟩, ⟨.polynomial 23, [90, 50, 11, 0, 86, 56, 25], ⟨47, true, (138443/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (138443/1000000)⟩, ⟨347, true, (121573/1000000)⟩, ⟨27, true, (29679/200000)⟩, ⟨469, true, (188339/1000000)⟩, ⟨456, true, (163769/1000000)⟩, ⟨47, true, (12907/100000)⟩, ⟨127, true, (33729/200000)⟩, ⟨69, true, (103671/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 53, 21, 15, 90, 55, 27], ⟨49, true, (96179/500000)⟩⟩, ⟨.polynomial 25, [86, 52, 48, 0, 85, 4, 25], ⟨67, true, (130719/1000000)⟩⟩, ⟨.polynomial 26, [52, 53, 49, 55, 51, 5, 26], ⟨167, true, (111031/1000000)⟩⟩, ⟨.polynomial 27, [95, 48, 69, 83, 94, 54, 39], ⟨379, true, (9289/62500)⟩⟩, ⟨.polynomial 28, [95, 48, 25, 0, 94, 49, 31], ⟨79, true, (60959/500000)⟩⟩, ⟨.polynomial 29, [27, 49, 79, 56, 81, 50, 30], ⟨279, true, (172227/1000000)⟩⟩, ⟨.polynomial 30, [72, 50, 69, 57, 71, 51, 31], ⟨379, true, (207/1250)⟩⟩, ⟨.polynomial 31, [9, 91, 79], ⟨25, true, (66879/200000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (66879/200000)⟩, ⟨379, true, (207/1250)⟩, ⟨279, true, (172227/1000000)⟩, ⟨79, true, (60959/500000)⟩, ⟨379, true, (9289/62500)⟩, ⟨167, true, (111031/1000000)⟩, ⟨67, true, (130719/1000000)⟩, ⟨49, true, (96179/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [97, 94, 26], ⟨34, true, (287927/1000000)⟩⟩, ⟨.polynomial 33, [48, 93, 23], ⟨37, false, (325161/500000)⟩⟩, ⟨.polynomial 34, [99, 18, 72], ⟨13, true, (290219/1000000)⟩⟩, ⟨.polynomial 35, [100, 9, 72], ⟨37, true, (316719/1000000)⟩⟩, ⟨.polynomial 36, [101, 19, 72], ⟨39, true, (289671/1000000)⟩⟩, ⟨.polynomial 37, [13, 97, 70], ⟨45, true, (324443/1000000)⟩⟩, ⟨.polynomial 38, [98, 12, 61], ⟨56, true, (316719/1000000)⟩⟩, ⟨.polynomial 39, [93, 88, 32], ⟨235, true, (345977/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (345977/1000000)⟩, ⟨56, true, (316719/1000000)⟩, ⟨45, true, (324443/1000000)⟩, ⟨39, true, (289671/1000000)⟩, ⟨37, true, (316719/1000000)⟩, ⟨13, true, (290219/1000000)⟩, ⟨37, false, (325161/500000)⟩, ⟨34, true, (287927/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨235, true, (345977/1000000)⟩, ⟨56, true, (316719/1000000)⟩, ⟨45, true, (324443/1000000)⟩, ⟨39, true, (289671/1000000)⟩, ⟨37, true, (316719/1000000)⟩, ⟨13, true, (290219/1000000)⟩, ⟨37, false, (325161/500000)⟩, ⟨34, true, (287927/1000000)⟩, ⟨25, true, (66879/200000)⟩, ⟨379, true, (207/1250)⟩, ⟨279, true, (172227/1000000)⟩, ⟨79, true, (60959/500000)⟩, ⟨167, true, (111031/1000000)⟩, ⟨67, true, (130719/1000000)⟩, ⟨27, true, (29679/200000)⟩, ⟨469, true, (188339/1000000)⟩, ⟨456, true, (163769/1000000)⟩, ⟨127, true, (33729/200000)⟩, ⟨139, true, (101309/1000000)⟩, ⟨14, true, (17917/125000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (118583/1000000)⟩, ⟨356, true, (159977/1000000)⟩, ⟨126, true, (51089/500000)⟩, ⟨15, true, (10849/100000)⟩, ⟨367, false, (54923/200000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41115654307/62500000000)⟩, ⟨235, false, (187711/250000)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨28, false, (1490559433553/2750000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 22, 26, 27, 30, 32, 33, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 97, 98, 100, 104, 105, 107, 109, 110, 111, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [68, 67, 16], ⟨245, true, (349769/1000000)⟩⟩, ⟨.polynomial 41, [69, 63, 16], ⟨249, true, (374339/1000000)⟩⟩, ⟨.polynomial 42, [68, 19, 50], ⟨125, true, (70929/200000)⟩⟩, ⟨.polynomial 43, [69, 13, 48], ⟨259, true, (358227/1000000)⟩⟩, ⟨.polynomial 44, [24, 13, 49], ⟨359, true, (389743/1000000)⟩⟩, ⟨.polynomial 45, [53, 51, 17], ⟨156, true, (297031/1000000)⟩⟩, ⟨.polynomial 46, [11, 12], ⟨17, true, (52863/500000)⟩⟩, ⟨.polynomial 47, [8, 44], ⟨46, true, (12887/125000)⟩⟩]
def state5 : List Endpoint := [⟨46, true, (12887/125000)⟩, ⟨17, true, (52863/500000)⟩, ⟨156, true, (297031/1000000)⟩, ⟨359, true, (389743/1000000)⟩, ⟨259, true, (358227/1000000)⟩, ⟨125, true, (70929/200000)⟩, ⟨249, true, (374339/1000000)⟩, ⟨245, true, (349769/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [17, 33], ⟨679, true, (60573/500000)⟩⟩, ⟨.polynomial 49, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 50, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [55, 79, 3, 90, 54, 48], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 80, 4, 91, 87, 82, 71], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [56, 79, 87, 27, 3, 47], ⟨237, false, (145501/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [57, 80, 88, 28, 58, 46], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 81, 89, 29, 92, 15], ⟨357, true, (14017/100000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (14017/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (145501/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨12, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (60573/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 79, 88, 95, 35, 85, 37], ⟨146, true, (22991/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [57, 39, 18, 93, 22, 41], ⟨16, true, (116651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [58, 40, 19, 94, 58], ⟨356, false, (232373/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 41, 20, 95, 92, 37, 66], ⟨169, true, (96009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 4, 94, 24, 93, 38, 67], ⟨179, true, (93883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [60, 78, 3, 97, 28, 81], ⟨346, true, (513/5000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [10, 68, 35, 96, 27, 51, 79], ⟨137, false, (271161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 0,2, true⟩, [56, 80, 46, 94, 13, 12], ⟨26, false, (213799/1000000)⟩⟩]
def state7 : List Endpoint := [⟨26, false, (213799/1000000)⟩, ⟨137, false, (271161/500000)⟩, ⟨346, true, (513/5000)⟩, ⟨179, true, (93883/1000000)⟩, ⟨169, true, (96009/1000000)⟩, ⟨356, false, (232373/500000)⟩, ⟨16, true, (116651/1000000)⟩, ⟨146, true, (22991/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [57, 81, 47, 95, 23, 85, 78], ⟨456, true, (17893/100000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [11, 81, 89, 96, 105, 30, 18], ⟨16, true, (126547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [12, 82, 90, 97, 104, 29, 37], ⟨69, true, (129047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [59, 2, 94, 95, 25, 23], ⟨269, true, (98737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [60, 3, 95, 96, 59, 55], ⟨156, false, (683219/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [55, 74, 78, 82, 110, 37, 107], ⟨27, true, (22211/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [56, 75, 79, 83, 37, 107, 33], ⟨37, true, (11523/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [57, 76, 80, 84, 23, 32, 4], ⟨67, true, (150567/1000000)⟩⟩]
def state8 : List Endpoint := [⟨67, true, (150567/1000000)⟩, ⟨37, true, (11523/31250)⟩, ⟨27, true, (22211/125000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨269, true, (98737/1000000)⟩, ⟨69, true, (129047/1000000)⟩, ⟨16, true, (126547/1000000)⟩, ⟨456, true, (17893/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨67, true, (150567/1000000)⟩, ⟨37, true, (11523/31250)⟩, ⟨27, true, (22211/125000)⟩, ⟨156, false, (683219/1000000)⟩, ⟨269, true, (98737/1000000)⟩, ⟨69, true, (129047/1000000)⟩, ⟨16, true, (126547/1000000)⟩, ⟨456, true, (17893/100000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨137, false, (271161/500000)⟩, ⟨346, true, (513/5000)⟩, ⟨179, true, (93883/1000000)⟩, ⟨169, true, (96009/1000000)⟩, ⟨356, false, (232373/500000)⟩, ⟨146, true, (22991/125000)⟩, ⟨357, true, (14017/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (145501/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨679, true, (60573/500000)⟩, ⟨46, true, (12887/125000)⟩, ⟨156, true, (297031/1000000)⟩, ⟨359, true, (389743/1000000)⟩, ⟨259, true, (358227/1000000)⟩, ⟨125, true, (70929/200000)⟩, ⟨235, true, (345977/1000000)⟩, ⟨45, true, (324443/1000000)⟩, ⟨379, true, (207/1250)⟩, ⟨469, true, (188339/1000000)⟩, ⟨139, true, (101309/1000000)⟩, ⟨356, true, (159977/1000000)⟩, ⟨367, false, (54923/200000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (341901599/781250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 28, 29, 32, 34, 41, 47, 50, 54, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [33, 49, 53, 57, 70, 25, 66], ⟨127, true, (110237/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [34, 50, 54, 58, 63, 61, 31], ⟨137, true, (58659/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [35, 51, 55, 59, 12, 33, 60], ⟨367, true, (108173/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [36, 52, 56, 60, 17, 25, 15], ⟨167, true, (76631/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [7, 0, 54, 56, 67, 66, 14], ⟨347, true, (76689/500000)⟩⟩, ⟨.polynomial 51, [82, 47], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 52, [29, 51], ⟨59, true, (25129/200000)⟩⟩, ⟨.polynomial 0, [4, 57], ⟨35, true, (708023/1000000)⟩⟩]
def state9 : List Endpoint := [⟨35, true, (708023/1000000)⟩, ⟨59, true, (25129/200000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨347, true, (76689/500000)⟩, ⟨167, true, (76631/500000)⟩, ⟨367, true, (108173/1000000)⟩, ⟨137, true, (58659/250000)⟩, ⟨127, true, (110237/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [86, 29, 77], ⟨24, true, (36137/125000)⟩⟩, ⟨.polynomial 54, [11, 84, 76], ⟨25, true, (45461/125000)⟩⟩, ⟨.polynomial 55, [86, 16, 69], ⟨13, true, (312547/1000000)⟩⟩, ⟨.polynomial 56, [87, 84, 29], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 57, [88, 17, 70], ⟨39, true, (315047/1000000)⟩⟩, ⟨.polynomial 58, [88, 13, 63], ⟨56, true, (336567/1000000)⟩⟩, ⟨.polynomial 59, [86, 79, 11], ⟨237, true, (294173/1000000)⟩⟩, ⟨.polynomial 1, [84, 83, 22], ⟨245, true, (36493/100000)⟩⟩]
def state10 : List Endpoint := [⟨245, true, (36493/100000)⟩, ⟨237, true, (294173/1000000)⟩, ⟨56, true, (336567/1000000)⟩, ⟨39, true, (315047/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨13, true, (312547/1000000)⟩, ⟨25, true, (45461/125000)⟩, ⟨24, true, (36137/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [85, 20, 45], ⟨249, true, (95019/250000)⟩⟩, ⟨.polynomial 61, [84, 16, 69], ⟨125, true, (203237/500000)⟩⟩, ⟨.polynomial 62, [33, 16, 70], ⟨135, true, (233903/500000)⟩⟩, ⟨.polynomial 63, [34, 47, 68], ⟨359, true, (39877/100000)⟩⟩, ⟨.polynomial 64, [72, 70, 16], ⟨156, true, (169631/500000)⟩⟩, ⟨.polynomial 65, [71, 70, 41], ⟨569, true, (153573/500000)⟩⟩, ⟨.polynomial 2, [14, 96, 11, 15, 65], ⟨15, true, (126027/1000000)⟩⟩, ⟨.polynomial 66, [99, 16, 10, 9, 68], ⟨69, true, (67309/500000)⟩⟩]
def state11 : List Endpoint := [⟨69, true, (67309/500000)⟩, ⟨15, true, (126027/1000000)⟩, ⟨569, true, (153573/500000)⟩, ⟨156, true, (169631/500000)⟩, ⟨359, true, (39877/100000)⟩, ⟨135, true, (233903/500000)⟩, ⟨125, true, (203237/500000)⟩, ⟨249, true, (95019/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 5, [18, 83, 100, 86, 68], ⟨346, true, (107549/1000000)⟩⟩, ⟨.polynomial 6, [17, 84, 101, 6, 69], ⟨356, true, (10389/62500)⟩⟩, ⟨.polynomial 9, [18, 93, 101, 52, 73], ⟨357, true, (7103/50000)⟩⟩, ⟨.polynomial 11, [19, 78, 4, 7, 63], ⟨59, true, (132769/1000000)⟩⟩, ⟨.polynomial 13, [17, 79, 102, 9, 69], ⟨139, true, (110317/1000000)⟩⟩, ⟨.polynomial 67, [91, 40, 0, 83, 38], ⟨149, true, (94713/1000000)⟩⟩, ⟨.polynomial 68, [51, 98, 16, 99, 38], ⟨456, true, (11953/62500)⟩⟩, ⟨.polynomial 69, [107, 10, 17, 90, 44], ⟨16, true, (135239/1000000)⟩⟩]
def state12 : List Endpoint := [⟨16, true, (135239/1000000)⟩, ⟨456, true, (11953/62500)⟩, ⟨149, true, (94713/1000000)⟩, ⟨139, true, (110317/1000000)⟩, ⟨59, true, (132769/1000000)⟩, ⟨357, true, (7103/50000)⟩, ⟨356, true, (10389/62500)⟩, ⟨346, true, (107549/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [100, 19, 10, 112, 56, 108, 77], ⟨269, true, (26067/250000)⟩⟩, ⟨.polynomial 71, [95, 19, 92, 60, 8, 10, 78], ⟨146, true, (109261/500000)⟩⟩, ⟨.polynomial 72, [45, 18, 87, 16, 4, 101, 71], ⟨147, true, (53853/500000)⟩⟩, ⟨.polynomial 73, [62, 6, 90, 24, 7, 97, 71], ⟨49, true, (1657/8000)⟩⟩, ⟨.polynomial 20, [5, 7, 14, 98, 91, 95, 72], ⟨469, true, (41517/200000)⟩⟩, ⟨.polynomial 23, [29, 90, 9, 32, 24, 94, 72], ⟨47, true, (153839/1000000)⟩⟩, ⟨.polynomial 74, [28, 91, 105, 2, 113, 21, 71], ⟨27, true, (188419/1000000)⟩⟩, ⟨.polynomial 28, [31, 50, 16, 67, 28, 88, 75], ⟨79, true, (133119/1000000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (133119/1000000)⟩, ⟨27, true, (188419/1000000)⟩, ⟨47, true, (153839/1000000)⟩, ⟨469, true, (41517/200000)⟩, ⟨49, true, (1657/8000)⟩, ⟨147, true, (53853/500000)⟩, ⟨146, true, (109261/500000)⟩, ⟨269, true, (26067/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨79, true, (133119/1000000)⟩, ⟨27, true, (188419/1000000)⟩, ⟨47, true, (153839/1000000)⟩, ⟨469, true, (41517/200000)⟩, ⟨147, true, (53853/500000)⟩, ⟨146, true, (109261/500000)⟩, ⟨269, true, (26067/250000)⟩, ⟨16, true, (135239/1000000)⟩, ⟨456, true, (11953/62500)⟩, ⟨139, true, (110317/1000000)⟩, ⟨59, true, (132769/1000000)⟩, ⟨357, true, (7103/50000)⟩, ⟨356, true, (10389/62500)⟩, ⟨346, true, (107549/1000000)⟩, ⟨69, true, (67309/500000)⟩, ⟨15, true, (126027/1000000)⟩, ⟨156, true, (169631/500000)⟩, ⟨135, true, (233903/500000)⟩, ⟨125, true, (203237/500000)⟩, ⟨245, true, (36493/100000)⟩, ⟨237, true, (294173/1000000)⟩, ⟨56, true, (336567/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨24, true, (36137/125000)⟩, ⟨35, true, (708023/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨367, true, (108173/1000000)⟩, ⟨137, true, (58659/250000)⟩, ⟨127, true, (110237/500000)⟩, ⟨67, true, (150567/1000000)⟩, ⟨37, true, (11523/31250)⟩, ⟨26, false, (213799/1000000)⟩, ⟨179, true, (93883/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨237, false, (145501/250000)⟩, ⟨56, false, (597/1000)⟩, ⟨367, false, (54923/200000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 25, 26, 28, 31, 32, 34, 37, 38, 39, 40, 41, 48, 51, 56, 57, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 29, [19, 32, 18, 57, 71, 53, 38], ⟨279, true, (51679/250000)⟩⟩, ⟨.polynomial 30, [65, 33, 18, 58, 64, 54, 39], ⟨379, true, (170789/1000000)⟩⟩, ⟨.polynomial 31, [3, 78, 70], ⟨25, true, (374419/1000000)⟩⟩, ⟨.polynomial 75, [52, 80, 24], ⟨356, false, (222449/500000)⟩⟩, ⟨.polynomial 34, [81, 11, 65], ⟨13, true, (321239/1000000)⟩⟩, ⟨.polynomial 36, [82, 19, 65], ⟨39, true, (160309/500000)⟩⟩, ⟨.polynomial 37, [8, 82, 65], ⟨45, true, (339839/1000000)⟩⟩, ⟨.polynomial 39, [80, 76, 19], ⟨235, true, (11007/31250)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (11007/31250)⟩, ⟨45, true, (339839/1000000)⟩, ⟨39, true, (160309/500000)⟩, ⟨13, true, (321239/1000000)⟩, ⟨356, false, (222449/500000)⟩, ⟨25, true, (374419/1000000)⟩, ⟨379, true, (170789/1000000)⟩, ⟨279, true, (51679/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [78, 77, 16], ⟨245, true, (11789/31250)⟩⟩, ⟨.polynomial 41, [79, 15, 12], ⟨249, true, (404853/1000000)⟩⟩, ⟨.polynomial 43, [78, 9, 63], ⟨259, true, (98179/250000)⟩⟩, ⟨.polynomial 76, [22, 38, 67], ⟨135, true, (7339/15625)⟩⟩, ⟨.polynomial 77, [9, 53], ⟨29, true, (99609/1000000)⟩⟩, ⟨.polynomial 47, [34, 59], ⟨46, true, (109557/1000000)⟩⟩, ⟨.polynomial 78, [34, 47], ⟨234, true, (49/400)⟩⟩, ⟨.polynomial 48, [13, 51], ⟨679, true, (62471/500000)⟩⟩]
def state15 : List Endpoint := [⟨679, true, (62471/500000)⟩, ⟨234, true, (49/400)⟩, ⟨46, true, (109557/1000000)⟩, ⟨29, true, (99609/1000000)⟩, ⟨135, true, (7339/15625)⟩, ⟨259, true, (98179/250000)⟩, ⟨249, true, (404853/1000000)⟩, ⟨245, true, (11789/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [68, 86, 2, 94, 38, 88, 78], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 85, 93, 18, 41, 9], ⟨357, true, (71451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [69, 86, 94, 19, 11, 9], ⟨457, true, (1933/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [68, 31, 40, 96, 14, 34], ⟨16, true, (68521/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 32, 41, 97, 95, 29, 75], ⟨169, true, (19933/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 3, 97, 51, 96, 30, 76], ⟨179, true, (94841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [70, 83, 2, 99, 46, 10], ⟨356, true, (41623/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [58, 77, 52, 99, 18, 63, 84], ⟨137, false, (537489/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, false, (537489/1000000)⟩, ⟨356, true, (41623/250000)⟩, ⟨179, true, (94841/1000000)⟩, ⟨169, true, (19933/200000)⟩, ⟨16, true, (68521/500000)⟩, ⟨457, true, (1933/20000)⟩, ⟨357, true, (71451/500000)⟩, ⟨368, true, (15181/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,9, true⟩, [58, 50, 90, 97, 11, 18, 24], ⟨69, true, (140279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 33, 94, 95, 15, 14], ⟨269, true, (53749/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [68, 82, 54, 94, 11, 90, 89], ⟨347, true, (19821/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [64, 80, 84, 8, 50, 24, 14], ⟨27, true, (191609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [65, 81, 85, 9, 53, 52, 22], ⟨37, true, (397841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [66, 82, 86, 10, 15, 50, 4], ⟨67, true, (32173/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [67, 83, 87, 11, 101, 48, 97], ⟨127, true, (28843/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [68, 84, 88, 12, 94, 19, 40], ⟨137, true, (246427/1000000)⟩⟩]
def state17 : List Endpoint := [⟨137, true, (246427/1000000)⟩, ⟨127, true, (28843/125000)⟩, ⟨67, true, (32173/200000)⟩, ⟨37, true, (397841/1000000)⟩, ⟨27, true, (191609/1000000)⟩, ⟨347, true, (19821/125000)⟩, ⟨269, true, (53749/500000)⟩, ⟨69, true, (140279/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨137, true, (246427/1000000)⟩, ⟨127, true, (28843/125000)⟩, ⟨67, true, (32173/200000)⟩, ⟨37, true, (397841/1000000)⟩, ⟨27, true, (191609/1000000)⟩, ⟨347, true, (19821/125000)⟩, ⟨269, true, (53749/500000)⟩, ⟨69, true, (140279/1000000)⟩, ⟨137, false, (537489/1000000)⟩, ⟨356, true, (41623/250000)⟩, ⟨179, true, (94841/1000000)⟩, ⟨169, true, (19933/200000)⟩, ⟨16, true, (68521/500000)⟩, ⟨457, true, (1933/20000)⟩, ⟨357, true, (71451/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨679, true, (62471/500000)⟩, ⟨46, true, (109557/1000000)⟩, ⟨259, true, (98179/250000)⟩, ⟨245, true, (11789/31250)⟩, ⟨356, false, (222449/500000)⟩, ⟨379, true, (170789/1000000)⟩, ⟨47, true, (153839/1000000)⟩, ⟨469, true, (41517/200000)⟩, ⟨147, true, (53853/500000)⟩, ⟨146, true, (109261/500000)⟩, ⟨59, true, (132769/1000000)⟩, ⟨346, true, (107549/1000000)⟩, ⟨156, true, (169631/500000)⟩, ⟨35, true, (708023/1000000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨135, false, (174893/200000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨345, true, (25107/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 23, 28, 30, 34, 35, 36, 37, 42, 45, 48, 56, 63, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [33, 49, 53, 13, 27, 9, 55], ⟨367, true, (22089/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [34, 50, 54, 14, 26, 29, 12], ⟨167, true, (42673/250000)⟩⟩, ⟨.polynomial 51, [31, 44], ⟨34, true, (164729/500000)⟩⟩, ⟨.polynomial 0, [2, 53], ⟨35, true, (142059/200000)⟩⟩, ⟨.polynomial 54, [8, 75, 67], ⟨25, true, (377609/1000000)⟩⟩, ⟨.polynomial 55, [77, 17, 61], ⟨13, true, (161521/500000)⟩⟩, ⟨.polynomial 56, [78, 75, 21], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 57, [79, 14, 62], ⟨39, true, (326279/1000000)⟩⟩]
def state18 : List Endpoint := [⟨39, true, (326279/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (161521/500000)⟩, ⟨25, true, (377609/1000000)⟩, ⟨35, true, (142059/200000)⟩, ⟨34, true, (164729/500000)⟩, ⟨167, true, (42673/250000)⟩, ⟨367, true, (22089/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 79, [30, 79, 21], ⟨45, true, (343489/1000000)⟩⟩, ⟨.polynomial 58, [80, 11, 59], ⟨56, true, (69373/200000)⟩⟩, ⟨.polynomial 80, [78, 74, 19], ⟨235, true, (88123/250000)⟩⟩, ⟨.polynomial 59, [79, 72, 10], ⟨237, true, (59289/200000)⟩⟩, ⟨.polynomial 60, [77, 18, 35], ⟨249, true, (408083/1000000)⟩⟩, ⟨.polynomial 61, [76, 14, 65], ⟨125, true, (52093/125000)⟩⟩, ⟨.polynomial 62, [28, 14, 66], ⟨135, true, (482329/1000000)⟩⟩, ⟨.polynomial 63, [29, 36, 64], ⟨359, true, (406691/1000000)⟩⟩]
def state19 : List Endpoint := [⟨359, true, (406691/1000000)⟩, ⟨135, true, (482329/1000000)⟩, ⟨125, true, (52093/125000)⟩, ⟨249, true, (408083/1000000)⟩, ⟨237, true, (59289/200000)⟩, ⟨235, true, (88123/250000)⟩, ⟨56, true, (69373/200000)⟩, ⟨45, true, (343489/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 81, [29, 69, 65], ⟨459, true, (5653/20000)⟩⟩, ⟨.polynomial 64, [69, 67, 15], ⟨156, true, (89173/250000)⟩⟩, ⟨.polynomial 65, [68, 67, 34], ⟨569, true, (155471/500000)⟩⟩, ⟨.polynomial 2, [15, 89, 13, 45, 62], ⟨15, true, (6531/50000)⟩⟩, ⟨.polynomial 66, [92, 46, 12, 10, 65], ⟨69, true, (143541/1000000)⟩⟩, ⟨.polynomial 4, [17, 78, 14, 80, 67], ⟨358, true, (126391/1000000)⟩⟩, ⟨.polynomial 5, [19, 78, 94, 80, 66], ⟨346, true, (108471/1000000)⟩⟩, ⟨.polynomial 6, [19, 79, 95, 8, 67], ⟨356, true, (168599/1000000)⟩⟩]
def state20 : List Endpoint := [⟨356, true, (168599/1000000)⟩, ⟨346, true, (108471/1000000)⟩, ⟨358, true, (126391/1000000)⟩, ⟨69, true, (143541/1000000)⟩, ⟨15, true, (6531/50000)⟩, ⟨569, true, (155471/500000)⟩, ⟨156, true, (89173/250000)⟩, ⟨459, true, (5653/20000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 9, [20, 87, 95, 13, 71], ⟨357, true, (28649/200000)⟩⟩, ⟨.polynomial 82, [16, 88, 96, 44, 72], ⟨457, true, (48571/500000)⟩⟩, ⟨.polynomial 83, [22, 80, 17, 4, 66], ⟨345, true, (125543/1000000)⟩⟩, ⟨.polynomial 11, [23, 78, 7, 11, 63], ⟨59, true, (4259/31250)⟩⟩, ⟨.polynomial 13, [22, 79, 98, 13, 69], ⟨139, true, (113853/1000000)⟩⟩, ⟨.polynomial 67, [87, 39, 0, 53, 37], ⟨149, true, (12509/125000)⟩⟩, ⟨.polynomial 68, [47, 94, 20, 95, 60], ⟨456, true, (99269/500000)⟩⟩, ⟨.polynomial 69, [103, 13, 21, 87, 51], ⟨16, true, (147069/1000000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (147069/1000000)⟩, ⟨456, true, (99269/500000)⟩, ⟨149, true, (12509/125000)⟩, ⟨139, true, (113853/1000000)⟩, ⟨59, true, (4259/31250)⟩, ⟨345, true, (125543/1000000)⟩, ⟨457, true, (48571/500000)⟩, ⟨357, true, (28649/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [96, 24, 13, 107, 50, 104, 77], ⟨269, true, (54767/500000)⟩⟩, ⟨.polynomial 71, [91, 23, 89, 24, 10, 13, 78], ⟨146, true, (113203/500000)⟩⟩, ⟨.polynomial 72, [44, 53, 87, 20, 4, 97, 71], ⟨147, true, (6979/62500)⟩⟩, ⟨.polynomial 73, [26, 6, 18, 29, 7, 93, 71], ⟨49, true, (1739/8000)⟩⟩, ⟨.polynomial 20, [5, 7, 17, 94, 19, 92, 72], ⟨469, true, (52899/250000)⟩⟩, ⟨.polynomial 23, [33, 90, 9, 42, 29, 11, 72], ⟨47, true, (39743/250000)⟩⟩, ⟨.polynomial 74, [33, 91, 101, 2, 109, 25, 71], ⟨27, true, (99379/500000)⟩⟩, ⟨.polynomial 29, [58, 49, 25, 92, 105, 88, 73], ⟨279, true, (42223/200000)⟩⟩]
def state22 : List Endpoint := [⟨279, true, (42223/200000)⟩, ⟨27, true, (99379/500000)⟩, ⟨47, true, (39743/250000)⟩, ⟨469, true, (52899/250000)⟩, ⟨49, true, (1739/8000)⟩, ⟨147, true, (6979/62500)⟩, ⟨146, true, (113203/500000)⟩, ⟨269, true, (54767/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨279, true, (42223/200000)⟩, ⟨27, true, (99379/500000)⟩, ⟨47, true, (39743/250000)⟩, ⟨469, true, (52899/250000)⟩, ⟨147, true, (6979/62500)⟩, ⟨146, true, (113203/500000)⟩, ⟨269, true, (54767/500000)⟩, ⟨16, true, (147069/1000000)⟩, ⟨456, true, (99269/500000)⟩, ⟨149, true, (12509/125000)⟩, ⟨139, true, (113853/1000000)⟩, ⟨59, true, (4259/31250)⟩, ⟨345, true, (125543/1000000)⟩, ⟨457, true, (48571/500000)⟩, ⟨357, true, (28649/200000)⟩, ⟨356, true, (168599/1000000)⟩, ⟨346, true, (108471/1000000)⟩, ⟨69, true, (143541/1000000)⟩, ⟨156, true, (89173/250000)⟩, ⟨135, true, (482329/1000000)⟩, ⟨125, true, (52093/125000)⟩, ⟨237, true, (59289/200000)⟩, ⟨56, true, (69373/200000)⟩, ⟨38, true, (38431/125000)⟩, ⟨35, true, (142059/200000)⟩, ⟨34, true, (164729/500000)⟩, ⟨137, true, (246427/1000000)⟩, ⟨127, true, (28843/125000)⟩, ⟨67, true, (32173/200000)⟩, ⟨37, true, (397841/1000000)⟩, ⟨179, true, (94841/1000000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 26, 28, 30, 33, 36, 37, 40, 41, 42, 43, 50, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 30, [12, 30, 19, 53, 58, 49, 35], ⟨379, true, (173407/1000000)⟩⟩, ⟨.polynomial 84, [19, 54, 6, 50, 9, 31, 36], ⟨679, true, (129959/1000000)⟩⟩, ⟨.polynomial 31, [3, 72, 64], ⟨25, true, (192379/500000)⟩⟩, ⟨.polynomial 75, [48, 74, 25], ⟨356, false, (2173/5000)⟩⟩, ⟨.polynomial 34, [75, 11, 60], ⟨13, true, (333069/1000000)⟩⟩, ⟨.polynomial 36, [76, 22, 60], ⟨39, true, (329541/1000000)⟩⟩, ⟨.polynomial 37, [8, 76, 19], ⟨45, true, (174557/500000)⟩⟩, ⟨.polynomial 39, [74, 70, 22], ⟨235, true, (354599/1000000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (354599/1000000)⟩, ⟨45, true, (174557/500000)⟩, ⟨39, true, (329541/1000000)⟩, ⟨13, true, (333069/1000000)⟩, ⟨356, false, (2173/5000)⟩, ⟨25, true, (192379/500000)⟩, ⟨679, true, (129959/1000000)⟩, ⟨379, true, (173407/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 40, [72, 71, 16], ⟨245, true, (192269/500000)⟩⟩, ⟨.polynomial 41, [73, 15, 12], ⟨249, true, (41413/100000)⟩⟩, ⟨.polynomial 43, [72, 10, 59], ⟨259, true, (79423/200000)⟩⟩, ⟨.polynomial 76, [25, 37, 63], ⟨135, true, (30167/62500)⟩⟩, ⟨.polynomial 85, [62, 61, 10], ⟨569, true, (315959/1000000)⟩⟩, ⟨.polynomial 47, [35, 55], ⟨46, true, (112909/1000000)⟩⟩, ⟨.polynomial 78, [35, 46], ⟨234, true, (61723/500000)⟩⟩, ⟨.polynomial 86, [27], ⟨135, false, (874457/1000000)⟩⟩]
def state24 : List Endpoint := [⟨135, false, (874457/1000000)⟩, ⟨234, true, (61723/500000)⟩, ⟨46, true, (112909/1000000)⟩, ⟨569, true, (315959/1000000)⟩, ⟨135, true, (30167/62500)⟩, ⟨259, true, (79423/200000)⟩, ⟨249, true, (41413/100000)⟩, ⟨245, true, (192269/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 80, 2, 88, 39, 82, 73], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 79, 87, 18, 41, 9], ⟨357, true, (143529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [65, 80, 88, 19, 11, 9], ⟨457, true, (98883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [64, 34, 41, 90, 13, 30], ⟨69, true, (145209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 35, 42, 91, 89, 30, 71], ⟨169, true, (101271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 3, 91, 50, 90, 31, 72], ⟨179, true, (95217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [66, 78, 29, 93, 46, 10], ⟨356, true, (168647/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [56, 73, 51, 93, 18, 7, 79], ⟨137, false, (535641/1000000)⟩⟩]
def state25 : List Endpoint := [⟨137, false, (535641/1000000)⟩, ⟨356, true, (168647/1000000)⟩, ⟨179, true, (95217/1000000)⟩, ⟨169, true, (101271/1000000)⟩, ⟨69, true, (145209/1000000)⟩, ⟨457, true, (98883/1000000)⟩, ⟨357, true, (143529/1000000)⟩, ⟨368, true, (121903/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [62, 76, 51, 86, 9, 36, 82], ⟨347, true, (79593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 77, 29, 6, 50, 49, 20], ⟨37, true, (20287/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [60, 75, 79, 7, 12, 48, 6], ⟨67, true, (20759/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [61, 76, 80, 8, 92, 47, 88], ⟨127, true, (232779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [62, 77, 81, 9, 86, 16, 38], ⟨137, true, (251133/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [63, 78, 82, 10, 45, 6, 84], ⟨367, true, (22211/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [64, 79, 83, 11, 35, 48, 9], ⟨167, true, (88339/500000)⟩⟩, ⟨.polynomial 51, [55, 73], ⟨34, true, (66103/200000)⟩⟩]
def state26 : List Endpoint := [⟨34, true, (66103/200000)⟩, ⟨167, true, (88339/500000)⟩, ⟨367, true, (22211/200000)⟩, ⟨137, true, (251133/1000000)⟩, ⟨127, true, (232779/1000000)⟩, ⟨67, true, (20759/125000)⟩, ⟨37, true, (20287/50000)⟩, ⟨347, true, (79593/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨34, true, (66103/200000)⟩, ⟨167, true, (88339/500000)⟩, ⟨367, true, (22211/200000)⟩, ⟨137, true, (251133/1000000)⟩, ⟨127, true, (232779/1000000)⟩, ⟨67, true, (20759/125000)⟩, ⟨37, true, (20287/50000)⟩, ⟨347, true, (79593/500000)⟩, ⟨137, false, (535641/1000000)⟩, ⟨356, true, (168647/1000000)⟩, ⟨179, true, (95217/1000000)⟩, ⟨69, true, (145209/1000000)⟩, ⟨457, true, (98883/1000000)⟩, ⟨357, true, (143529/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (874457/1000000)⟩, ⟨46, true, (112909/1000000)⟩, ⟨569, true, (315959/1000000)⟩, ⟨259, true, (79423/200000)⟩, ⟨249, true, (41413/100000)⟩, ⟨245, true, (192269/500000)⟩, ⟨13, true, (333069/1000000)⟩, ⟨356, false, (2173/5000)⟩, ⟨25, true, (192379/500000)⟩, ⟨379, true, (173407/1000000)⟩, ⟨47, true, (39743/250000)⟩, ⟨147, true, (6979/62500)⟩, ⟨149, true, (12509/125000)⟩, ⟨59, true, (4259/31250)⟩, ⟨345, true, (125543/1000000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 27, 28, 29, 31, 34, 36, 41, 43, 44, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 0, [2, 49], ⟨35, true, (142181/200000)⟩⟩, ⟨.polynomial 56, [71, 68, 15], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 57, [72, 13, 56], ⟨39, true, (331209/1000000)⟩⟩, ⟨.polynomial 79, [28, 72, 15], ⟨45, true, (70171/200000)⟩⟩, ⟨.polynomial 58, [73, 9, 53], ⟨56, true, (44009/125000)⟩⟩, ⟨.polynomial 80, [71, 67, 14], ⟨235, true, (354647/1000000)⟩⟩, ⟨.polynomial 59, [72, 65, 8], ⟨237, true, (59411/200000)⟩⟩, ⟨.polynomial 61, [68, 11, 58], ⟨125, true, (418779/1000000)⟩⟩]
def state27 : List Endpoint := [⟨125, true, (418779/1000000)⟩, ⟨237, true, (59411/200000)⟩, ⟨235, true, (354647/1000000)⟩, ⟨56, true, (44009/125000)⟩, ⟨45, true, (70171/200000)⟩, ⟨39, true, (331209/1000000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨35, true, (142181/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [21, 11, 59], ⟨135, true, (243831/500000)⟩⟩, ⟨.polynomial 63, [22, 33, 57], ⟨359, true, (25621/62500)⟩⟩, ⟨.polynomial 81, [22, 62, 58], ⟨459, true, (284883/1000000)⟩⟩, ⟨.polynomial 64, [62, 60, 12], ⟨156, true, (181339/500000)⟩⟩, ⟨.polynomial 2, [11, 80, 33, 40, 54], ⟨15, true, (13369/100000)⟩⟩, ⟨.polynomial 66, [83, 41, 10, 8, 57], ⟨69, true, (147843/1000000)⟩⟩, ⟨.polynomial 4, [13, 70, 12, 43, 59], ⟨358, true, (126531/1000000)⟩⟩, ⟨.polynomial 5, [15, 70, 85, 72, 58], ⟨346, true, (108621/1000000)⟩⟩]
def state28 : List Endpoint := [⟨346, true, (108621/1000000)⟩, ⟨358, true, (126531/1000000)⟩, ⟨69, true, (147843/1000000)⟩, ⟨15, true, (13369/100000)⟩, ⟨156, true, (181339/500000)⟩, ⟨459, true, (284883/1000000)⟩, ⟨359, true, (25621/62500)⟩, ⟨135, true, (243831/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 6, [15, 71, 86, 7, 59], ⟨356, true, (169439/1000000)⟩⟩, ⟨.polynomial 8, [46, 44, 74, 6, 51], ⟨349, true, (244231/1000000)⟩⟩, ⟨.polynomial 9, [17, 79, 87, 12, 64], ⟨357, true, (143617/1000000)⟩⟩, ⟨.polynomial 82, [15, 80, 88, 39, 65], ⟨457, true, (49559/500000)⟩⟩, ⟨.polynomial 83, [19, 73, 16, 5, 59], ⟨345, true, (31683/250000)⟩⟩, ⟨.polynomial 11, [20, 71, 8, 11, 36], ⟨59, true, (69139/500000)⟩⟩, ⟨.polynomial 13, [43, 72, 90, 13, 62], ⟨139, true, (4641/40000)⟩⟩, ⟨.polynomial 67, [80, 33, 0, 49, 31], ⟨149, true, (102019/1000000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (102019/1000000)⟩, ⟨139, true, (4641/40000)⟩, ⟨59, true, (69139/500000)⟩, ⟨345, true, (31683/250000)⟩, ⟨457, true, (49559/500000)⟩, ⟨357, true, (143617/1000000)⟩, ⟨349, true, (244231/1000000)⟩, ⟨356, true, (169439/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 68, [40, 86, 19, 87, 54], ⟨456, true, (202261/1000000)⟩⟩, ⟨.polynomial 69, [95, 13, 20, 80, 47], ⟨16, true, (152949/1000000)⟩⟩, ⟨.polynomial 70, [88, 23, 43, 99, 44, 96, 70], ⟨269, true, (5553/50000)⟩⟩, ⟨.polynomial 71, [84, 22, 82, 23, 11, 14, 71], ⟨146, true, (230201/1000000)⟩⟩, ⟨.polynomial 72, [38, 48, 80, 20, 4, 89, 64], ⟨147, true, (11327/100000)⟩⟩, ⟨.polynomial 73, [25, 6, 18, 50, 7, 86, 44], ⟨49, true, (28037/125000)⟩⟩, ⟨.polynomial 20, [5, 7, 47, 87, 19, 85, 45], ⟨469, true, (43067/200000)⟩⟩, ⟨.polynomial 87, [18, 55, 81, 37, 99, 12, 39], ⟨59, true, (138661/1000000)⟩⟩]
def state30 : List Endpoint := [⟨59, true, (138661/1000000)⟩, ⟨469, true, (43067/200000)⟩, ⟨49, true, (28037/125000)⟩, ⟨147, true, (11327/100000)⟩, ⟨146, true, (230201/1000000)⟩, ⟨269, true, (5553/50000)⟩, ⟨16, true, (152949/1000000)⟩, ⟨456, true, (202261/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 23, [31, 84, 0, 39, 29, 12, 67], ⟨47, true, (161173/1000000)⟩⟩, ⟨.polynomial 74, [56, 85, 94, 3, 102, 52, 66], ⟨27, true, (25343/125000)⟩⟩, ⟨.polynomial 24, [33, 10, 21, 16, 55, 23, 49], ⟨49, true, (45757/200000)⟩⟩, ⟨.polynomial 29, [55, 45, 27, 87, 99, 83, 69], ⟨279, true, (212939/1000000)⟩⟩, ⟨.polynomial 30, [15, 46, 27, 88, 93, 84, 70], ⟨379, true, (6983/40000)⟩⟩, ⟨.polynomial 84, [25, 89, 9, 85, 12, 47, 71], ⟨679, true, (6617/50000)⟩⟩, ⟨.polynomial 31, [4, 107, 99], ⟨25, true, (48593/125000)⟩⟩, ⟨.polynomial 75, [83, 109, 34], ⟨356, false, (429393/1000000)⟩⟩]
def state31 : List Endpoint := [⟨356, false, (429393/1000000)⟩, ⟨25, true, (48593/125000)⟩, ⟨679, true, (6617/50000)⟩, ⟨379, true, (6983/40000)⟩, ⟨279, true, (212939/1000000)⟩, ⟨49, true, (45757/200000)⟩, ⟨27, true, (25343/125000)⟩, ⟨47, true, (161173/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨356, false, (429393/1000000)⟩, ⟨25, true, (48593/125000)⟩, ⟨679, true, (6617/50000)⟩, ⟨379, true, (6983/40000)⟩, ⟨279, true, (212939/1000000)⟩, ⟨49, true, (45757/200000)⟩, ⟨27, true, (25343/125000)⟩, ⟨47, true, (161173/1000000)⟩, ⟨59, true, (138661/1000000)⟩, ⟨469, true, (43067/200000)⟩, ⟨147, true, (11327/100000)⟩, ⟨146, true, (230201/1000000)⟩, ⟨269, true, (5553/50000)⟩, ⟨16, true, (152949/1000000)⟩, ⟨456, true, (202261/1000000)⟩, ⟨149, true, (102019/1000000)⟩, ⟨139, true, (4641/40000)⟩, ⟨345, true, (31683/250000)⟩, ⟨457, true, (49559/500000)⟩, ⟨357, true, (143617/1000000)⟩, ⟨356, true, (169439/1000000)⟩, ⟨346, true, (108621/1000000)⟩, ⟨69, true, (147843/1000000)⟩, ⟨156, true, (181339/500000)⟩, ⟨125, true, (418779/1000000)⟩, ⟨237, true, (59411/200000)⟩, ⟨56, true, (44009/125000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨35, true, (142181/200000)⟩, ⟨34, true, (66103/200000)⟩, ⟨137, true, (251133/1000000)⟩, ⟨127, true, (232779/1000000)⟩, ⟨67, true, (20759/125000)⟩, ⟨37, true, (20287/50000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 28, 32, 33, 35, 38, 39, 40, 43, 44, 45, 46, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [74, 13, 59], ⟨13, true, (338949/1000000)⟩⟩, ⟨.polynomial 36, [75, 23, 59], ⟨39, true, (333843/1000000)⟩⟩, ⟨.polynomial 37, [9, 75, 20], ⟨45, true, (353291/1000000)⟩⟩, ⟨.polynomial 39, [73, 69, 23], ⟨235, true, (355439/1000000)⟩⟩, ⟨.polynomial 40, [71, 70, 18], ⟨245, true, (388261/1000000)⟩⟩, ⟨.polynomial 41, [72, 17, 14], ⟨249, true, (83879/200000)⟩⟩, ⟨.polynomial 43, [71, 10, 58], ⟨259, true, (398939/1000000)⟩⟩, ⟨.polynomial 76, [26, 37, 62], ⟨135, true, (1951/4000)⟩⟩]
def state32 : List Endpoint := [⟨135, true, (1951/4000)⟩, ⟨259, true, (398939/1000000)⟩, ⟨249, true, (83879/200000)⟩, ⟨245, true, (388261/1000000)⟩, ⟨235, true, (355439/1000000)⟩, ⟨45, true, (353291/1000000)⟩, ⟨39, true, (333843/1000000)⟩, ⟨13, true, (338949/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 85, [61, 60, 10], ⟨569, true, (15917/50000)⟩⟩, ⟨.polynomial 47, [35, 54], ⟨46, true, (28651/250000)⟩⟩, ⟨.polynomial 78, [35, 45], ⟨234, true, (1237/10000)⟩⟩, ⟨.polynomial 86, [28], ⟨135, false, (218317/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [63, 79, 2, 87, 39, 81, 72], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 78, 86, 19, 41, 9], ⟨357, true, (35931/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [64, 79, 87, 20, 11, 9], ⟨457, true, (24987/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [63, 35, 41, 89, 13, 23], ⟨69, true, (37289/250000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (37289/250000)⟩, ⟨457, true, (24987/250000)⟩, ⟨357, true, (35931/250000)⟩, ⟨368, true, (24393/200000)⟩, ⟨135, false, (218317/250000)⟩, ⟨234, true, (1237/10000)⟩, ⟨46, true, (28651/250000)⟩, ⟨569, true, (15917/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 36, 42, 90, 88, 32, 70], ⟨169, true, (10227/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 3, 90, 50, 89, 33, 71], ⟨179, true, (11931/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [65, 77, 31, 92, 46, 10], ⟨356, true, (169451/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [55, 72, 51, 92, 18, 7, 78], ⟨137, false, (533907/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [61, 75, 51, 85, 9, 37, 81], ⟨347, true, (79839/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 76, 31, 6, 50, 49, 20], ⟨37, true, (408659/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 77, 32, 7, 12, 48, 35], ⟨67, true, (169269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [60, 75, 79, 8, 91, 47, 87], ⟨127, true, (116591/500000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (116591/500000)⟩, ⟨67, true, (169269/1000000)⟩, ⟨37, true, (408659/1000000)⟩, ⟨347, true, (79839/500000)⟩, ⟨137, false, (533907/1000000)⟩, ⟨356, true, (169451/1000000)⟩, ⟨179, true, (11931/125000)⟩, ⟨169, true, (10227/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [61, 76, 80, 9, 85, 16, 40], ⟨137, true, (5069/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [62, 77, 81, 10, 46, 6, 83], ⟨367, true, (27811/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [63, 78, 82, 11, 37, 49, 9], ⟨167, true, (179219/1000000)⟩⟩, ⟨.polynomial 51, [55, 72], ⟨34, true, (330799/1000000)⟩⟩, ⟨.polynomial 0, [2, 81], ⟨35, true, (355547/500000)⟩⟩, ⟨.polynomial 53, [104, 19, 96], ⟨24, true, (75151/250000)⟩⟩, ⟨.polynomial 56, [104, 101, 17], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 57, [105, 15, 89], ⟨39, true, (83789/250000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (83789/250000)⟩, ⟨38, true, (61593/200000)⟩, ⟨24, true, (75151/250000)⟩, ⟨35, true, (355547/500000)⟩, ⟨34, true, (330799/1000000)⟩, ⟨167, true, (179219/1000000)⟩, ⟨367, true, (27811/250000)⟩, ⟨137, true, (5069/20000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨39, true, (83789/250000)⟩, ⟨38, true, (61593/200000)⟩, ⟨24, true, (75151/250000)⟩, ⟨35, true, (355547/500000)⟩, ⟨34, true, (330799/1000000)⟩, ⟨167, true, (179219/1000000)⟩, ⟨367, true, (27811/250000)⟩, ⟨137, true, (5069/20000)⟩, ⟨127, true, (116591/500000)⟩, ⟨67, true, (169269/1000000)⟩, ⟨37, true, (408659/1000000)⟩, ⟨347, true, (79839/500000)⟩, ⟨137, false, (533907/1000000)⟩, ⟨356, true, (169451/1000000)⟩, ⟨179, true, (11931/125000)⟩, ⟨457, true, (24987/250000)⟩, ⟨357, true, (35931/250000)⟩, ⟨135, false, (218317/250000)⟩, ⟨46, true, (28651/250000)⟩, ⟨569, true, (15917/50000)⟩, ⟨259, true, (398939/1000000)⟩, ⟨249, true, (83879/200000)⟩, ⟨245, true, (388261/1000000)⟩, ⟨13, true, (338949/1000000)⟩, ⟨356, false, (429393/1000000)⟩, ⟨25, true, (48593/125000)⟩, ⟨379, true, (6983/40000)⟩, ⟨49, true, (45757/200000)⟩, ⟨47, true, (161173/1000000)⟩, ⟨59, true, (138661/1000000)⟩, ⟨147, true, (11327/100000)⟩, ⟨149, true, (102019/1000000)⟩, ⟨345, true, (31683/250000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 22, 23, 25, 26, 27, 31, 32, 33, 35, 37, 39, 40, 42, 47, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 79, [28, 72, 15], ⟨45, true, (354121/1000000)⟩⟩, ⟨.polynomial 58, [73, 10, 53], ⟨56, true, (355269/1000000)⟩⟩, ⟨.polynomial 80, [71, 67, 15], ⟨235, true, (355451/1000000)⟩⟩, ⟨.polynomial 59, [72, 65, 9], ⟨237, true, (74311/250000)⟩⟩, ⟨.polynomial 61, [68, 12, 58], ⟨125, true, (209591/500000)⟩⟩, ⟨.polynomial 62, [21, 12, 59], ⟨135, true, (245087/500000)⟩⟩, ⟨.polynomial 81, [21, 61, 57], ⟨459, true, (71487/250000)⟩⟩, ⟨.polynomial 64, [61, 59, 12], ⟨156, true, (365219/1000000)⟩⟩]
def state36 : List Endpoint := [⟨156, true, (365219/1000000)⟩, ⟨459, true, (71487/250000)⟩, ⟨135, true, (245087/500000)⟩, ⟨125, true, (209591/500000)⟩, ⟨237, true, (74311/250000)⟩, ⟨235, true, (355451/1000000)⟩, ⟨56, true, (355269/1000000)⟩, ⟨45, true, (354121/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 2, [11, 79, 31, 37, 53], ⟨15, true, (33909/250000)⟩⟩, ⟨.polynomial 66, [82, 38, 9, 7, 56], ⟨69, true, (15091/100000)⟩⟩, ⟨.polynomial 4, [13, 69, 11, 42, 58], ⟨358, true, (31751/250000)⟩⟩, ⟨.polynomial 5, [15, 69, 84, 71, 57], ⟨346, true, (108661/1000000)⟩⟩, ⟨.polynomial 6, [15, 70, 85, 6, 58], ⟨356, true, (169821/1000000)⟩⟩, ⟨.polynomial 8, [45, 44, 73, 6, 50], ⟨349, true, (245711/1000000)⟩⟩, ⟨.polynomial 9, [17, 78, 86, 11, 63], ⟨357, true, (143751/1000000)⟩⟩, ⟨.polynomial 82, [14, 79, 87, 37, 64], ⟨457, true, (5003/50000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (5003/50000)⟩, ⟨357, true, (143751/1000000)⟩, ⟨349, true, (245711/1000000)⟩, ⟨356, true, (169821/1000000)⟩, ⟨346, true, (108661/1000000)⟩, ⟨358, true, (31751/250000)⟩, ⟨69, true, (15091/100000)⟩, ⟨15, true, (33909/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 83, [19, 72, 15, 5, 58], ⟨345, true, (127419/1000000)⟩⟩, ⟨.polynomial 13, [40, 70, 88, 11, 60], ⟨139, true, (117211/1000000)⟩⟩, ⟨.polynomial 67, [78, 32, 0, 48, 30], ⟨149, true, (5157/50000)⟩⟩, ⟨.polynomial 68, [37, 84, 17, 85, 52], ⟨456, true, (204389/1000000)⟩⟩, ⟨.polynomial 69, [93, 12, 18, 78, 44], ⟨16, true, (78023/500000)⟩⟩, ⟨.polynomial 70, [86, 21, 40, 97, 41, 94, 68], ⟨269, true, (111927/1000000)⟩⟩, ⟨.polynomial 71, [82, 20, 80, 21, 10, 13, 69], ⟨146, true, (232397/1000000)⟩⟩, ⟨.polynomial 72, [37, 45, 78, 18, 4, 87, 62], ⟨147, true, (114051/1000000)⟩⟩]
def state38 : List Endpoint := [⟨147, true, (114051/1000000)⟩, ⟨146, true, (232397/1000000)⟩, ⟨269, true, (111927/1000000)⟩, ⟨16, true, (78023/500000)⟩, ⟨456, true, (204389/1000000)⟩, ⟨149, true, (5157/50000)⟩, ⟨139, true, (117211/1000000)⟩, ⟨345, true, (127419/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 20, [4, 6, 43, 84, 17, 82, 41], ⟨469, true, (43499/200000)⟩⟩, ⟨.polynomial 87, [16, 51, 78, 35, 96, 10, 37], ⟨59, true, (35143/250000)⟩⟩, ⟨.polynomial 23, [29, 81, 0, 37, 26, 10, 64], ⟨47, true, (32527/200000)⟩⟩, ⟨.polynomial 74, [52, 82, 91, 54, 99, 48, 63], ⟨27, true, (205467/1000000)⟩⟩, ⟨.polynomial 24, [31, 9, 19, 14, 51, 21, 45], ⟨49, true, (233137/1000000)⟩⟩, ⟨.polynomial 29, [51, 43, 24, 84, 96, 80, 66], ⟨279, true, (53449/250000)⟩⟩, ⟨.polynomial 30, [13, 44, 24, 85, 90, 81, 67], ⟨379, true, (175159/1000000)⟩⟩, ⟨.polynomial 84, [23, 86, 8, 82, 11, 45, 68], ⟨679, true, (2087/15625)⟩⟩]
def state39 : List Endpoint := [⟨679, true, (2087/15625)⟩, ⟨379, true, (175159/1000000)⟩, ⟨279, true, (53449/250000)⟩, ⟨49, true, (233137/1000000)⟩, ⟨27, true, (205467/1000000)⟩, ⟨47, true, (32527/200000)⟩, ⟨59, true, (35143/250000)⟩, ⟨469, true, (43499/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨679, true, (2087/15625)⟩, ⟨379, true, (175159/1000000)⟩, ⟨279, true, (53449/250000)⟩, ⟨49, true, (233137/1000000)⟩, ⟨27, true, (205467/1000000)⟩, ⟨47, true, (32527/200000)⟩, ⟨59, true, (35143/250000)⟩, ⟨469, true, (43499/200000)⟩, ⟨147, true, (114051/1000000)⟩, ⟨146, true, (232397/1000000)⟩, ⟨269, true, (111927/1000000)⟩, ⟨16, true, (78023/500000)⟩, ⟨456, true, (204389/1000000)⟩, ⟨149, true, (5157/50000)⟩, ⟨139, true, (117211/1000000)⟩, ⟨345, true, (127419/1000000)⟩, ⟨457, true, (5003/50000)⟩, ⟨357, true, (143751/1000000)⟩, ⟨356, true, (169821/1000000)⟩, ⟨346, true, (108661/1000000)⟩, ⟨69, true, (15091/100000)⟩, ⟨156, true, (365219/1000000)⟩, ⟨125, true, (209591/500000)⟩, ⟨237, true, (74311/250000)⟩, ⟨56, true, (355269/1000000)⟩, ⟨38, true, (61593/200000)⟩, ⟨24, true, (75151/250000)⟩, ⟨35, true, (355547/500000)⟩, ⟨34, true, (330799/1000000)⟩, ⟨137, true, (5069/20000)⟩, ⟨127, true, (116591/500000)⟩, ⟨67, true, (169269/1000000)⟩, ⟨37, true, (408659/1000000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 27, 28, 30, 33, 34, 35, 36, 39, 40, 41, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 31, [4, 72, 64], ⟨25, true, (391467/1000000)⟩⟩, ⟨.polynomial 75, [48, 74, 25], ⟨356, false, (106549/250000)⟩⟩, ⟨.polynomial 34, [75, 13, 60], ⟨13, true, (171023/500000)⟩⟩, ⟨.polynomial 36, [76, 23, 60], ⟨39, true, (33691/100000)⟩⟩, ⟨.polynomial 37, [9, 76, 20], ⟨45, true, (71139/200000)⟩⟩, ⟨.polynomial 39, [74, 70, 23], ⟨235, true, (355821/1000000)⟩⟩, ⟨.polynomial 40, [72, 71, 18], ⟨245, true, (390389/1000000)⟩⟩, ⟨.polynomial 41, [73, 17, 14], ⟨249, true, (211211/500000)⟩⟩]
def state40 : List Endpoint := [⟨249, true, (211211/500000)⟩, ⟨245, true, (390389/1000000)⟩, ⟨235, true, (355821/1000000)⟩, ⟨45, true, (71139/200000)⟩, ⟨39, true, (33691/100000)⟩, ⟨13, true, (171023/500000)⟩, ⟨356, false, (106549/250000)⟩, ⟨25, true, (391467/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [72, 10, 59], ⟨259, true, (99949/250000)⟩⟩, ⟨.polynomial 76, [26, 38, 63], ⟨135, true, (490201/1000000)⟩⟩, ⟨.polynomial 85, [62, 61, 10], ⟨569, true, (19973/62500)⟩⟩, ⟨.polynomial 47, [35, 55], ⟨46, true, (28911/250000)⟩⟩, ⟨.polynomial 78, [35, 46], ⟨234, true, (123779/1000000)⟩⟩, ⟨.polynomial 86, [28], ⟨135, false, (872581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 80, 2, 88, 39, 82, 73], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 79, 87, 19, 42, 9], ⟨357, true, (143801/1000000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (143801/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (872581/1000000)⟩, ⟨234, true, (123779/1000000)⟩, ⟨46, true, (28911/250000)⟩, ⟨569, true, (19973/62500)⟩, ⟨135, true, (490201/1000000)⟩, ⟨259, true, (99949/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [65, 80, 88, 20, 11, 9], ⟨457, true, (100559/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [64, 35, 41, 90, 13, 23], ⟨69, true, (75913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 36, 42, 91, 89, 32, 71], ⟨169, true, (25709/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 3, 91, 51, 90, 33, 72], ⟨179, true, (47787/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [66, 78, 31, 93, 47, 10], ⟨356, true, (5307/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [56, 73, 52, 93, 18, 7, 79], ⟨137, false, (532951/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [63, 34, 87, 88, 48, 21], ⟨26, true, (93279/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [63, 77, 53, 87, 10, 38, 83], ⟨347, true, (1999/12500)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (1999/12500)⟩, ⟨26, true, (93279/1000000)⟩, ⟨137, false, (532951/1000000)⟩, ⟨356, true, (5307/31250)⟩, ⟨179, true, (47787/500000)⟩, ⟨169, true, (25709/250000)⟩, ⟨69, true, (75913/500000)⟩, ⟨457, true, (100559/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 78, 32, 7, 52, 51, 21], ⟨37, true, (81993/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 79, 33, 8, 13, 49, 36], ⟨67, true, (85743/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [62, 77, 81, 9, 93, 48, 89], ⟨127, true, (116631/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [63, 78, 82, 10, 87, 17, 41], ⟨137, true, (63663/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [64, 79, 83, 11, 47, 7, 85], ⟨367, true, (4453/40000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [65, 80, 84, 12, 38, 50, 10], ⟨167, true, (180499/1000000)⟩⟩, ⟨.polynomial 51, [57, 74], ⟨34, true, (330887/1000000)⟩⟩, ⟨.polynomial 0, [2, 83], ⟨35, true, (28447/40000)⟩⟩]
def state43 : List Endpoint := [⟨35, true, (28447/40000)⟩, ⟨34, true, (330887/1000000)⟩, ⟨167, true, (180499/1000000)⟩, ⟨367, true, (4453/40000)⟩, ⟨137, true, (63663/250000)⟩, ⟨127, true, (116631/500000)⟩, ⟨67, true, (85743/500000)⟩, ⟨37, true, (81993/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨35, true, (28447/40000)⟩, ⟨34, true, (330887/1000000)⟩, ⟨167, true, (180499/1000000)⟩, ⟨367, true, (4453/40000)⟩, ⟨137, true, (63663/250000)⟩, ⟨127, true, (116631/500000)⟩, ⟨67, true, (85743/500000)⟩, ⟨37, true, (81993/200000)⟩, ⟨347, true, (1999/12500)⟩, ⟨26, true, (93279/1000000)⟩, ⟨137, false, (532951/1000000)⟩, ⟨356, true, (5307/31250)⟩, ⟨179, true, (47787/500000)⟩, ⟨69, true, (75913/500000)⟩, ⟨457, true, (100559/1000000)⟩, ⟨357, true, (143801/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨135, false, (872581/1000000)⟩, ⟨46, true, (28911/250000)⟩, ⟨569, true, (19973/62500)⟩, ⟨259, true, (99949/250000)⟩, ⟨249, true, (211211/500000)⟩, ⟨245, true, (390389/1000000)⟩, ⟨13, true, (171023/500000)⟩, ⟨356, false, (106549/250000)⟩, ⟨25, true, (391467/1000000)⟩, ⟨379, true, (175159/1000000)⟩, ⟨49, true, (233137/1000000)⟩, ⟨47, true, (32527/200000)⟩, ⟨59, true, (35143/250000)⟩, ⟨147, true, (114051/1000000)⟩, ⟨149, true, (5157/50000)⟩, ⟨345, true, (127419/1000000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 29, 30, 31, 33, 35, 37, 38, 40, 45, 47, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [9, 18, 66], ⟨24, true, (301923/1000000)⟩⟩, ⟨.polynomial 56, [74, 71, 17], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 57, [75, 15, 59], ⟨39, true, (168913/500000)⟩⟩, ⟨.polynomial 79, [31, 75, 17], ⟨45, true, (178097/500000)⟩⟩, ⟨.polynomial 58, [76, 10, 56], ⟨56, true, (178743/500000)⟩⟩, ⟨.polynomial 80, [74, 70, 16], ⟨235, true, (22239/62500)⟩⟩, ⟨.polynomial 59, [75, 68, 9], ⟨237, true, (11893/40000)⟩⟩, ⟨.polynomial 61, [71, 12, 61], ⟨125, true, (209631/500000)⟩⟩]
def state44 : List Endpoint := [⟨125, true, (209631/500000)⟩, ⟨237, true, (11893/40000)⟩, ⟨235, true, (22239/62500)⟩, ⟨56, true, (178743/500000)⟩, ⟨45, true, (178097/500000)⟩, ⟨39, true, (168913/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨24, true, (301923/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [23, 12, 62], ⟨135, true, (491453/1000000)⟩⟩, ⟨.polynomial 81, [23, 64, 60], ⟨459, true, (286559/1000000)⟩⟩, ⟨.polynomial 64, [64, 62, 12], ⟨156, true, (366499/1000000)⟩⟩, ⟨.polynomial 2, [11, 82, 34, 40, 56], ⟨15, true, (8559/62500)⟩⟩, ⟨.polynomial 66, [85, 41, 9, 7, 59], ⟨69, true, (30611/200000)⟩⟩, ⟨.polynomial 88, [12, 78, 38, 79, 54], ⟨26, true, (5841/62500)⟩⟩, ⟨.polynomial 4, [14, 73, 12, 46, 62], ⟨358, true, (12727/100000)⟩⟩, ⟨.polynomial 5, [16, 73, 88, 75, 61], ⟨346, true, (108673/1000000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (108673/1000000)⟩, ⟨358, true, (12727/100000)⟩, ⟨26, true, (5841/62500)⟩, ⟨69, true, (30611/200000)⟩, ⟨15, true, (8559/62500)⟩, ⟨156, true, (366499/1000000)⟩, ⟨459, true, (286559/1000000)⟩, ⟨135, true, (491453/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 6, [16, 74, 89, 7, 62], ⟨356, true, (170013/1000000)⟩⟩, ⟨.polynomial 8, [49, 48, 77, 7, 54], ⟨349, true, (123283/500000)⟩⟩, ⟨.polynomial 9, [18, 82, 90, 12, 67], ⟨357, true, (35953/250000)⟩⟩, ⟨.polynomial 82, [15, 83, 91, 41, 68], ⟨457, true, (50313/500000)⟩⟩, ⟨.polynomial 83, [20, 76, 16, 5, 62], ⟨345, true, (63919/500000)⟩⟩, ⟨.polynomial 13, [44, 74, 92, 12, 64], ⟨139, true, (11783/100000)⟩⟩, ⟨.polynomial 67, [82, 34, 0, 52, 32], ⟨149, true, (103733/1000000)⟩⟩, ⟨.polynomial 68, [41, 88, 18, 89, 56], ⟨456, true, (41161/200000)⟩⟩]
def state46 : List Endpoint := [⟨456, true, (41161/200000)⟩, ⟨149, true, (103733/1000000)⟩, ⟨139, true, (11783/100000)⟩, ⟨345, true, (63919/500000)⟩, ⟨457, true, (50313/500000)⟩, ⟨357, true, (35953/250000)⟩, ⟨349, true, (123283/500000)⟩, ⟨356, true, (170013/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 69, [97, 13, 19, 82, 48], ⟨16, true, (7899/50000)⟩⟩, ⟨.polynomial 70, [90, 22, 44, 100, 45, 98, 72], ⟨269, true, (7027/62500)⟩⟩, ⟨.polynomial 71, [86, 21, 84, 22, 10, 14, 73], ⟨146, true, (233891/1000000)⟩⟩, ⟨.polynomial 72, [39, 49, 82, 19, 4, 91, 66], ⟨147, true, (11447/100000)⟩⟩, ⟨.polynomial 20, [4, 6, 47, 88, 18, 86, 45], ⟨469, true, (54671/250000)⟩⟩, ⟨.polynomial 87, [17, 55, 82, 36, 100, 10, 39], ⟨59, true, (141641/1000000)⟩⟩, ⟨.polynomial 23, [30, 85, 0, 38, 27, 10, 68], ⟨47, true, (20441/125000)⟩⟩, ⟨.polynomial 74, [56, 86, 95, 58, 103, 52, 67], ⟨27, true, (51867/250000)⟩⟩]
def state47 : List Endpoint := [⟨27, true, (51867/250000)⟩, ⟨47, true, (20441/125000)⟩, ⟨59, true, (141641/1000000)⟩, ⟨469, true, (54671/250000)⟩, ⟨147, true, (11447/100000)⟩, ⟨146, true, (233891/1000000)⟩, ⟨269, true, (7027/62500)⟩, ⟨16, true, (7899/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 24, [32, 9, 20, 14, 55, 22, 49], ⟨49, true, (23557/100000)⟩⟩, ⟨.polynomial 29, [55, 45, 25, 88, 100, 84, 70], ⟨279, true, (107129/500000)⟩⟩, ⟨.polynomial 30, [13, 46, 25, 89, 94, 85, 71], ⟨379, true, (17547/100000)⟩⟩, ⟨.polynomial 84, [24, 90, 8, 86, 11, 47, 72], ⟨679, true, (67157/500000)⟩⟩, ⟨.polynomial 89, [22, 54, 102], ⟨24, true, (3021/10000)⟩⟩, ⟨.polynomial 31, [5, 109, 101], ⟨25, true, (98367/250000)⟩⟩, ⟨.polynomial 75, [85, 111, 33], ⟨356, false, (423979/1000000)⟩⟩, ⟨.polynomial 34, [112, 14, 97], ⟨13, true, (17199/50000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (17199/50000)⟩, ⟨356, false, (423979/1000000)⟩, ⟨25, true, (98367/250000)⟩, ⟨24, true, (3021/10000)⟩, ⟨679, true, (67157/500000)⟩, ⟨379, true, (17547/100000)⟩, ⟨279, true, (107129/500000)⟩, ⟨49, true, (23557/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨13, true, (17199/50000)⟩, ⟨356, false, (423979/1000000)⟩, ⟨25, true, (98367/250000)⟩, ⟨24, true, (3021/10000)⟩, ⟨679, true, (67157/500000)⟩, ⟨379, true, (17547/100000)⟩, ⟨279, true, (107129/500000)⟩, ⟨49, true, (23557/100000)⟩, ⟨27, true, (51867/250000)⟩, ⟨47, true, (20441/125000)⟩, ⟨59, true, (141641/1000000)⟩, ⟨469, true, (54671/250000)⟩, ⟨147, true, (11447/100000)⟩, ⟨146, true, (233891/1000000)⟩, ⟨269, true, (7027/62500)⟩, ⟨16, true, (7899/50000)⟩, ⟨456, true, (41161/200000)⟩, ⟨149, true, (103733/1000000)⟩, ⟨139, true, (11783/100000)⟩, ⟨345, true, (63919/500000)⟩, ⟨457, true, (50313/500000)⟩, ⟨357, true, (35953/250000)⟩, ⟨356, true, (170013/1000000)⟩, ⟨346, true, (108673/1000000)⟩, ⟨26, true, (5841/62500)⟩, ⟨69, true, (30611/200000)⟩, ⟨156, true, (366499/1000000)⟩, ⟨125, true, (209631/500000)⟩, ⟨237, true, (11893/40000)⟩, ⟨56, true, (178743/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨35, true, (28447/40000)⟩, ⟨34, true, (330887/1000000)⟩, ⟨137, true, (63663/250000)⟩, ⟨127, true, (116631/500000)⟩, ⟨67, true, (85743/500000)⟩, ⟨37, true, (81993/200000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 29, 32, 33, 35, 38, 40, 41, 44, 45, 46, 47, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 36, [77, 25, 61], ⟨39, true, (67811/200000)⟩⟩, ⟨.polynomial 37, [10, 77, 21], ⟨45, true, (178577/500000)⟩⟩, ⟨.polynomial 39, [75, 71, 24], ⟨235, true, (356013/1000000)⟩⟩, ⟨.polynomial 40, [73, 72, 19], ⟨245, true, (78361/200000)⟩⟩, ⟨.polynomial 41, [74, 18, 15], ⟨249, true, (106029/250000)⟩⟩, ⟨.polynomial 43, [73, 11, 60], ⟨259, true, (200129/500000)⟩⟩, ⟨.polynomial 76, [27, 39, 64], ⟨135, true, (61433/125000)⟩⟩, ⟨.polynomial 85, [63, 62, 11], ⟨569, true, (160157/500000)⟩⟩]
def state49 : List Endpoint := [⟨569, true, (160157/500000)⟩, ⟨135, true, (61433/125000)⟩, ⟨259, true, (200129/500000)⟩, ⟨249, true, (106029/250000)⟩, ⟨245, true, (78361/200000)⟩, ⟨235, true, (356013/1000000)⟩, ⟨45, true, (178577/500000)⟩, ⟨39, true, (67811/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 47, [37, 56], ⟨46, true, (58183/500000)⟩⟩, ⟨.polynomial 78, [37, 47], ⟨234, true, (30953/250000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (436081/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 81, 2, 35, 41, 83, 74], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [65, 80, 88, 20, 43, 9], ⟨357, true, (71919/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [66, 81, 89, 21, 11, 9], ⟨457, true, (50473/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [65, 36, 43, 91, 13, 24], ⟨69, true, (153671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 37, 44, 92, 90, 33, 72], ⟨169, true, (2063/20000)⟩⟩]
def state50 : List Endpoint := [⟨169, true, (2063/20000)⟩, ⟨69, true, (153671/1000000)⟩, ⟨457, true, (50473/500000)⟩, ⟨357, true, (71919/500000)⟩, ⟨368, true, (60987/500000)⟩, ⟨135, false, (436081/500000)⟩, ⟨234, true, (30953/250000)⟩, ⟨46, true, (58183/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 3, 92, 52, 91, 34, 73], ⟨179, true, (2391/25000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [67, 79, 32, 94, 48, 10], ⟨356, true, (85007/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [57, 74, 53, 94, 18, 7, 80], ⟨137, false, (532361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [64, 35, 88, 89, 22, 21], ⟨26, true, (3/32)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [64, 78, 54, 88, 10, 39, 84], ⟨347, true, (80029/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [62, 79, 33, 7, 53, 52, 21], ⟨37, true, (205337/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 80, 34, 8, 13, 51, 37], ⟨67, true, (21617/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [63, 78, 82, 9, 94, 50, 90], ⟨127, true, (116639/500000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (116639/500000)⟩, ⟨67, true, (21617/125000)⟩, ⟨37, true, (205337/500000)⟩, ⟨347, true, (80029/500000)⟩, ⟨26, true, (3/32)⟩, ⟨137, false, (532361/1000000)⟩, ⟨356, true, (85007/500000)⟩, ⟨179, true, (2391/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [64, 79, 83, 10, 88, 17, 42], ⟨137, true, (63819/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [65, 80, 84, 11, 48, 7, 86], ⟨367, true, (22273/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [66, 81, 85, 12, 39, 52, 10], ⟨167, true, (181239/1000000)⟩⟩, ⟨.polynomial 51, [58, 75], ⟨34, true, (13237/40000)⟩⟩, ⟨.polynomial 0, [2, 84], ⟨35, true, (142243/200000)⟩⟩, ⟨.polynomial 53, [9, 20, 99], ⟨24, true, (75779/250000)⟩⟩, ⟨.polynomial 56, [107, 104, 18], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 57, [108, 16, 92], ⟨39, true, (339671/1000000)⟩⟩]
def state52 : List Endpoint := [⟨39, true, (339671/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨24, true, (75779/250000)⟩, ⟨35, true, (142243/200000)⟩, ⟨34, true, (13237/40000)⟩, ⟨167, true, (181239/1000000)⟩, ⟨367, true, (22273/200000)⟩, ⟨137, true, (63819/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨39, true, (339671/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨24, true, (75779/250000)⟩, ⟨35, true, (142243/200000)⟩, ⟨34, true, (13237/40000)⟩, ⟨167, true, (181239/1000000)⟩, ⟨367, true, (22273/200000)⟩, ⟨137, true, (63819/250000)⟩, ⟨127, true, (116639/500000)⟩, ⟨67, true, (21617/125000)⟩, ⟨37, true, (205337/500000)⟩, ⟨347, true, (80029/500000)⟩, ⟨137, false, (532361/1000000)⟩, ⟨356, true, (85007/500000)⟩, ⟨179, true, (2391/25000)⟩, ⟨457, true, (50473/500000)⟩, ⟨357, true, (71919/500000)⟩, ⟨135, false, (436081/500000)⟩, ⟨46, true, (58183/500000)⟩, ⟨569, true, (160157/500000)⟩, ⟨259, true, (200129/500000)⟩, ⟨249, true, (106029/250000)⟩, ⟨245, true, (78361/200000)⟩, ⟨13, true, (17199/50000)⟩, ⟨356, false, (423979/1000000)⟩, ⟨25, true, (98367/250000)⟩, ⟨379, true, (17547/100000)⟩, ⟨49, true, (23557/100000)⟩, ⟨47, true, (20441/125000)⟩, ⟨59, true, (141641/1000000)⟩, ⟨147, true, (11447/100000)⟩, ⟨149, true, (103733/1000000)⟩, ⟨345, true, (63919/500000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 21, 23, 24, 26, 27, 28, 32, 33, 34, 37, 39, 41, 42, 44, 49, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 79, [28, 70, 15], ⟨45, true, (178737/500000)⟩⟩, ⟨.polynomial 58, [71, 10, 52], ⟨56, true, (44867/125000)⟩⟩, ⟨.polynomial 80, [69, 66, 15], ⟨235, true, (178007/500000)⟩⟩, ⟨.polynomial 59, [70, 64, 9], ⟨237, true, (59473/200000)⟩⟩, ⟨.polynomial 61, [67, 12, 57], ⟨125, true, (209639/500000)⟩⟩, ⟨.polynomial 62, [21, 12, 58], ⟨135, true, (246057/500000)⟩⟩, ⟨.polynomial 81, [21, 60, 56], ⟨459, true, (143473/500000)⟩⟩, ⟨.polynomial 64, [60, 58, 12], ⟨156, true, (367239/1000000)⟩⟩]
def state53 : List Endpoint := [⟨156, true, (367239/1000000)⟩, ⟨459, true, (143473/500000)⟩, ⟨135, true, (246057/500000)⟩, ⟨125, true, (209639/500000)⟩, ⟨237, true, (59473/200000)⟩, ⟨235, true, (178007/500000)⟩, ⟨56, true, (44867/125000)⟩, ⟨45, true, (178737/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [11, 77, 31, 37, 53], ⟨15, true, (27543/200000)⟩⟩, ⟨.polynomial 66, [80, 38, 9, 7, 56], ⟨69, true, (77243/500000)⟩⟩, ⟨.polynomial 88, [12, 74, 35, 75, 51], ⟨26, true, (93887/1000000)⟩⟩, ⟨.polynomial 4, [14, 69, 12, 43, 59], ⟨358, true, (12743/100000)⟩⟩, ⟨.polynomial 5, [16, 69, 83, 71, 58], ⟨346, true, (108679/1000000)⟩⟩, ⟨.polynomial 6, [16, 70, 84, 7, 59], ⟨356, true, (2658/15625)⟩⟩, ⟨.polynomial 8, [46, 45, 73, 7, 51], ⟨349, true, (247079/1000000)⟩⟩, ⟨.polynomial 9, [18, 78, 85, 12, 64], ⟨357, true, (143843/1000000)⟩⟩]
def state54 : List Endpoint := [⟨357, true, (143843/1000000)⟩, ⟨349, true, (247079/1000000)⟩, ⟨356, true, (2658/15625)⟩, ⟨346, true, (108679/1000000)⟩, ⟨358, true, (12743/100000)⟩, ⟨26, true, (93887/1000000)⟩, ⟨69, true, (77243/500000)⟩, ⟨15, true, (27543/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 82, [15, 79, 86, 38, 65], ⟨457, true, (100989/1000000)⟩⟩, ⟨.polynomial 83, [20, 72, 16, 5, 59], ⟨345, true, (64047/500000)⟩⟩, ⟨.polynomial 13, [41, 70, 87, 12, 61], ⟨139, true, (118197/1000000)⟩⟩, ⟨.polynomial 67, [78, 33, 0, 49, 31], ⟨149, true, (52037/500000)⟩⟩, ⟨.polynomial 68, [38, 84, 18, 85, 53], ⟨456, true, (827/4000)⟩⟩, ⟨.polynomial 69, [92, 13, 19, 78, 45], ⟨16, true, (79643/500000)⟩⟩, ⟨.polynomial 70, [86, 22, 41, 95, 42, 93, 69], ⟨269, true, (112757/1000000)⟩⟩, ⟨.polynomial 71, [82, 21, 80, 22, 10, 14, 70], ⟨146, true, (4697/20000)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (4697/20000)⟩, ⟨269, true, (112757/1000000)⟩, ⟨16, true, (79643/500000)⟩, ⟨456, true, (827/4000)⟩, ⟨149, true, (52037/500000)⟩, ⟨139, true, (118197/1000000)⟩, ⟨345, true, (64047/500000)⟩, ⟨457, true, (100989/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [38, 46, 78, 19, 4, 87, 63], ⟨147, true, (114729/1000000)⟩⟩, ⟨.polynomial 20, [4, 6, 44, 84, 18, 82, 42], ⟨469, true, (10971/50000)⟩⟩, ⟨.polynomial 87, [17, 52, 78, 36, 95, 10, 38], ⟨59, true, (71131/500000)⟩⟩, ⟨.polynomial 23, [30, 81, 0, 38, 27, 10, 65], ⟨47, true, (164103/1000000)⟩⟩, ⟨.polynomial 74, [53, 82, 91, 55, 98, 49, 64], ⟨27, true, (208683/1000000)⟩⟩, ⟨.polynomial 24, [32, 9, 20, 14, 52, 22, 46], ⟨49, true, (237053/1000000)⟩⟩, ⟨.polynomial 29, [52, 44, 25, 84, 96, 80, 67], ⟨279, true, (214547/1000000)⟩⟩, ⟨.polynomial 30, [13, 45, 25, 85, 90, 81, 68], ⟨379, true, (87819/500000)⟩⟩]
def state56 : List Endpoint := [⟨379, true, (87819/500000)⟩, ⟨279, true, (214547/1000000)⟩, ⟨49, true, (237053/1000000)⟩, ⟨27, true, (208683/1000000)⟩, ⟨47, true, (164103/1000000)⟩, ⟨59, true, (71131/500000)⟩, ⟨469, true, (10971/50000)⟩, ⟨147, true, (114729/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 84, [24, 86, 8, 82, 11, 46, 69], ⟨679, true, (6739/50000)⟩⟩, ⟨.polynomial 89, [22, 51, 98], ⟨24, true, (303253/1000000)⟩⟩, ⟨.polynomial 31, [5, 104, 97], ⟨25, true, (394683/1000000)⟩⟩, ⟨.polynomial 75, [82, 106, 33], ⟨356, false, (422529/1000000)⟩⟩, ⟨.polynomial 34, [107, 14, 93], ⟨13, true, (172643/500000)⟩⟩, ⟨.polynomial 36, [108, 27, 93], ⟨39, true, (170243/500000)⟩⟩, ⟨.polynomial 37, [10, 108, 21], ⟨45, true, (89523/250000)⟩⟩, ⟨.polynomial 39, [106, 103, 25], ⟨235, true, (22257/62500)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (22257/62500)⟩, ⟨45, true, (89523/250000)⟩, ⟨39, true, (170243/500000)⟩, ⟨13, true, (172643/500000)⟩, ⟨356, false, (422529/1000000)⟩, ⟨25, true, (394683/1000000)⟩, ⟨24, true, (303253/1000000)⟩, ⟨679, true, (6739/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨235, true, (22257/62500)⟩, ⟨45, true, (89523/250000)⟩, ⟨39, true, (170243/500000)⟩, ⟨13, true, (172643/500000)⟩, ⟨356, false, (422529/1000000)⟩, ⟨25, true, (394683/1000000)⟩, ⟨24, true, (303253/1000000)⟩, ⟨679, true, (6739/50000)⟩, ⟨379, true, (87819/500000)⟩, ⟨279, true, (214547/1000000)⟩, ⟨49, true, (237053/1000000)⟩, ⟨27, true, (208683/1000000)⟩, ⟨47, true, (164103/1000000)⟩, ⟨59, true, (71131/500000)⟩, ⟨469, true, (10971/50000)⟩, ⟨147, true, (114729/1000000)⟩, ⟨146, true, (4697/20000)⟩, ⟨269, true, (112757/1000000)⟩, ⟨16, true, (79643/500000)⟩, ⟨456, true, (827/4000)⟩, ⟨149, true, (52037/500000)⟩, ⟨139, true, (118197/1000000)⟩, ⟨345, true, (64047/500000)⟩, ⟨357, true, (143843/1000000)⟩, ⟨356, true, (2658/15625)⟩, ⟨346, true, (108679/1000000)⟩, ⟨156, true, (367239/1000000)⟩, ⟨125, true, (209639/500000)⟩, ⟨237, true, (59473/200000)⟩, ⟨56, true, (44867/125000)⟩, ⟨38, true, (153987/500000)⟩, ⟨35, true, (142243/200000)⟩, ⟨34, true, (13237/40000)⟩, ⟨137, true, (63819/250000)⟩, ⟨127, true, (116639/500000)⟩, ⟨67, true, (21617/125000)⟩, ⟨37, true, (205337/500000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 32, 35, 36, 38, 41, 43, 44, 47, 48, 49, 50, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 40, [69, 68, 19], ⟨245, true, (1571/4000)⟩⟩, ⟨.polynomial 41, [70, 18, 15], ⟨249, true, (425177/1000000)⟩⟩, ⟨.polynomial 43, [69, 11, 56], ⟨259, true, (400547/1000000)⟩⟩, ⟨.polynomial 76, [26, 36, 60], ⟨135, true, (492119/1000000)⟩⟩, ⟨.polynomial 85, [59, 58, 11], ⟨569, true, (16039/50000)⟩⟩, ⟨.polynomial 47, [34, 53], ⟨46, true, (58419/500000)⟩⟩, ⟨.polynomial 78, [34, 44], ⟨234, true, (123829/1000000)⟩⟩, ⟨.polynomial 86, [29], ⟨135, false, (435953/500000)⟩⟩]
def state58 : List Endpoint := [⟨135, false, (435953/500000)⟩, ⟨234, true, (123829/1000000)⟩, ⟨46, true, (58419/500000)⟩, ⟨569, true, (16039/50000)⟩, ⟨135, true, (492119/1000000)⟩, ⟨259, true, (400547/1000000)⟩, ⟨249, true, (425177/1000000)⟩, ⟨245, true, (1571/4000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [61, 75, 82, 19, 39, 8], ⟨357, true, (143857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [62, 76, 83, 20, 10, 8], ⟨457, true, (253/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [61, 34, 39, 85, 12, 23], ⟨69, true, (77443/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 35, 40, 86, 84, 32, 67], ⟨169, true, (51671/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 3, 86, 48, 85, 33, 68], ⟨179, true, (95679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [63, 74, 31, 88, 44, 9], ⟨356, true, (170113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [53, 69, 49, 88, 17, 6, 75], ⟨137, false, (265991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [60, 34, 83, 84, 21, 20], ⟨26, true, (94069/1000000)⟩⟩]
def state59 : List Endpoint := [⟨26, true, (94069/1000000)⟩, ⟨137, false, (265991/500000)⟩, ⟨356, true, (170113/1000000)⟩, ⟨179, true, (95679/1000000)⟩, ⟨169, true, (51671/500000)⟩, ⟨69, true, (77443/500000)⟩, ⟨457, true, (253/2500)⟩, ⟨357, true, (143857/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 73, 50, 83, 9, 38, 79], ⟨347, true, (160141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 74, 32, 7, 49, 48, 20], ⟨37, true, (205561/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 75, 33, 8, 12, 47, 36], ⟨67, true, (2717/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [59, 73, 77, 9, 89, 46, 85], ⟨127, true, (233281/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [60, 74, 78, 10, 83, 16, 41], ⟨137, true, (255627/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [61, 75, 79, 11, 46, 7, 81], ⟨367, true, (55693/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [62, 76, 80, 12, 38, 48, 10], ⟨167, true, (181691/1000000)⟩⟩, ⟨.polynomial 51, [54, 71], ⟨34, true, (330943/1000000)⟩⟩]
def state60 : List Endpoint := [⟨34, true, (330943/1000000)⟩, ⟨167, true, (181691/1000000)⟩, ⟨367, true, (55693/500000)⟩, ⟨137, true, (255627/1000000)⟩, ⟨127, true, (233281/1000000)⟩, ⟨67, true, (2717/15625)⟩, ⟨37, true, (205561/500000)⟩, ⟨347, true, (160141/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 0, [2, 79], ⟨35, true, (177809/250000)⟩⟩, ⟨.polynomial 53, [9, 19, 94], ⟨24, true, (303907/1000000)⟩⟩, ⟨.polynomial 57, [101, 15, 86], ⟨39, true, (170443/500000)⟩⟩, ⟨.polynomial 79, [39, 101, 17], ⟨45, true, (358303/1000000)⟩⟩, ⟨.polynomial 58, [102, 9, 83], ⟨56, true, (22493/62500)⟩⟩, ⟨.polynomial 80, [100, 97, 15], ⟨235, true, (356113/1000000)⟩⟩, ⟨.polynomial 59, [101, 95, 8], ⟨237, true, (148693/500000)⟩⟩, ⟨.polynomial 61, [98, 11, 88], ⟨125, true, (419281/1000000)⟩⟩]
def state61 : List Endpoint := [⟨125, true, (419281/1000000)⟩, ⟨237, true, (148693/500000)⟩, ⟨235, true, (356113/1000000)⟩, ⟨56, true, (22493/62500)⟩, ⟨45, true, (358303/1000000)⟩, ⟨39, true, (170443/500000)⟩, ⟨24, true, (303907/1000000)⟩, ⟨35, true, (177809/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨125, true, (419281/1000000)⟩, ⟨237, true, (148693/500000)⟩, ⟨235, true, (356113/1000000)⟩, ⟨56, true, (22493/62500)⟩, ⟨45, true, (358303/1000000)⟩, ⟨39, true, (170443/500000)⟩, ⟨24, true, (303907/1000000)⟩, ⟨35, true, (177809/250000)⟩, ⟨34, true, (330943/1000000)⟩, ⟨167, true, (181691/1000000)⟩, ⟨137, true, (255627/1000000)⟩, ⟨127, true, (233281/1000000)⟩, ⟨67, true, (2717/15625)⟩, ⟨37, true, (205561/500000)⟩, ⟨347, true, (160141/1000000)⟩, ⟨137, false, (265991/500000)⟩, ⟨179, true, (95679/1000000)⟩, ⟨457, true, (253/2500)⟩, ⟨357, true, (143857/1000000)⟩, ⟨135, false, (435953/500000)⟩, ⟨46, true, (58419/500000)⟩, ⟨569, true, (16039/50000)⟩, ⟨259, true, (400547/1000000)⟩, ⟨249, true, (425177/1000000)⟩, ⟨245, true, (1571/4000)⟩, ⟨13, true, (172643/500000)⟩, ⟨356, false, (422529/1000000)⟩, ⟨25, true, (394683/1000000)⟩, ⟨379, true, (87819/500000)⟩, ⟨49, true, (237053/1000000)⟩, ⟨59, true, (71131/500000)⟩, ⟨147, true, (114729/1000000)⟩, ⟨149, true, (52037/500000)⟩, ⟨345, true, (64047/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 19, 22, 23, 24, 26, 27, 29, 30, 31, 35, 36, 37, 40, 42, 45, 47, 52, 54, 62, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [18, 10, 55], ⟨135, true, (123121/250000)⟩⟩, ⟨.polynomial 81, [18, 57, 53], ⟨459, true, (359/1250)⟩⟩, ⟨.polynomial 64, [57, 55, 11], ⟨156, true, (367691/1000000)⟩⟩, ⟨.polynomial 2, [10, 73, 28, 33, 50], ⟨15, true, (34549/250000)⟩⟩, ⟨.polynomial 66, [76, 34, 9, 7, 53], ⟨69, true, (77711/500000)⟩⟩, ⟨.polynomial 88, [11, 70, 32, 71, 48], ⟨26, true, (94157/1000000)⟩⟩, ⟨.polynomial 4, [13, 66, 40, 39, 56], ⟨358, true, (15941/125000)⟩⟩, ⟨.polynomial 5, [15, 66, 79, 68, 55], ⟨346, true, (108681/1000000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (108681/1000000)⟩, ⟨358, true, (15941/125000)⟩, ⟨26, true, (94157/1000000)⟩, ⟨69, true, (77711/500000)⟩, ⟨15, true, (34549/250000)⟩, ⟨156, true, (367691/1000000)⟩, ⟨459, true, (359/1250)⟩, ⟨135, true, (123121/250000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 6, [15, 67, 80, 7, 56], ⟨356, true, (170167/1000000)⟩⟩, ⟨.polynomial 8, [42, 41, 70, 7, 48], ⟨349, true, (123701/500000)⟩⟩, ⟨.polynomial 9, [17, 74, 81, 12, 61], ⟨357, true, (7193/50000)⟩⟩, ⟨.polynomial 82, [15, 75, 82, 35, 62], ⟨457, true, (25307/250000)⟩⟩, ⟨.polynomial 83, [19, 69, 16, 5, 56], ⟨345, true, (64129/500000)⟩⟩, ⟨.polynomial 13, [38, 67, 83, 12, 58], ⟨139, true, (59217/500000)⟩⟩, ⟨.polynomial 67, [75, 30, 0, 45, 29], ⟨149, true, (104289/1000000)⟩⟩, ⟨.polynomial 68, [35, 80, 18, 81, 50], ⟨456, true, (20737/100000)⟩⟩]
def state63 : List Endpoint := [⟨456, true, (20737/100000)⟩, ⟨149, true, (104289/1000000)⟩, ⟨139, true, (59217/500000)⟩, ⟨345, true, (64129/500000)⟩, ⟨457, true, (25307/250000)⟩, ⟨357, true, (7193/50000)⟩, ⟨349, true, (123701/500000)⟩, ⟨356, true, (170167/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 69, [88, 13, 19, 75, 42], ⟨16, true, (80071/500000)⟩⟩, ⟨.polynomial 70, [82, 22, 38, 91, 39, 89, 66], ⟨269, true, (112967/1000000)⟩⟩, ⟨.polynomial 71, [79, 21, 77, 22, 10, 14, 67], ⟨146, true, (9419/40000)⟩⟩, ⟨.polynomial 72, [35, 43, 75, 19, 4, 83, 60], ⟨147, true, (114897/1000000)⟩⟩, ⟨.polynomial 20, [4, 6, 41, 81, 18, 79, 39], ⟨469, true, (109943/500000)⟩⟩, ⟨.polynomial 87, [17, 49, 75, 34, 91, 10, 36], ⟨59, true, (142647/1000000)⟩⟩, ⟨.polynomial 23, [29, 78, 0, 36, 27, 10, 62], ⟨47, true, (6579/40000)⟩⟩, ⟨.polynomial 74, [50, 79, 87, 52, 94, 46, 61], ⟨27, true, (209427/1000000)⟩⟩]
def state64 : List Endpoint := [⟨27, true, (209427/1000000)⟩, ⟨47, true, (6579/40000)⟩, ⟨59, true, (142647/1000000)⟩, ⟨469, true, (109943/500000)⟩, ⟨147, true, (114897/1000000)⟩, ⟨146, true, (9419/40000)⟩, ⟨269, true, (112967/1000000)⟩, ⟨16, true, (80071/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 24, [31, 9, 20, 14, 49, 22, 43], ⟨49, true, (238019/1000000)⟩⟩, ⟨.polynomial 29, [49, 41, 25, 81, 92, 77, 64], ⟨279, true, (13421/62500)⟩⟩, ⟨.polynomial 30, [13, 42, 25, 82, 87, 78, 65], ⟨379, true, (21967/125000)⟩⟩, ⟨.polynomial 84, [24, 83, 8, 79, 11, 43, 66], ⟨679, true, (67539/500000)⟩⟩, ⟨.polynomial 89, [22, 48, 94], ⟨24, true, (60799/200000)⟩⟩, ⟨.polynomial 31, [5, 100, 93], ⟨25, true, (395427/1000000)⟩⟩, ⟨.polynomial 75, [79, 102, 33], ⟨356, false, (421577/1000000)⟩⟩, ⟨.polynomial 34, [103, 14, 90], ⟨13, true, (173071/500000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (173071/500000)⟩, ⟨356, false, (421577/1000000)⟩, ⟨25, true, (395427/1000000)⟩, ⟨24, true, (60799/200000)⟩, ⟨679, true, (67539/500000)⟩, ⟨379, true, (21967/125000)⟩, ⟨279, true, (13421/62500)⟩, ⟨49, true, (238019/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 36, [104, 27, 90], ⟨39, true, (170711/500000)⟩⟩, ⟨.polynomial 37, [10, 104, 21], ⟨45, true, (358703/1000000)⟩⟩, ⟨.polynomial 39, [102, 99, 25], ⟨235, true, (356167/1000000)⟩⟩, ⟨.polynomial 40, [101, 100, 19], ⟨245, true, (39337/100000)⟩⟩, ⟨.polynomial 41, [102, 18, 15], ⟨249, true, (425853/1000000)⟩⟩, ⟨.polynomial 43, [101, 11, 89], ⟨259, true, (12523/31250)⟩⟩, ⟨.polynomial 76, [27, 48, 93], ⟨135, true, (492487/1000000)⟩⟩, ⟨.polynomial 85, [92, 91, 11], ⟨569, true, (160539/500000)⟩⟩]
def state66 : List Endpoint := [⟨569, true, (160539/500000)⟩, ⟨135, true, (492487/1000000)⟩, ⟨259, true, (12523/31250)⟩, ⟨249, true, (425853/1000000)⟩, ⟨245, true, (39337/100000)⟩, ⟨235, true, (356167/1000000)⟩, ⟨45, true, (358703/1000000)⟩, ⟨39, true, (170711/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨569, true, (160539/500000)⟩, ⟨135, true, (492487/1000000)⟩, ⟨259, true, (12523/31250)⟩, ⟨249, true, (425853/1000000)⟩, ⟨245, true, (39337/100000)⟩, ⟨235, true, (356167/1000000)⟩, ⟨45, true, (358703/1000000)⟩, ⟨39, true, (170711/500000)⟩, ⟨13, true, (173071/500000)⟩, ⟨356, false, (421577/1000000)⟩, ⟨25, true, (395427/1000000)⟩, ⟨24, true, (60799/200000)⟩, ⟨379, true, (21967/125000)⟩, ⟨49, true, (238019/1000000)⟩, ⟨27, true, (209427/1000000)⟩, ⟨47, true, (6579/40000)⟩, ⟨59, true, (142647/1000000)⟩, ⟨147, true, (114897/1000000)⟩, ⟨146, true, (9419/40000)⟩, ⟨16, true, (80071/500000)⟩, ⟨456, true, (20737/100000)⟩, ⟨149, true, (104289/1000000)⟩, ⟨139, true, (59217/500000)⟩, ⟨345, true, (64129/500000)⟩, ⟨356, true, (170167/1000000)⟩, ⟨346, true, (108681/1000000)⟩, ⟨156, true, (367691/1000000)⟩, ⟨125, true, (419281/1000000)⟩, ⟨237, true, (148693/500000)⟩, ⟨56, true, (22493/62500)⟩, ⟨35, true, (177809/250000)⟩, ⟨34, true, (330943/1000000)⟩, ⟨127, true, (233281/1000000)⟩, ⟨67, true, (2717/15625)⟩, ⟨37, true, (205561/500000)⟩, ⟨38, true, (153987/500000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨125, false, (207906860449/250000000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (208518379699/250000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 31, 32, 37, 40, 41, 43, 47, 48, 51, 52, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 47, [29, 47], ⟨46, true, (29287/250000)⟩⟩, ⟨.polynomial 78, [29, 38], ⟨234, true, (61919/500000)⟩⟩, ⟨.polynomial 86, [25], ⟨135, false, (435871/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [55, 68, 75, 17, 33, 8], ⟨357, true, (143867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [56, 69, 76, 18, 10, 8], ⟨457, true, (50683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [55, 29, 34, 78, 12, 21], ⟨69, true, (155683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 30, 35, 79, 77, 28, 61], ⟨169, true, (103467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 3, 79, 41, 78, 29, 62], ⟨179, true, (11963/125000)⟩⟩]
def state67 : List Endpoint := [⟨179, true, (11963/125000)⟩, ⟨169, true, (103467/1000000)⟩, ⟨69, true, (155683/1000000)⟩, ⟨457, true, (50683/500000)⟩, ⟨357, true, (143867/1000000)⟩, ⟨135, false, (435871/500000)⟩, ⟨234, true, (61919/500000)⟩, ⟨46, true, (29287/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [57, 68, 27, 81, 38, 9], ⟨356, true, (21271/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [47, 63, 42, 81, 17, 6, 69], ⟨137, false, (106347/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [54, 30, 76, 77, 21, 20], ⟨26, true, (94269/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [54, 67, 43, 76, 9, 34, 73], ⟨347, true, (2503/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [52, 68, 29, 7, 43, 42, 20], ⟨37, true, (411409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [53, 69, 30, 8, 12, 42, 32], ⟨67, true, (174513/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [53, 67, 71, 9, 76, 15, 36], ⟨137, true, (255843/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [54, 68, 72, 10, 40, 6, 74], ⟨367, true, (55699/500000)⟩⟩]
def state68 : List Endpoint := [⟨367, true, (55699/500000)⟩, ⟨137, true, (255843/1000000)⟩, ⟨67, true, (174513/1000000)⟩, ⟨37, true, (411409/1000000)⟩, ⟨347, true, (2503/15625)⟩, ⟨26, true, (94269/1000000)⟩, ⟨137, false, (106347/200000)⟩, ⟨356, true, (21271/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [55, 69, 73, 11, 34, 42, 9], ⟨167, true, (9099/50000)⟩⟩, ⟨.polynomial 51, [47, 64], ⟨34, true, (330953/1000000)⟩⟩, ⟨.polynomial 0, [2, 72], ⟨35, true, (44453/62500)⟩⟩, ⟨.polynomial 53, [8, 18, 86], ⟨24, true, (304417/1000000)⟩⟩, ⟨.polynomial 57, [93, 14, 79], ⟨39, true, (341683/1000000)⟩⟩, ⟨.polynomial 79, [36, 93, 16], ⟨45, true, (358841/1000000)⟩⟩, ⟨.polynomial 58, [94, 8, 76], ⟨56, true, (360513/1000000)⟩⟩, ⟨.polynomial 80, [92, 89, 14], ⟨235, true, (44521/125000)⟩⟩]
def state69 : List Endpoint := [⟨235, true, (44521/125000)⟩, ⟨56, true, (360513/1000000)⟩, ⟨45, true, (358841/1000000)⟩, ⟨39, true, (341683/1000000)⟩, ⟨24, true, (304417/1000000)⟩, ⟨35, true, (44453/62500)⟩, ⟨34, true, (330953/1000000)⟩, ⟨167, true, (9099/50000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 62, [20, 9, 80], ⟨135, true, (49271/100000)⟩⟩, ⟨.polynomial 81, [20, 82, 78], ⟨459, true, (143683/500000)⟩⟩, ⟨.polynomial 64, [82, 80, 9], ⟨156, true, (18399/50000)⟩⟩, ⟨.polynomial 2, [8, 98, 35, 43, 75], ⟨15, true, (138503/1000000)⟩⟩, ⟨.polynomial 88, [8, 94, 38, 95, 72], ⟨26, true, (47163/500000)⟩⟩, ⟨.polynomial 4, [10, 90, 64, 52, 80], ⟨358, true, (12759/100000)⟩⟩, ⟨.polynomial 5, [12, 90, 103, 92, 79], ⟨346, true, (108683/1000000)⟩⟩, ⟨.polynomial 6, [12, 91, 104, 6, 80], ⟨356, true, (170201/1000000)⟩⟩]
def state70 : List Endpoint := [⟨356, true, (170201/1000000)⟩, ⟨346, true, (108683/1000000)⟩, ⟨358, true, (12759/100000)⟩, ⟨26, true, (47163/500000)⟩, ⟨15, true, (138503/1000000)⟩, ⟨156, true, (18399/50000)⟩, ⟨459, true, (143683/500000)⟩, ⟨135, true, (49271/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨356, true, (170201/1000000)⟩, ⟨346, true, (108683/1000000)⟩, ⟨358, true, (12759/100000)⟩, ⟨26, true, (47163/500000)⟩, ⟨15, true, (138503/1000000)⟩, ⟨156, true, (18399/50000)⟩, ⟨459, true, (143683/500000)⟩, ⟨135, true, (49271/100000)⟩, ⟨235, true, (44521/125000)⟩, ⟨56, true, (360513/1000000)⟩, ⟨45, true, (358841/1000000)⟩, ⟨39, true, (341683/1000000)⟩, ⟨35, true, (44453/62500)⟩, ⟨137, true, (255843/1000000)⟩, ⟨67, true, (174513/1000000)⟩, ⟨37, true, (411409/1000000)⟩, ⟨347, true, (2503/15625)⟩, ⟨137, false, (106347/200000)⟩, ⟨179, true, (11963/125000)⟩, ⟨135, false, (435871/500000)⟩, ⟨46, true, (29287/250000)⟩, ⟨569, true, (160539/500000)⟩, ⟨259, true, (12523/31250)⟩, ⟨249, true, (425853/1000000)⟩, ⟨245, true, (39337/100000)⟩, ⟨13, true, (173071/500000)⟩, ⟨356, false, (421577/1000000)⟩, ⟨25, true, (395427/1000000)⟩, ⟨379, true, (21967/125000)⟩, ⟨49, true, (238019/1000000)⟩, ⟨147, true, (114897/1000000)⟩, ⟨149, true, (104289/1000000)⟩, ⟨345, true, (64129/500000)⟩, ⟨125, true, (419281/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨26, false, (213799/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨359, false, (187711/250000)⟩, ⟨259, false, (187711/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 22, 24, 29, 31, 32, 34, 35, 36, 40, 41, 42, 44, 45, 49, 53, 55, 59, 67, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 8, [32, 31, 58, 6, 38], ⟨349, true, (247611/1000000)⟩⟩, ⟨.polynomial 9, [13, 62, 69, 9, 49], ⟨357, true, (143869/1000000)⟩⟩, ⟨.polynomial 82, [12, 63, 70, 26, 50], ⟨457, true, (12673/125000)⟩⟩, ⟨.polynomial 83, [15, 57, 13, 5, 45], ⟨345, true, (32091/250000)⟩⟩, ⟨.polynomial 13, [29, 55, 71, 11, 47], ⟨139, true, (118587/1000000)⟩⟩, ⟨.polynomial 67, [63, 23, 0, 35, 22], ⟨149, true, (26107/250000)⟩⟩, ⟨.polynomial 68, [26, 68, 15, 69, 41], ⟨456, true, (6493/31250)⟩⟩, ⟨.polynomial 69, [76, 12, 16, 63, 33], ⟨16, true, (32141/200000)⟩⟩]
def state71 : List Endpoint := [⟨16, true, (32141/200000)⟩, ⟨456, true, (6493/31250)⟩, ⟨149, true, (26107/250000)⟩, ⟨139, true, (118587/1000000)⟩, ⟨345, true, (32091/250000)⟩, ⟨457, true, (12673/125000)⟩, ⟨357, true, (143869/1000000)⟩, ⟨349, true, (247611/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 70, [70, 19, 29, 79, 30, 77, 54], ⟨269, true, (113103/1000000)⟩⟩, ⟨.polynomial 71, [67, 18, 65, 19, 10, 13, 55], ⟨146, true, (58971/250000)⟩⟩, ⟨.polynomial 72, [28, 34, 63, 43, 4, 71, 50], ⟨147, true, (57503/500000)⟩⟩, ⟨.polynomial 20, [4, 6, 32, 69, 17, 67, 30], ⟨469, true, (110093/500000)⟩⟩, ⟨.polynomial 87, [16, 40, 63, 27, 79, 10, 29], ⟨59, true, (35723/250000)⟩⟩, ⟨.polynomial 23, [25, 66, 0, 29, 24, 10, 52], ⟨47, true, (164717/1000000)⟩⟩, ⟨.polynomial 74, [41, 67, 75, 43, 82, 37, 51], ⟨27, true, (2099/10000)⟩⟩, ⟨.polynomial 24, [27, 9, 19, 14, 40, 21, 34], ⟨49, true, (119323/500000)⟩⟩]
def state72 : List Endpoint := [⟨49, true, (119323/500000)⟩, ⟨27, true, (2099/10000)⟩, ⟨47, true, (164717/1000000)⟩, ⟨59, true, (35723/250000)⟩, ⟨469, true, (110093/500000)⟩, ⟨147, true, (57503/500000)⟩, ⟨146, true, (58971/250000)⟩, ⟨269, true, (113103/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 89, [19, 36, 79], ⟨24, true, (152237/500000)⟩⟩, ⟨.polynomial 31, [2, 85, 78], ⟨25, true, (3959/10000)⟩⟩, ⟨.polynomial 75, [64, 87, 27], ⟨356, false, (52619/125000)⟩⟩, ⟨.polynomial 34, [88, 11, 75], ⟨13, true, (69341/200000)⟩⟩, ⟨.polynomial 37, [6, 88, 17], ⟨45, true, (359101/1000000)⟩⟩, ⟨.polynomial 39, [86, 83, 21], ⟨235, true, (356201/1000000)⟩⟩, ⟨.polynomial 40, [85, 84, 15], ⟨245, true, (24611/62500)⟩⟩, ⟨.polynomial 41, [86, 14, 11], ⟨249, true, (426289/1000000)⟩⟩]
def state73 : List Endpoint := [⟨249, true, (426289/1000000)⟩, ⟨245, true, (24611/62500)⟩, ⟨235, true, (356201/1000000)⟩, ⟨45, true, (359101/1000000)⟩, ⟨13, true, (69341/200000)⟩, ⟨356, false, (52619/125000)⟩, ⟨25, true, (3959/10000)⟩, ⟨24, true, (152237/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨249, true, (426289/1000000)⟩, ⟨245, true, (24611/62500)⟩, ⟨235, true, (356201/1000000)⟩, ⟨45, true, (359101/1000000)⟩, ⟨13, true, (69341/200000)⟩, ⟨356, false, (52619/125000)⟩, ⟨25, true, (3959/10000)⟩, ⟨24, true, (152237/500000)⟩, ⟨49, true, (119323/500000)⟩, ⟨27, true, (2099/10000)⟩, ⟨47, true, (164717/1000000)⟩, ⟨147, true, (57503/500000)⟩, ⟨146, true, (58971/250000)⟩, ⟨16, true, (32141/200000)⟩, ⟨456, true, (6493/31250)⟩, ⟨139, true, (118587/1000000)⟩, ⟨345, true, (32091/250000)⟩, ⟨357, true, (143869/1000000)⟩, ⟨356, true, (170201/1000000)⟩, ⟨346, true, (108683/1000000)⟩, ⟨156, true, (18399/50000)⟩, ⟨56, true, (360513/1000000)⟩, ⟨35, true, (44453/62500)⟩, ⟨137, true, (255843/1000000)⟩, ⟨67, true, (174513/1000000)⟩, ⟨37, true, (411409/1000000)⟩, ⟨125, true, (419281/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨259, false, (187711/250000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨35, false, (174893/200000)⟩, ⟨34, false, (82800776041/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 19, 20, 22, 24, 25, 29, 33, 36, 37, 38, 39, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 76, [17, 23, 43], ⟨135, true, (61589/125000)⟩⟩, ⟨.polynomial 47, [22, 36], ⟨46, true, (117351/1000000)⟩⟩, ⟨.polynomial 86, [18], ⟨135, false, (217909/250000)⟩⟩, ⟨.polynomial 86, [2], ⟨345, false, (63411/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [43, 56, 63, 13, 26, 6], ⟨357, true, (143873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [44, 57, 64, 14, 8, 6], ⟨457, true, (50737/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [43, 24, 27, 66, 64, 21, 48], ⟨169, true, (25887/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [44, 2, 66, 32, 65, 22, 49], ⟨179, true, (95721/1000000)⟩⟩]
def state74 : List Endpoint := [⟨179, true, (95721/1000000)⟩, ⟨169, true, (25887/250000)⟩, ⟨457, true, (50737/500000)⟩, ⟨357, true, (143873/1000000)⟩, ⟨345, false, (63411/125000)⟩, ⟨135, false, (217909/250000)⟩, ⟨46, true, (117351/1000000)⟩, ⟨135, true, (61589/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [36, 49, 32, 67, 12, 5, 55], ⟨137, false, (21263/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,2, false⟩, [41, 23, 62, 63, 16, 15], ⟨26, true, (47199/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [40, 53, 21, 4, 8, 31, 23], ⟨67, true, (87461/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [40, 51, 55, 5, 60, 10, 26], ⟨137, true, (12799/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [41, 52, 56, 6, 31, 30, 58], ⟨367, true, (22281/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [42, 53, 57, 7, 25, 33, 6], ⟨167, true, (182167/1000000)⟩⟩, ⟨.polynomial 51, [36, 49], ⟨34, true, (330959/1000000)⟩⟩, ⟨.polynomial 0, [2, 56], ⟨35, true, (142251/200000)⟩⟩]
def state75 : List Endpoint := [⟨35, true, (142251/200000)⟩, ⟨34, true, (330959/1000000)⟩, ⟨167, true, (182167/1000000)⟩, ⟨367, true, (22281/200000)⟩, ⟨137, true, (12799/50000)⟩, ⟨67, true, (87461/500000)⟩, ⟨26, true, (47199/500000)⟩, ⟨137, false, (21263/40000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 53, [6, 14, 70], ⟨24, true, (304749/1000000)⟩⟩, ⟨.polynomial 79, [27, 76, 11], ⟨45, true, (359191/1000000)⟩⟩, ⟨.polynomial 58, [77, 7, 59], ⟨56, true, (180461/500000)⟩⟩, ⟨.polynomial 62, [14, 7, 62], ⟨135, true, (492853/1000000)⟩⟩, ⟨.polynomial 90, [14, 31, 63], ⟨145, true, (7737/25000)⟩⟩, ⟨.polynomial 64, [64, 62, 7], ⟨156, true, (368167/1000000)⟩⟩, ⟨.polynomial 88, [5, 75, 28, 76, 54], ⟨26, true, (18887/200000)⟩⟩, ⟨.polynomial 4, [7, 71, 50, 39, 61], ⟨358, true, (127631/1000000)⟩⟩]
def state76 : List Endpoint := [⟨358, true, (127631/1000000)⟩, ⟨26, true, (18887/200000)⟩, ⟨156, true, (368167/1000000)⟩, ⟨145, true, (7737/25000)⟩, ⟨135, true, (492853/1000000)⟩, ⟨56, true, (180461/500000)⟩, ⟨45, true, (359191/1000000)⟩, ⟨24, true, (304749/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨358, true, (127631/1000000)⟩, ⟨26, true, (18887/200000)⟩, ⟨156, true, (368167/1000000)⟩, ⟨145, true, (7737/25000)⟩, ⟨135, true, (492853/1000000)⟩, ⟨56, true, (180461/500000)⟩, ⟨45, true, (359191/1000000)⟩, ⟨35, true, (142251/200000)⟩, ⟨34, true, (330959/1000000)⟩, ⟨137, false, (21263/40000)⟩, ⟨179, true, (95721/1000000)⟩, ⟨345, false, (63411/125000)⟩, ⟨249, true, (426289/1000000)⟩, ⟨245, true, (24611/62500)⟩, ⟨235, true, (356201/1000000)⟩, ⟨13, true, (69341/200000)⟩, ⟨356, false, (52619/125000)⟩, ⟨25, true, (3959/10000)⟩, ⟨49, true, (119323/500000)⟩, ⟨147, true, (57503/500000)⟩, ⟨125, true, (419281/1000000)⟩, ⟨38, true, (153987/500000)⟩, ⟨459, false, (469339945393/1000000000000)⟩, ⟨145, false, (28107926339/50000000000)⟩, ⟨259, false, (187711/250000)⟩, ⟨58, false, (174395460309/200000000000)⟩, ⟨15, false, (16446413041/25000000000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21892073661/50000000000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (29667162919/62500000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 9, 15, 16, 20, 24, 25, 26, 28, 29, 30, 32, 35, 50, 51, 53, 54, 55, 57, 58, 60, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 6, [7, 35, 47, 4, 27], ⟨356, true, (85111/500000)⟩⟩, ⟨.polynomial 91, [9, 35, 7, 37, 12], ⟨48, true, (126523/1000000)⟩⟩, ⟨.polynomial 7, [39, 36, 38, 5, 13], ⟨148, true, (34251/250000)⟩⟩, ⟨.polynomial 9, [10, 43, 49, 17, 31], ⟨357, true, (71937/500000)⟩⟩, ⟨.polynomial 82, [10, 44, 50, 17, 32], ⟨457, true, (50743/500000)⟩⟩, ⟨.polynomial 83, [12, 39, 11, 5, 30], ⟨345, true, (8027/62500)⟩⟩, ⟨.polynomial 13, [21, 37, 51, 10, 32], ⟨139, true, (59343/500000)⟩⟩, ⟨.polynomial 67, [44, 17, 0, 26, 16], ⟨149, true, (2613/25000)⟩⟩]
def state77 : List Endpoint := [⟨149, true, (2613/25000)⟩, ⟨139, true, (59343/500000)⟩, ⟨345, true, (8027/62500)⟩, ⟨457, true, (50743/500000)⟩, ⟨357, true, (71937/500000)⟩, ⟨148, true, (34251/250000)⟩, ⟨48, true, (126523/1000000)⟩, ⟨356, true, (85111/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 69, [55, 10, 13, 43, 24], ⟨16, true, (40269/250000)⟩⟩, ⟨.polynomial 72, [19, 22, 42, 29, 1, 49, 33], ⟨147, true, (57539/500000)⟩⟩, ⟨.polynomial 74, [27, 43, 50, 28, 56, 22, 32], ⟨27, true, (42041/200000)⟩⟩, ⟨.polynomial 29, [24, 21, 31, 44, 53, 40, 34], ⟨279, true, (10747/50000)⟩⟩, ⟨.polynomial 30, [6, 22, 16, 45, 49, 41, 35], ⟨379, true, (43959/250000)⟩⟩, ⟨.polynomial 92, [14, 57, 51], ⟨28, true, (56087/200000)⟩⟩, ⟨.polynomial 34, [61, 5, 49], ⟨13, true, (86769/250000)⟩⟩, ⟨.polynomial 39, [58, 56, 14], ⟨235, true, (178111/500000)⟩⟩]
def state78 : List Endpoint := [⟨235, true, (178111/500000)⟩, ⟨13, true, (86769/250000)⟩, ⟨28, true, (56087/200000)⟩, ⟨379, true, (43959/250000)⟩, ⟨279, true, (10747/50000)⟩, ⟨27, true, (42041/200000)⟩, ⟨147, true, (57539/500000)⟩, ⟨16, true, (40269/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨235, true, (178111/500000)⟩, ⟨13, true, (86769/250000)⟩, ⟨28, true, (56087/200000)⟩, ⟨379, true, (43959/250000)⟩, ⟨279, true, (10747/50000)⟩, ⟨27, true, (42041/200000)⟩, ⟨147, true, (57539/500000)⟩, ⟨16, true, (40269/250000)⟩, ⟨457, true, (50743/500000)⟩, ⟨357, true, (71937/500000)⟩, ⟨148, true, (34251/250000)⟩, ⟨48, true, (126523/1000000)⟩, ⟨56, true, (180461/500000)⟩, ⟨35, true, (142251/200000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, false, (16446413041/25000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 21, 23, 37, 43, 44, 45, 46, 47, 48, 49, 51, 52, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 43, [25, 4, 17], ⟨259, true, (20047/50000)⟩⟩, ⟨.polynomial 44, [10, 4, 18], ⟨359, true, (41271/100000)⟩⟩, ⟨.polynomial 93, [10, 8, 22], ⟨145, true, (77391/250000)⟩⟩, ⟨.polynomial 94, [11, 24, 20], ⟨459, true, (143743/500000)⟩⟩, ⟨.polynomial 95, [1], ⟨134, false, (172609/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [21, 30, 35, 10, 18, 5], ⟨357, true, (143877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [21, 28, 13, 37, 17, 29, 16], ⟨468, true, (103959/1000000)⟩⟩]
def state79 : List Endpoint := [⟨468, true, (103959/1000000)⟩, ⟨357, true, (143877/1000000)⟩, ⟨134, false, (172609/250000)⟩, ⟨459, true, (143743/500000)⟩, ⟨145, true, (77391/250000)⟩, ⟨359, true, (41271/100000)⟩, ⟨259, true, (20047/50000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-142251/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-86769/250000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[1]), ((-178111/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-20047/50000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((172609/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-41271/100000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((356257/500000),[]), (1,[3, 12])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-103959/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-143877/1000000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-10747/50000),[])]
def factor15 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-57539/500000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]), (-1,[6]), ((-23343/110000),[])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-56087/200000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-180461/500000),[])]
def factor35 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (142251/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((142251/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (86769/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((86769/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (178111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((178111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (20047/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((20047/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (172609/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((172609/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (41271/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((41271/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (143743/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((143743/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (103959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((103959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨357, true, (143877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((143877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (10747/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((10747/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (57539/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((57539/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (56087/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((56087/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (180461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((180461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((166621/1000000),(437473/1000000)), ((134699/1000000),(106443/250000)), ((314503/500000),(195959/250000)), ((117069/250000),(323913/500000)), ((267111/500000),(195959/250000)), ((601457/1000000),(171409/200000)), ((147201/500000),(135643/250000)), ((169903/1000000),(42151/125000)), ((182659/500000),(659427/1000000)), ((695931/1000000),(107897/125000)), ((891291/1000000),1), ((217599/1000000),(397149/1000000)), ((134699/1000000),(181401/500000)), ((193641/250000),1)]

def box0 : Box := [((30963/250000),(29953/62500)), ((123621/1000000),(518243/1000000)), ((8518/15625),(174889/200000)), ((424473/1000000),(174893/200000)), ((524561/1000000),(174893/200000)), ((106193/200000),(219037/250000)), ((50779/200000),(128941/200000)), ((30963/250000),(457289/1000000)), ((111543/500000),(367167/500000)), ((272879/500000),(220/251)), ((360537/500000),1), ((66877/500000),(31657/55000)), ((123621/1000000),(18941/40000)), ((703597/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(66877/500000)⟩, ⟨1,2,true,(8518/15625)⟩, ⟨2,0,false,(29953/62500)⟩, ⟨3,1,false,(518243/1000000)⟩, ⟨4,4,true,(524561/1000000)⟩, ⟨4,12,false,(18941/40000)⟩, ⟨5,2,false,(174889/200000)⟩, ⟨5,10,true,(360537/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmmmpppmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30963/250000),(29953/62500)), ((123621/1000000),(518243/1000000)), ((8518/15625),(174889/200000)), ((424473/1000000),(666673/1000000)), ((524561/1000000),(174893/200000)), ((106193/200000),(219037/250000)), ((50779/200000),(644677/1000000)), ((123863/1000000),(457289/1000000)), ((111543/500000),(367167/500000)), ((272879/500000),(220/251)), ((360537/500000),1), ((66877/500000),(263669/500000)), ((123621/1000000),(1099/2500)), ((351811/500000),1)]
def cutGroup1 : List Cut := [⟨6,3,false,(823491/1000000)⟩, ⟨7,12,false,(92351/200000)⟩, ⟨8,3,false,(666673/1000000)⟩, ⟨8,12,false,(1099/2500)⟩, ⟨9,13,true,(351811/500000)⟩, ⟨10,7,true,(123863/1000000)⟩, ⟨11,11,false,(263669/500000)⟩, ⟨12,6,false,(644677/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((30963/250000),(29953/62500)), ((123621/1000000),(518243/1000000)), ((8518/15625),(174889/200000)), ((424473/1000000),(666673/1000000)), ((524561/1000000),(174889/200000)), ((106193/200000),(219037/250000)), ((133141/500000),(644677/1000000)), ((123863/1000000),(417251/1000000)), ((332143/1000000),(365293/500000)), ((308203/500000),(220/251)), ((360537/500000),1), ((66877/500000),(263669/500000)), ((123621/1000000),(1099/2500)), ((351811/500000),1)]
def cutGroup2 : List Cut := [⟨13,8,false,(365293/500000)⟩, ⟨14,8,true,(332143/1000000)⟩, ⟨15,6,true,(259193/1000000)⟩, ⟨16,9,true,(568241/1000000)⟩, ⟨17,7,false,(417251/1000000)⟩, ⟨18,6,true,(133141/500000)⟩, ⟨19,9,true,(308203/500000)⟩, ⟨20,4,false,(174889/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((123863/1000000),(29953/62500)), ((125061/1000000),(518243/1000000)), ((8518/15625),(82549/100000)), ((424473/1000000),(666673/1000000)), ((524561/1000000),(82549/100000)), ((106193/200000),(867497/1000000)), ((133141/500000),(613281/1000000)), ((123863/1000000),(417251/1000000)), ((332143/1000000),(365293/500000)), ((308203/500000),(220/251)), ((360537/500000),1), ((66877/500000),(46221/100000)), ((125061/1000000),(1099/2500)), ((351811/500000),1)]
def cutGroup3 : List Cut := [⟨21,0,true,(123863/1000000)⟩, ⟨22,2,false,(82549/100000)⟩, ⟨22,11,false,(46221/100000)⟩, ⟨23,4,false,(82549/100000)⟩, ⟨24,5,false,(867497/1000000)⟩, ⟨25,12,true,(125061/1000000)⟩, ⟨26,1,true,(125061/1000000)⟩, ⟨27,6,false,(613281/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((34111/250000),(29953/62500)), ((127213/1000000),(221003/500000)), ((151531/250000),(82549/100000)), ((106293/250000),(666673/1000000)), ((524561/1000000),(82549/100000)), ((140671/250000),(867497/1000000)), ((133141/500000),(613281/1000000)), ((123863/1000000),(417251/1000000)), ((332143/1000000),(365293/500000)), ((308203/500000),(220/251)), ((360537/500000),1), ((165071/1000000),(46221/100000)), ((125061/1000000),(1099/2500)), ((351811/500000),1)]
def cutGroup4 : List Cut := [⟨28,1,false,(221003/500000)⟩, ⟨28,3,true,(106293/250000)⟩, ⟨29,5,true,(140671/250000)⟩, ⟨30,0,true,(5311/40000)⟩, ⟨31,0,true,(34111/250000)⟩, ⟨32,1,true,(127213/1000000)⟩, ⟨0,11,true,(165071/1000000)⟩, ⟨1,2,true,(151531/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((34111/250000),(447049/1000000)), ((127213/1000000),(221003/500000)), ((151531/250000),(162919/200000)), ((106293/250000),(666673/1000000)), ((528153/1000000),(82549/100000)), ((140671/250000),(867497/1000000)), ((133141/500000),(613281/1000000)), ((123863/1000000),(417251/1000000)), ((332143/1000000),(365293/500000)), ((308203/500000),(220/251)), ((210787/250000),1), ((165071/1000000),(430559/1000000)), ((127213/1000000),(20639/50000)), ((351811/500000),1)]
def cutGroup5 : List Cut := [⟨2,0,false,(447049/1000000)⟩, ⟨33,12,true,(127213/1000000)⟩, ⟨4,4,true,(528153/1000000)⟩, ⟨4,12,false,(8491/20000)⟩, ⟨5,2,false,(162919/200000)⟩, ⟨5,10,true,(210787/250000)⟩, ⟨5,11,false,(430559/1000000)⟩, ⟨7,12,false,(20639/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((34111/250000),(447049/1000000)), ((127213/1000000),(221003/500000)), ((151531/250000),(162919/200000)), ((106293/250000),(331181/500000)), ((528153/1000000),(82549/100000)), ((140671/250000),(13544/15625)), ((53299/200000),(290081/500000)), ((27059/200000),(417251/1000000)), ((342153/1000000),(170067/250000)), ((308203/500000),(220/251)), ((210787/250000),1), ((165071/1000000),(430559/1000000)), ((127213/1000000),(20639/50000)), ((742737/1000000),1)]
def cutGroup6 : List Cut := [⟨8,3,false,(331181/500000)⟩, ⟨9,5,false,(13544/15625)⟩, ⟨9,13,true,(742737/1000000)⟩, ⟨10,7,true,(27059/200000)⟩, ⟨12,6,false,(290081/500000)⟩, ⟨13,8,false,(170067/250000)⟩, ⟨14,8,true,(342153/1000000)⟩, ⟨15,6,true,(53299/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((34111/250000),(447049/1000000)), ((127213/1000000),(221003/500000)), ((151531/250000),(812987/1000000)), ((106293/250000),(331181/500000)), ((528153/1000000),(162919/200000)), ((140671/250000),(13544/15625)), ((28173/100000),(290081/500000)), ((76717/500000),(69931/200000)), ((342153/1000000),(170067/250000)), ((324031/500000),(220/251)), ((210787/250000),1), ((165071/1000000),(53281/125000)), ((127213/1000000),(20639/50000)), ((742737/1000000),1)]
def cutGroup7 : List Cut := [⟨34,7,false,(401671/1000000)⟩, ⟨35,7,true,(76717/500000)⟩, ⟨17,7,false,(69931/200000)⟩, ⟨18,6,true,(28173/100000)⟩, ⟨19,9,true,(324031/500000)⟩, ⟨20,4,false,(162919/200000)⟩, ⟨22,2,false,(812987/1000000)⟩, ⟨22,11,false,(53281/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((166621/1000000),(447049/1000000)), ((127757/1000000),(219187/500000)), ((151531/250000),(812987/1000000)), ((213243/500000),(331181/500000)), ((528153/1000000),(812987/1000000)), ((22949/40000),(864387/1000000)), ((28173/100000),(290081/500000)), ((76717/500000),(69931/200000)), ((342153/1000000),(170067/250000)), ((324031/500000),(220/251)), ((210787/250000),1), ((165071/1000000),(53281/125000)), ((127757/1000000),(20639/50000)), ((742737/1000000),1)]
def cutGroup8 : List Cut := [⟨23,4,false,(812987/1000000)⟩, ⟨24,5,false,(864387/1000000)⟩, ⟨25,12,true,(127757/1000000)⟩, ⟨26,1,true,(127757/1000000)⟩, ⟨28,1,false,(219187/500000)⟩, ⟨28,3,true,(213243/500000)⟩, ⟨29,5,true,(22949/40000)⟩, ⟨31,0,true,(166621/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((166621/1000000),(437473/1000000)), ((66641/500000),(219187/500000)), ((314503/500000),(812987/1000000)), ((213243/500000),(331181/500000)), ((267111/500000),(812987/1000000)), ((118707/200000),(864387/1000000)), ((28173/100000),(290081/500000)), ((76717/500000),(69931/200000)), ((342153/1000000),(170067/250000)), ((324031/500000),(220/251)), ((210787/250000),1), ((217599/1000000),(53281/125000)), ((66641/500000),(412047/1000000)), ((742737/1000000),1)]
def cutGroup9 : List Cut := [⟨32,1,true,(66641/500000)⟩, ⟨0,11,true,(217599/1000000)⟩, ⟨1,2,true,(314503/500000)⟩, ⟨2,0,false,(437473/1000000)⟩, ⟨2,5,true,(118707/200000)⟩, ⟨33,12,true,(66641/500000)⟩, ⟨4,4,true,(267111/500000)⟩, ⟨4,12,false,(412047/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((166621/1000000),(437473/1000000)), ((66641/500000),(219187/500000)), ((314503/500000),(7909/10000)), ((117069/250000),(323913/500000)), ((267111/500000),(812987/1000000)), ((118707/200000),(107897/125000)), ((28173/100000),(290081/500000)), ((76717/500000),(69931/200000)), ((342153/1000000),(170067/250000)), ((324031/500000),(220/251)), ((891291/1000000),1), ((217599/1000000),(82337/200000)), ((66641/500000),(181401/500000)), ((742737/1000000),1)]
def cutGroup10 : List Cut := [⟨5,2,false,(7909/10000)⟩, ⟨5,3,true,(117069/250000)⟩, ⟨5,10,true,(891291/1000000)⟩, ⟨5,11,false,(82337/200000)⟩, ⟨7,12,false,(400277/1000000)⟩, ⟨8,3,false,(323913/500000)⟩, ⟨8,12,false,(181401/500000)⟩, ⟨9,5,false,(107897/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((166621/1000000),(437473/1000000)), ((66641/500000),(219187/500000)), ((314503/500000),(7909/10000)), ((117069/250000),(323913/500000)), ((267111/500000),(812987/1000000)), ((118707/200000),(107897/125000)), ((28173/100000),(135643/250000)), ((169903/1000000),(69931/200000)), ((182659/500000),(659427/1000000)), ((324031/500000),(107897/125000)), ((891291/1000000),1), ((217599/1000000),(82337/200000)), ((66641/500000),(181401/500000)), ((193641/250000),1)]
def cutGroup11 : List Cut := [⟨9,13,true,(193641/250000)⟩, ⟨12,6,false,(135643/250000)⟩, ⟨36,9,false,(107897/125000)⟩, ⟨13,8,false,(83261/125000)⟩, ⟨14,8,true,(174111/500000)⟩, ⟨37,8,false,(659427/1000000)⟩, ⟨38,8,true,(182659/500000)⟩, ⟨35,7,true,(169903/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((166621/1000000),(437473/1000000)), ((66641/500000),(216123/500000)), ((314503/500000),(195959/250000)), ((117069/250000),(323913/500000)), ((267111/500000),(195959/250000)), ((118707/200000),(107897/125000)), ((147201/500000),(135643/250000)), ((169903/1000000),(42151/125000)), ((182659/500000),(659427/1000000)), ((695931/1000000),(107897/125000)), ((891291/1000000),1), ((217599/1000000),(397149/1000000)), ((66641/500000),(181401/500000)), ((193641/250000),1)]
def cutGroup12 : List Cut := [⟨17,7,false,(42151/125000)⟩, ⟨18,1,false,(216123/500000)⟩, ⟨18,6,true,(147201/500000)⟩, ⟨19,9,true,(695931/1000000)⟩, ⟨20,4,false,(7909/10000)⟩, ⟨22,2,false,(195959/250000)⟩, ⟨22,11,false,(397149/1000000)⟩, ⟨23,4,false,(195959/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨24,5,false,(171409/200000)⟩, ⟨25,12,true,(134699/1000000)⟩, ⟨26,1,true,(134699/1000000)⟩, ⟨28,1,false,(106443/250000)⟩, ⟨29,5,true,(601457/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRmmmpppmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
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
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-161194197081/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((8177916469/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-119745552269/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-112745859817/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-24509237231/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((7825122467/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-124127641119/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-58112155413/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((33439103501/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-115586626797/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-47997179617/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-27952621841/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-27083319753/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((49104908349/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-27252152683/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-430892933/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-103729065307/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,9) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((649137/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨459, false, (98473217423/250000000000)⟩, ⟨145, false, (125733765579/250000000000)⟩, ⟨139, false, (265301076731/500000000000)⟩, ⟨359, false, (649137/1000000)⟩, ⟨358, false, (6384958919/15625000000)⟩, ⟨135, false, (195959/250000)⟩, ⟨345, false, (1689052889/3906250000)⟩, ⟨259, false, (649137/1000000)⟩, ⟨125, false, (9158112011/12500000000)⟩, ⟨245, false, (169553491913/250000000000)⟩, ⟨123, false, (111267924033/200000000000)⟩, ⟨235, false, (649137/1000000)⟩, ⟨69, false, (45172602867/100000000000)⟩, ⟨59, false, (540977143923/1000000000000)⟩, ⟨56, false, (128735599491/250000000000)⟩, ⟨15, false, (16911849577/31250000000)⟩, ⟨45, false, (67222826259/100000000000)⟩, ⟨39, false, (356841446943/500000000000)⟩, ⟨38, false, (51513620257/125000000000)⟩, ⟨13, false, (16911849577/31250000000)⟩, ⟨35, false, (195959/250000)⟩, ⟨34, false, (150588813527/250000000000)⟩, ⟨25, false, (36400958267/62500000000)⟩, ⟨24, false, (131758854379/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (51244933979/500000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (63896339027/500000000000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (3566229341/15625000000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1711787021/3125000000)⟩, ⟨349, true, (9114824247/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (6521655549/31250000000)⟩, ⟨134, true, (124266234421/250000000000)⟩, ⟨345, true, (54041/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (58112155413/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (59282959539/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (136188064817/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (130387255447/500000000000)⟩, ⟨45, true, (99411186473/250000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (35636380493/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (98473217423/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((98473217423/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (125733765579/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((125733765579/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (265301076731/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((265301076731/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (649137/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((649137/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (6384958919/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((6384958919/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (195959/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((195959/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1689052889/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1689052889/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (649137/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((649137/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (9158112011/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((9158112011/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (169553491913/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((169553491913/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (111267924033/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((111267924033/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (649137/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((649137/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (45172602867/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((45172602867/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (540977143923/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((540977143923/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (128735599491/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((128735599491/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (16911849577/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((16911849577/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (67222826259/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((67222826259/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (356841446943/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((356841446943/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (51513620257/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((51513620257/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (16911849577/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((16911849577/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (195959/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((195959/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (150588813527/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((150588813527/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (36400958267/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((36400958267/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (131758854379/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((131758854379/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,7) true (51244933979/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 7 false
              [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8])] ((-51244933979/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,7) false (63896339027/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 7 true
              [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8])] ((-63896339027/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (3566229341/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-3566229341/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (1711787021/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-1711787021/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (9114824247/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-9114824247/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (6521655549/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-6521655549/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (124266234421/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-124266234421/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (54041/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-54041/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (58112155413/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-58112155413/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (59282959539/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-59282959539/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (136188064817/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-136188064817/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (130387255447/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-130387255447/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (99411186473/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-99411186473/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (35636380493/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35636380493/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,0,5,6,8⟩
def clause : Clause := [[(1,[35, 368]), (-1,[36, 358]), (-1,[38, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,0,5,7,9⟩
def clause : Clause := [[(-1,[45, 479]), (1,[47, 459]), (-1,[49, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (-1,[127, 479]), (1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,4,1,7⟩
def clause : Clause := [[(-1,[249, 179]), (-1,[129, 479]), (1,[279, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 4 1 6
def clause : Clause := [[(-1,[134, 56]), (1,[146, 35]), (-1,[136, 45]), (-1,[346, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (-1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(1,[47, 359]), (-1,[479, 35]), (-1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 6 0 4 1 7
def clause : Clause := [[(1,[14, 367]), (-1,[147, 36]), (-1,[17, 346]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 4 5 7 9
def clause : Clause := [[(-1,[457, 369]), (-1,[579, 346]), (-1,[479, 356]), (1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (1,[145, 279]), (-1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (1,[367]), (-1,[137]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (7,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := earSupportTerms (0,3,4,7,9) true (114921/62500)
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,0,1,6,7⟩
def clause : Clause := [[(1,[13, 367]), (-1,[36, 137]), (-1,[37, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,0,1,7,9⟩
def clause : Clause := [[(-1,[13, 379]), (-1,[37, 139]), (1,[39, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (-1,[17, 567]), (1,[67, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (-1,[257, 147]), (1,[127, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (-1,[19, 279]), (1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 3 2 5 7 9
def clause : Clause := [[(-1,[257, 39]), (1,[579, 23]), (-1,[279, 35]), (1,[259, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 3 4 5 1 7
def clause : Clause := [[(1,[145, 37]), (-1,[157, 34]), (-1,[147, 35]), (-1,[457, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 3 4 5 7 9
def clause : Clause := [[(-1,[457, 39]), (-1,[579, 34]), (-1,[479, 35]), (1,[459, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 5 0 3 1 9
def clause : Clause := [[(-1,[13, 259]), (-1,[139, 25]), (-1,[19, 235]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(1,[147, 259]), (-1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 3 4 7 9 true (149/250) (57/125) (38/125) (114921/62500) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (149/250) (35636380493/100000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (35636380493/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-35636380493/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (57/125) (6521655549/31250000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,7) true (6521655549/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-6521655549/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,7,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 28], ⟨367, false, (91993/500000)⟩⟩, ⟨.polynomial 1, [21, 66, 61], ⟨356, false, (102959/250000)⟩⟩, ⟨.polynomial 2, [54, 52, 38], ⟨245, true, (207119/500000)⟩⟩, ⟨.polynomial 3, [55, 49, 35], ⟨247, true, (4903/15625)⟩⟩, ⟨.polynomial 4, [53, 52, 34], ⟨125, true, (26153/62500)⟩⟩, ⟨.polynomial 5, [12, 54, 31], ⟨279, false, (463137/1000000)⟩⟩, ⟨.polynomial 6, [6, 37, 32], ⟨457, false, (207893/1000000)⟩⟩, ⟨.polynomial 7, [37, 35, 32], ⟨156, true, (288489/1000000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (288489/1000000)⟩, ⟨457, false, (207893/1000000)⟩, ⟨279, false, (463137/1000000)⟩, ⟨125, true, (26153/62500)⟩, ⟨247, true, (4903/15625)⟩, ⟨245, true, (207119/500000)⟩, ⟨356, false, (102959/250000)⟩, ⟨367, false, (91993/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 69, 74, 71, 28], ⟨14, true, (183819/1000000)⟩⟩, ⟨.polynomial 9, [76, 66, 75, 67, 26], ⟨15, true, (126791/1000000)⟩⟩, ⟨.polynomial 10, [63, 60, 62, 5, 19], ⟨126, true, (66039/500000)⟩⟩, ⟨.polynomial 11, [78, 53, 75, 56, 32], ⟨358, true, (25909/125000)⟩⟩, ⟨.polynomial 12, [80, 51, 77, 56, 31], ⟨346, true, (146659/1000000)⟩⟩, ⟨.polynomial 13, [80, 52, 78, 53, 11], ⟨13, true, (140207/500000)⟩⟩, ⟨.polynomial 13, [81, 53, 79, 54, 33], ⟨356, true, (106697/500000)⟩⟩, ⟨.polynomial 14, [80, 3, 79, 0, 35], ⟨368, true, (25137/250000)⟩⟩]
def state1 : List Endpoint := [⟨368, true, (25137/250000)⟩, ⟨356, true, (106697/500000)⟩, ⟨13, true, (140207/500000)⟩, ⟨346, true, (146659/1000000)⟩, ⟨358, true, (25909/125000)⟩, ⟨126, true, (66039/500000)⟩, ⟨15, true, (126791/1000000)⟩, ⟨14, true, (183819/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [79, 47, 78, 51, 16], ⟨47, true, (31091/200000)⟩⟩, ⟨.polynomial 16, [61, 51, 59, 54, 23], ⟨148, true, (33383/200000)⟩⟩, ⟨.polynomial 17, [81, 67, 77, 15, 11], ⟨25, true, (45399/125000)⟩⟩, ⟨.polynomial 17, [82, 68, 78, 16, 41], ⟨457, true, (129641/1000000)⟩⟩, ⟨.polynomial 18, [87, 48, 79, 5, 34], ⟨357, true, (163877/1000000)⟩⟩, ⟨.polynomial 19, [84, 50, 11, 54, 22], ⟨59, true, (71933/500000)⟩⟩, ⟨.polynomial 20, [85, 50, 81, 58, 15], ⟨56, true, (139993/500000)⟩⟩, ⟨.polynomial 21, [9, 52, 80, 63, 25], ⟨15, true, (72579/500000)⟩⟩]
def state2 : List Endpoint := [⟨15, true, (72579/500000)⟩, ⟨56, true, (139993/500000)⟩, ⟨59, true, (71933/500000)⟩, ⟨357, true, (163877/1000000)⟩, ⟨457, true, (129641/1000000)⟩, ⟨25, true, (45399/125000)⟩, ⟨148, true, (33383/200000)⟩, ⟨47, true, (31091/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [10, 53, 81, 64, 39], ⟨139, true, (142321/1000000)⟩⟩, ⟨.polynomial 22, [21, 49, 73, 56, 19], ⟨147, true, (109687/1000000)⟩⟩, ⟨.polynomial 23, [77, 50, 73, 57, 20], ⟨149, true, (113909/1000000)⟩⟩, ⟨.polynomial 24, [71, 4, 66, 90, 14, 3, 47], ⟨146, true, (25189/100000)⟩⟩, ⟨.polynomial 25, [72, 87, 2, 95, 71, 4, 44], ⟨137, true, (22707/100000)⟩⟩, ⟨.polynomial 26, [9, 86, 55, 20, 60, 5, 29], ⟨17, true, (108281/1000000)⟩⟩, ⟨.polynomial 27, [75, 86, 64, 95, 72, 7, 34], ⟨46, true, (67041/500000)⟩⟩, ⟨.polynomial 28, [60, 14, 4, 90, 64, 1, 32], ⟨79, true, (109877/1000000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (109877/1000000)⟩, ⟨46, true, (67041/500000)⟩, ⟨17, true, (108281/1000000)⟩, ⟨137, true, (22707/100000)⟩, ⟨146, true, (25189/100000)⟩, ⟨149, true, (113909/1000000)⟩, ⟨147, true, (109687/1000000)⟩, ⟨139, true, (142321/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [18, 82, 71, 13, 97, 27, 43], ⟨16, true, (152157/1000000)⟩⟩, ⟨.polynomial 30, [64, 100, 1, 78, 95, 12, 36], ⟨47, true, (4037/20000)⟩⟩, ⟨.polynomial 31, [58, 79, 65, 74, 7, 13, 37], ⟨147, true, (138203/1000000)⟩⟩, ⟨.polynomial 32, [98, 10, 68, 21, 13, 79, 40], ⟨49, true, (263243/1000000)⟩⟩, ⟨.polynomial 33, [33, 75, 86, 80, 88, 76, 46], ⟨456, true, (3811/15625)⟩⟩, ⟨.polynomial 34, [89, 8, 83, 81, 33, 76, 47], ⟨467, true, (2711/15625)⟩⟩, ⟨.polynomial 35, [1, 13, 65, 82, 71, 77, 43], ⟨469, true, (127157/500000)⟩⟩, ⟨.polynomial 36, [19, 14, 65, 83, 70, 79, 39], ⟨137, true, (73383/250000)⟩⟩]
def state4 : List Endpoint := [⟨137, true, (73383/250000)⟩, ⟨469, true, (127157/500000)⟩, ⟨467, true, (2711/15625)⟩, ⟨456, true, (3811/15625)⟩, ⟨49, true, (263243/1000000)⟩, ⟨147, true, (138203/1000000)⟩, ⟨47, true, (4037/20000)⟩, ⟨16, true, (152157/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨137, true, (73383/250000)⟩, ⟨469, true, (127157/500000)⟩, ⟨467, true, (2711/15625)⟩, ⟨456, true, (3811/15625)⟩, ⟨49, true, (263243/1000000)⟩, ⟨147, true, (138203/1000000)⟩, ⟨47, true, (4037/20000)⟩, ⟨16, true, (152157/1000000)⟩, ⟨46, true, (67041/500000)⟩, ⟨17, true, (108281/1000000)⟩, ⟨146, true, (25189/100000)⟩, ⟨149, true, (113909/1000000)⟩, ⟨139, true, (142321/1000000)⟩, ⟨15, true, (72579/500000)⟩, ⟨56, true, (139993/500000)⟩, ⟨357, true, (163877/1000000)⟩, ⟨457, true, (129641/1000000)⟩, ⟨25, true, (45399/125000)⟩, ⟨148, true, (33383/200000)⟩, ⟨368, true, (25137/250000)⟩, ⟨356, true, (106697/500000)⟩, ⟨13, true, (140207/500000)⟩, ⟨346, true, (146659/1000000)⟩, ⟨126, true, (66039/500000)⟩, ⟨156, true, (288489/1000000)⟩, ⟨125, true, (26153/62500)⟩, ⟨245, true, (207119/500000)⟩, ⟨367, false, (91993/500000)⟩, ⟨459, false, (98473217423/250000000000)⟩, ⟨145, false, (125733765579/250000000000)⟩, ⟨135, false, (195959/250000)⟩, ⟨259, false, (649137/1000000)⟩, ⟨125, false, (9158112011/12500000000)⟩, ⟨245, false, (169553491913/250000000000)⟩, ⟨123, false, (111267924033/200000000000)⟩, ⟨69, false, (45172602867/100000000000)⟩, ⟨59, false, (540977143923/1000000000000)⟩, ⟨38, false, (51513620257/125000000000)⟩, ⟨13, false, (16911849577/31250000000)⟩, ⟨35, false, (195959/250000)⟩, ⟨25, false, (36400958267/62500000000)⟩, ⟨24, false, (131758854379/250000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (1711787021/3125000000)⟩, ⟨349, true, (9114824247/25000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (6521655549/31250000000)⟩, ⟨134, true, (124266234421/250000000000)⟩, ⟨345, true, (54041/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (59282959539/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (136188064817/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 32, 35, 37, 39, 40, 41, 45, 47, 48, 49, 50, 52, 53, 58, 59, 60, 62, 63, 64, 66, 68, 69, 70, 71, 73, 78, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 105, 107, 109, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [5, 68, 9, 22, 6, 50, 27], ⟨14, true, (1291/5000)⟩⟩, ⟨.polynomial 38, [17, 50, 44, 23, 48, 21, 29], ⟨367, true, (115619/1000000)⟩⟩, ⟨.polynomial 39, [71, 7, 15, 56, 23, 18, 32], ⟨47, true, (207389/1000000)⟩⟩, ⟨.polynomial 40, [20, 50, 61, 7, 70, 63, 31], ⟨27, true, (6497/25000)⟩⟩, ⟨.polynomial 41, [73, 15, 17, 56, 25, 52, 34], ⟨49, true, (268183/1000000)⟩⟩, ⟨.polynomial 42, [19, 52, 49, 0, 72, 6, 33], ⟨67, true, (18947/100000)⟩⟩, ⟨.polynomial 43, [32, 48, 31, 53, 68, 49, 35], ⟨279, true, (63677/250000)⟩⟩, ⟨.polynomial 44, [63, 49, 58, 54, 62, 50, 36], ⟨379, true, (233177/1000000)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (233177/1000000)⟩, ⟨279, true, (63677/250000)⟩, ⟨67, true, (18947/100000)⟩, ⟨49, true, (268183/1000000)⟩, ⟨27, true, (6497/25000)⟩, ⟨47, true, (207389/1000000)⟩, ⟨367, true, (115619/1000000)⟩, ⟨14, true, (1291/5000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [32, 55, 18, 51, 11, 50, 37], ⟨679, true, (5801/40000)⟩⟩, ⟨.polynomial 46, [79, 17, 70], ⟨24, true, (160041/500000)⟩⟩, ⟨.polynomial 47, [6, 77, 68], ⟨25, true, (11147/25000)⟩⟩, ⟨.polynomial 48, [79, 19, 33], ⟨34, true, (373741/1000000)⟩⟩, ⟨.polynomial 49, [51, 80, 32], ⟨56, false, (238721/500000)⟩⟩, ⟨.polynomial 50, [81, 20, 63], ⟨13, true, (338157/1000000)⟩⟩, ⟨.polynomial 51, [82, 8, 12], ⟨37, true, (398089/1000000)⟩⟩, ⟨.polynomial 52, [83, 80, 34], ⟨38, true, (71637/250000)⟩⟩]
def state6 : List Endpoint := [⟨38, true, (71637/250000)⟩, ⟨37, true, (398089/1000000)⟩, ⟨13, true, (338157/1000000)⟩, ⟨56, false, (238721/500000)⟩, ⟨34, true, (373741/1000000)⟩, ⟨25, true, (11147/25000)⟩, ⟨24, true, (160041/500000)⟩, ⟨679, true, (5801/40000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [13, 83, 32], ⟨45, true, (43003/100000)⟩⟩, ⟨.polynomial 54, [84, 11, 61], ⟨56, true, (37547/100000)⟩⟩, ⟨.polynomial 55, [82, 77, 38], ⟨235, true, (199697/500000)⟩⟩, ⟨.polynomial 56, [80, 76, 21], ⟨247, true, (22469/62500)⟩⟩, ⟨.polynomial 57, [78, 13, 63], ⟨259, true, (110177/250000)⟩⟩, ⟨.polynomial 58, [36, 21, 67], ⟨135, true, (550409/1000000)⟩⟩, ⟨.polynomial 59, [72, 22, 49], ⟨167, true, (101273/500000)⟩⟩, ⟨.polynomial 60, [39, 28, 69], ⟨145, true, (90211/250000)⟩⟩]
def state7 : List Endpoint := [⟨145, true, (90211/250000)⟩, ⟨167, true, (101273/500000)⟩, ⟨135, true, (550409/1000000)⟩, ⟨259, true, (110177/250000)⟩, ⟨247, true, (22469/62500)⟩, ⟨235, true, (199697/500000)⟩, ⟨56, true, (37547/100000)⟩, ⟨45, true, (43003/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [70, 68, 1], ⟨156, true, (194273/500000)⟩⟩, ⟨.polynomial 62, [69, 68, 16], ⟨569, true, (13241/40000)⟩⟩, ⟨.polynomial 63, [5, 66], ⟨59, true, (189803/1000000)⟩⟩, ⟨.polynomial 64, [16, 58], ⟨29, true, (3259/20000)⟩⟩, ⟨.polynomial 65, [20, 55], ⟨679, true, (4781/25000)⟩⟩, ⟨.polynomial 66, [], ⟨23, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [71, 91, 38, 100, 14, 93, 83], ⟨368, true, (127153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,9, false⟩, [71, 89, 98, 27, 3, 62], ⟨279, false, (415809/1000000)⟩⟩]
def state8 : List Endpoint := [⟨279, false, (415809/1000000)⟩, ⟨368, true, (127153/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (4781/25000)⟩, ⟨29, true, (3259/20000)⟩, ⟨59, true, (189803/1000000)⟩, ⟨569, true, (13241/40000)⟩, ⟨156, true, (194273/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨279, false, (415809/1000000)⟩, ⟨368, true, (127153/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (4781/25000)⟩, ⟨29, true, (3259/20000)⟩, ⟨59, true, (189803/1000000)⟩, ⟨569, true, (13241/40000)⟩, ⟨156, true, (194273/500000)⟩, ⟨145, true, (90211/250000)⟩, ⟨135, true, (550409/1000000)⟩, ⟨247, true, (22469/62500)⟩, ⟨235, true, (199697/500000)⟩, ⟨56, true, (37547/100000)⟩, ⟨45, true, (43003/100000)⟩, ⟨37, true, (398089/1000000)⟩, ⟨13, true, (338157/1000000)⟩, ⟨56, false, (238721/500000)⟩, ⟨34, true, (373741/1000000)⟩, ⟨25, true, (11147/25000)⟩, ⟨24, true, (160041/500000)⟩, ⟨379, true, (233177/1000000)⟩, ⟨279, true, (63677/250000)⟩, ⟨67, true, (18947/100000)⟩, ⟨27, true, (6497/25000)⟩, ⟨14, true, (1291/5000)⟩, ⟨147, true, (138203/1000000)⟩, ⟨46, true, (67041/500000)⟩, ⟨139, true, (142321/1000000)⟩, ⟨15, true, (72579/500000)⟩, ⟨148, true, (33383/200000)⟩, ⟨356, true, (106697/500000)⟩, ⟨126, true, (66039/500000)⟩, ⟨459, false, (98473217423/250000000000)⟩, ⟨145, false, (125733765579/250000000000)⟩, ⟨135, false, (195959/250000)⟩, ⟨125, false, (9158112011/12500000000)⟩, ⟨245, false, (169553491913/250000000000)⟩, ⟨123, false, (111267924033/200000000000)⟩, ⟨69, false, (45172602867/100000000000)⟩, ⟨59, false, (540977143923/1000000000000)⟩, ⟨38, false, (51513620257/125000000000)⟩, ⟨13, false, (16911849577/31250000000)⟩, ⟨35, false, (195959/250000)⟩, ⟨25, false, (36400958267/62500000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (124266234421/250000000000)⟩, ⟨345, true, (54041/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 31, 37, 40, 44, 45, 50, 52, 55, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 79, 82, 87, 88, 89, 90, 91, 93, 96, 97, 98, 99, 100, 101, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [43, 51, 57, 23, 59, 11], ⟨357, true, (174593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [43, 31, 13, 59, 16, 29], ⟨16, true, (35841/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,5, true⟩, [44, 32, 14, 60, 44], ⟨356, false, (157683/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [45, 33, 15, 61, 59, 30, 48], ⟨169, true, (933/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [46, 3, 61, 18, 60, 31, 49], ⟨179, true, (98851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,4, false⟩, [46, 52, 3, 63, 22, 53], ⟨346, true, (29929/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [47, 53, 4, 64, 65, 15], ⟨356, true, (213847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [48, 54, 5, 65, 20, 56, 15], ⟨456, true, (277779/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (277779/1000000)⟩, ⟨356, true, (213847/1000000)⟩, ⟨346, true, (29929/200000)⟩, ⟨179, true, (98851/1000000)⟩, ⟨169, true, (933/8000)⟩, ⟨356, false, (157683/500000)⟩, ⟨16, true, (35841/200000)⟩, ⟨357, true, (174593/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,3, true⟩, [48, 9, 63, 66, 48], ⟨36, false, (47989/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 10, 64, 67, 33, 57, 38], ⟨146, true, (16849/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [26, 54, 32, 67, 52, 1], ⟨37, false, (515863/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,9, false⟩, [27, 55, 33, 68, 50, 49], ⟨79, false, (418217/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [28, 56, 34, 69, 29, 61, 6], ⟨347, true, (219693/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [29, 57, 35, 70, 72, 6], ⟨357, true, (176837/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [30, 58, 36, 71, 29, 48, 61], ⟨137, false, (49311/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,6, false⟩, [31, 59, 37, 72, 73, 12], ⟨367, false, (21799/125000)⟩⟩]
def state10 : List Endpoint := [⟨367, false, (21799/125000)⟩, ⟨137, false, (49311/125000)⟩, ⟨357, true, (176837/1000000)⟩, ⟨347, true, (219693/1000000)⟩, ⟨79, false, (418217/1000000)⟩, ⟨37, false, (515863/1000000)⟩, ⟨146, true, (16849/62500)⟩, ⟨36, false, (47989/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [32, 60, 38, 73, 29, 8], ⟨457, true, (8617/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,1, false⟩, [33, 61, 39, 74, 41, 50, 7], ⟨147, false, (102099/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,1, false⟩, [34, 62, 40, 75, 46, 25], ⟨157, true, (103959/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [35, 63, 41, 76, 24, 25], ⟨579, true, (101451/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [57, 67, 51, 74, 30, 7, 45], ⟨467, true, (97271/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [57, 13, 73, 74, 56, 54], ⟨156, false, (300343/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 3, 47, 5, 48, 34, 20], ⟨67, true, (212783/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [56, 4, 48, 6, 17, 16, 70], ⟨367, true, (34479/250000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (34479/250000)⟩, ⟨67, true, (212783/1000000)⟩, ⟨156, false, (300343/500000)⟩, ⟨467, true, (97271/500000)⟩, ⟨579, true, (101451/1000000)⟩, ⟨157, true, (103959/1000000)⟩, ⟨147, false, (102099/500000)⟩, ⟨457, true, (8617/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨367, true, (34479/250000)⟩, ⟨67, true, (212783/1000000)⟩, ⟨156, false, (300343/500000)⟩, ⟨467, true, (97271/500000)⟩, ⟨579, true, (101451/1000000)⟩, ⟨157, true, (103959/1000000)⟩, ⟨147, false, (102099/500000)⟩, ⟨457, true, (8617/62500)⟩, ⟨367, false, (21799/125000)⟩, ⟨137, false, (49311/125000)⟩, ⟨357, true, (176837/1000000)⟩, ⟨79, false, (418217/1000000)⟩, ⟨37, false, (515863/1000000)⟩, ⟨146, true, (16849/62500)⟩, ⟨456, true, (277779/1000000)⟩, ⟨356, true, (213847/1000000)⟩, ⟨346, true, (29929/200000)⟩, ⟨179, true, (98851/1000000)⟩, ⟨169, true, (933/8000)⟩, ⟨279, false, (415809/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (4781/25000)⟩, ⟨29, true, (3259/20000)⟩, ⟨156, true, (194273/500000)⟩, ⟨135, true, (550409/1000000)⟩, ⟨25, true, (11147/25000)⟩, ⟨24, true, (160041/500000)⟩, ⟨379, true, (233177/1000000)⟩, ⟨279, true, (63677/250000)⟩, ⟨147, true, (138203/1000000)⟩, ⟨46, true, (67041/500000)⟩, ⟨139, true, (142321/1000000)⟩, ⟨459, false, (98473217423/250000000000)⟩, ⟨145, false, (125733765579/250000000000)⟩, ⟨125, false, (9158112011/12500000000)⟩, ⟨35, false, (195959/250000)⟩, ⟨25, false, (36400958267/62500000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨134, true, (124266234421/250000000000)⟩, ⟨345, true, (54041/250000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 24, 26, 27, 28, 31, 33, 42, 43, 44, 45, 49, 50, 51, 56, 57, 59, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,2, false⟩, [32, 4, 39, 7, 26, 25, 22], ⟨27, true, (135111/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [33, 5, 40, 8, 42, 25, 32], ⟨137, true, (8251/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,5, true⟩, [34, 6, 41, 9, 34], ⟨457, false, (99721/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [35, 7, 42, 10, 36, 41], ⟨157, false, (175599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,9, true⟩, [36, 8, 43, 11, 36], ⟨579, false, (163021/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [37, 9, 44, 12, 18, 28, 23], ⟨167, true, (110111/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 0, 43, 11, 48, 47, 22], ⟨347, true, (11391/50000)⟩⟩, ⟨.polynomial 67, [19, 18], ⟨39, false, (667739/1000000)⟩⟩]
def state12 : List Endpoint := [⟨39, false, (667739/1000000)⟩, ⟨347, true, (11391/50000)⟩, ⟨167, true, (110111/500000)⟩, ⟨579, false, (163021/1000000)⟩, ⟨157, false, (175599/1000000)⟩, ⟨457, false, (99721/500000)⟩, ⟨137, true, (8251/25000)⟩, ⟨27, true, (135111/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [8, 45], ⟨35, true, (368883/500000)⟩⟩, ⟨.polynomial 68, [8, 58, 53], ⟨25, true, (228111/500000)⟩⟩, ⟨.polynomial 69, [60, 40, 26], ⟨34, true, (376727/1000000)⟩⟩, ⟨.polynomial 70, [46, 60, 21], ⟨37, false, (513999/1000000)⟩⟩, ⟨.polynomial 71, [62, 13, 12], ⟨37, true, (443699/1000000)⟩⟩, ⟨.polynomial 71, [1, 63, 13], ⟨67, false, (283083/1000000)⟩⟩, ⟨.polynomial 72, [61, 59, 29], ⟨235, true, (399847/1000000)⟩⟩, ⟨.polynomial 2, [61, 60, 29], ⟨245, true, (463779/1000000)⟩⟩]
def state13 : List Endpoint := [⟨245, true, (463779/1000000)⟩, ⟨235, true, (399847/1000000)⟩, ⟨67, false, (283083/1000000)⟩, ⟨37, true, (443699/1000000)⟩, ⟨37, false, (513999/1000000)⟩, ⟨34, true, (376727/1000000)⟩, ⟨25, true, (228111/500000)⟩, ⟨35, true, (368883/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 3, [62, 59, 19], ⟨247, true, (190271/500000)⟩⟩, ⟨.polynomial 5, [61, 45, 21], ⟨259, true, (449159/1000000)⟩⟩, ⟨.polynomial 73, [28, 16, 23], ⟨135, true, (152709/250000)⟩⟩, ⟨.polynomial 74, [69, 17, 6, 59, 27], ⟨13, true, (20631/50000)⟩⟩, ⟨.polynomial 75, [12, 29, 0, 47, 7], ⟨139, false, (94209/250000)⟩⟩, ⟨.polynomial 76, [12, 65, 70, 6, 57], ⟨357, true, (181653/1000000)⟩⟩, ⟨.polynomial 77, [57, 18, 71, 3, 0], ⟨15, false, (444987/1000000)⟩⟩, ⟨.polynomial 21, [3, 61, 71, 4, 0], ⟨139, true, (213897/1000000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (213897/1000000)⟩, ⟨15, false, (444987/1000000)⟩, ⟨357, true, (181653/1000000)⟩, ⟨139, false, (94209/250000)⟩, ⟨13, true, (20631/50000)⟩, ⟨135, true, (152709/250000)⟩, ⟨259, true, (449159/1000000)⟩, ⟨247, true, (190271/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨139, true, (213897/1000000)⟩, ⟨139, false, (94209/250000)⟩, ⟨13, true, (20631/50000)⟩, ⟨259, true, (449159/1000000)⟩, ⟨247, true, (190271/500000)⟩, ⟨245, true, (463779/1000000)⟩, ⟨235, true, (399847/1000000)⟩, ⟨67, false, (283083/1000000)⟩, ⟨37, true, (443699/1000000)⟩, ⟨37, false, (513999/1000000)⟩, ⟨34, true, (376727/1000000)⟩, ⟨25, true, (228111/500000)⟩, ⟨35, true, (368883/500000)⟩, ⟨347, true, (11391/50000)⟩, ⟨167, true, (110111/500000)⟩, ⟨579, false, (163021/1000000)⟩, ⟨457, false, (99721/500000)⟩, ⟨137, true, (8251/25000)⟩, ⟨367, true, (34479/250000)⟩, ⟨147, false, (102099/500000)⟩, ⟨137, false, (49311/125000)⟩, ⟨179, true, (98851/1000000)⟩, ⟨279, false, (415809/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨679, true, (4781/25000)⟩, ⟨29, true, (3259/20000)⟩, ⟨147, true, (138203/1000000)⟩, ⟨459, false, (98473217423/250000000000)⟩, ⟨145, false, (125733765579/250000000000)⟩, ⟨125, false, (9158112011/12500000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨134, true, (124266234421/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 30, 33, 41, 43, 44, 45, 46, 53, 56, 57, 58, 61, 62, 63, 65, 68, 72, 73, 75] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 78, [2, 21, 35, 17, 1], ⟨17, true, (23711/125000)⟩⟩, ⟨.polynomial 79, [34, 22, 1, 27, 21], ⟨149, true, (19949/100000)⟩⟩, ⟨.polynomial 80, [10, 32, 38, 20, 9], ⟨357, true, (7643/40000)⟩⟩, ⟨.polynomial 81, [39, 17, 2, 33, 10], ⟨157, true, (26933/200000)⟩⟩, ⟨.polynomial 82, [11, 19, 40, 28, 34], ⟨79, false, (304981/1000000)⟩⟩, ⟨.polynomial 83, [9, 1, 39, 31, 21], ⟨127, true, (321389/1000000)⟩⟩, ⟨.polynomial 22, [10, 27, 0, 38, 25], ⟨279, true, (330591/1000000)⟩⟩, ⟨.polynomial 22, [11, 28, 1, 39, 29], ⟨147, true, (40587/250000)⟩⟩]
def state15 : List Endpoint := [⟨147, true, (40587/250000)⟩, ⟨279, true, (330591/1000000)⟩, ⟨127, true, (321389/1000000)⟩, ⟨79, false, (304981/1000000)⟩, ⟨157, true, (26933/200000)⟩, ⟨357, true, (7643/40000)⟩, ⟨149, true, (19949/100000)⟩, ⟨17, true, (23711/125000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [21, 4, 5, 0, 28], ⟨457, true, (31281/200000)⟩⟩, ⟨.polynomial 85, [0, 30, 41, 5, 28], ⟨579, true, (68523/500000)⟩⟩, ⟨.polynomial 86, [35, 31, 45, 3, 5], ⟨129, true, (1229/8000)⟩⟩, ⟨.polynomial 87, [42, 48, 0, 23, 14, 13, 40], ⟨39, true, (52433/125000)⟩⟩, ⟨.polynomial 88, [46, 0, 5, 24, 27, 35, 21], ⟨259, true, (235717/500000)⟩⟩, ⟨.polynomial 89, [41, 22, 9, 23, 4, 15, 25], ⟨147, false, (38831/200000)⟩⟩, ⟨.polynomial 90, [41, 23, 4, 24, 46, 26, 5], ⟨39, false, (525683/1000000)⟩⟩, ⟨.polynomial 91, [0, 44, 15, 26, 50, 21, 17], ⟨259, false, (9481/15625)⟩⟩]
def state16 : List Endpoint := [⟨259, false, (9481/15625)⟩, ⟨39, false, (525683/1000000)⟩, ⟨147, false, (38831/200000)⟩, ⟨259, true, (235717/500000)⟩, ⟨39, true, (52433/125000)⟩, ⟨129, true, (1229/8000)⟩, ⟨579, true, (68523/500000)⟩, ⟨457, true, (31281/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨259, false, (9481/15625)⟩, ⟨39, false, (525683/1000000)⟩, ⟨147, false, (38831/200000)⟩, ⟨259, true, (235717/500000)⟩, ⟨149, true, (19949/100000)⟩, ⟨139, true, (213897/1000000)⟩, ⟨13, true, (20631/50000)⟩, ⟨245, true, (463779/1000000)⟩, ⟨235, true, (399847/1000000)⟩, ⟨25, true, (228111/500000)⟩, ⟨179, true, (98851/1000000)⟩, ⟨479, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 14, 16, 18, 21, 22, 27, 37, 48, 50, 51] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 91, [6, 3, 5, 9, 13, 8, 1], ⟨125, true, (62641/100000)⟩⟩, ⟨.polynomial 92, [11, 8, 12, 0, 5, 13, 1], ⟨147, true, (202137/1000000)⟩⟩]
def state17 : List Endpoint := [⟨147, true, (202137/1000000)⟩, ⟨125, true, (62641/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  exact false_of_endpoints (index := areaIndex (4,1,7))
    (l := 0) (u := 4) (low := (202137/1000000)) (high := (38831/200000))
    hstate17 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmmmpppmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hACP hAPR hBEP hBFP hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Rmmmpppmpp
