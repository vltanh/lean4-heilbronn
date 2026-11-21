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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSBoundsRpmppmmmp

/-! The scalar contradiction of the BC/FS route BoundsRpmppmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmmpm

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

def facts : List SFact := [Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-239498424223/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-74097572673/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((13736634737313/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-78433091/787512500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-176434134441/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-151167829831/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5680016613/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-264999379167/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-14139572433/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨356, false, (21605027/50200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨346, false, (1051548539/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨126, false, (1051548539/2520040000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨16, false, (20936853/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨37, false, (8150874617/12600200000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (465368211/4000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (176434134441/1000000000000)⟩, ⟨126, true, (175651326449/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (10105197671/100000000000)⟩, ⟨235, true, (233371/500000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (1999599148437/10040000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (24662218653/200000000000)⟩, ⟨58, true, (553438527201/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,6) false (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 1 6 false
              [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (2903323287/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2903323287/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,7,8) true (465368211/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-465368211/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 1 6 false
              [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (167277581/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-167277581/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (52594678093/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-52594678093/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (176434134441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-176434134441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (553438527201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-553438527201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,6) false (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 5 6 true
              [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (704309296729/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-704309296729/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppmmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,8⟩
def clause : Clause := [[(-1,[134, 368]), (1,[346, 138]), (-1,[348, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(-1,[136, 248]), (1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (1,[46, 123]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 4 1 7
def clause : Clause := [[(-1,[14, 379]), (-1,[147, 39]), (1,[17, 349]), (-1,[47, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 8 0 2 3 5
def clause : Clause := [[(-1,[23, 568]), (-1,[235, 68]), (1,[35, 268]), (-1,[25, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(-1,[26, 138]), (1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(-1,[147, 59]), (-1,[179, 45]), (1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [77, 68, 46], ⟨13, true, (309311/1000000)⟩⟩, ⟨.polynomial 1, [78, 65, 44], ⟨39, true, (385163/1000000)⟩⟩, ⟨.polynomial 2, [70, 67, 30], ⟨18, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [64, 60, 53], ⟨234, true, (369703/1000000)⟩⟩, ⟨.polynomial 4, [65, 60, 50], ⟨123, true, (369703/1000000)⟩⟩, ⟨.polynomial 5, [41, 39, 32], ⟨148, true, (151171/500000)⟩⟩, ⟨.polynomial 6, [84, 71, 81, 77, 23], ⟨36, true, (50653/500000)⟩⟩, ⟨.polynomial 7, [85, 55, 82, 59, 31], ⟨358, true, (48377/500000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨148, true, (151171/500000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨234, true, (369703/1000000)⟩, ⟨18, true, (309311/1000000)⟩, ⟨39, true, (385163/1000000)⟩, ⟨13, true, (309311/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 52, 56, 54, 15], ⟨138, true, (167159/1000000)⟩⟩, ⟨.polynomial 9, [8, 39, 76, 56, 27], ⟨139, true, (27499/200000)⟩⟩, ⟨.polynomial 10, [56, 79, 54, 82, 1, 81, 33], ⟨168, true, (129337/1000000)⟩⟩, ⟨.polynomial 11, [37, 89, 53, 83, 1, 81, 27], ⟨137, true, (78967/500000)⟩⟩, ⟨.polynomial 12, [48, 81, 39, 86, 6, 82, 30], ⟨478, true, (73311/500000)⟩⟩, ⟨.polynomial 13, [71, 78, 50, 92, 70, 10, 22], ⟨48, true, (60349/200000)⟩⟩, ⟨.polynomial 14, [61, 79, 46, 89, 60, 83, 28], ⟨356, true, (1633/8000)⟩⟩, ⟨.polynomial 14, [62, 80, 47, 90, 61, 84, 19], ⟨18, true, (71427/200000)⟩⟩]
def state1 : List Endpoint := [⟨18, true, (71427/200000)⟩, ⟨356, true, (1633/8000)⟩, ⟨48, true, (60349/200000)⟩, ⟨478, true, (73311/500000)⟩, ⟨137, true, (78967/500000)⟩, ⟨168, true, (129337/1000000)⟩, ⟨139, true, (27499/200000)⟩, ⟨138, true, (167159/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [5, 100, 81, 74, 0, 73, 26], ⟨16, true, (9001/50000)⟩⟩, ⟨.polynomial 15, [6, 101, 82, 75, 1, 74, 32], ⟨248, true, (284873/1000000)⟩⟩, ⟨.polynomial 16, [64, 0, 62, 76, 9, 75, 31], ⟨168, true, (156277/1000000)⟩⟩, ⟨.polynomial 17, [103, 65, 76, 18, 100, 70, 31], ⟨46, true, (81427/500000)⟩⟩, ⟨.polynomial 18, [94, 8, 60, 19, 90, 71, 25], ⟨47, true, (135821/1000000)⟩⟩, ⟨.polynomial 19, [1, 12, 86, 72, 7, 67, 43], ⟨468, true, (88173/500000)⟩⟩, ⟨.polynomial 20, [93, 13, 87, 69, 91, 68, 44], ⟨568, true, (5659/25000)⟩⟩, ⟨.polynomial 21, [96, 65, 59, 21, 2, 13, 29], ⟨17, true, (20081/200000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (20081/200000)⟩, ⟨568, true, (5659/25000)⟩, ⟨468, true, (88173/500000)⟩, ⟨47, true, (135821/1000000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨248, true, (284873/1000000)⟩, ⟨16, true, (9001/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [107, 60, 94, 82, 104, 65, 44], ⟨257, true, (7487/62500)⟩⟩, ⟨.polynomial 23, [103, 61, 95, 76, 101, 66, 45], ⟨357, true, (26737/125000)⟩⟩, ⟨.polynomial 24, [96, 20, 89, 67, 95, 62, 46], ⟨578, true, (151457/1000000)⟩⟩, ⟨.polynomial 25, [112, 4, 89, 92, 110, 71, 50], ⟨268, true, (93637/1000000)⟩⟩, ⟨.polynomial 26, [24, 54, 86, 70, 23, 61, 36], ⟨279, true, (74083/500000)⟩⟩, ⟨.polynomial 27, [22, 12, 75], ⟨13, true, (187163/500000)⟩⟩, ⟨.polynomial 28, [23, 96, 75], ⟨37, true, (143653/500000)⟩⟩, ⟨.polynomial 29, [10, 7, 67], ⟨14, true, (164613/500000)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (164613/500000)⟩, ⟨37, true, (143653/500000)⟩, ⟨13, true, (187163/500000)⟩, ⟨279, true, (74083/500000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨578, true, (151457/1000000)⟩, ⟨357, true, (26737/125000)⟩, ⟨257, true, (7487/62500)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [12, 97, 10], ⟨48, true, (2161/5000)⟩⟩, ⟨.polynomial 31, [103, 9, 64], ⟨15, true, (57281/200000)⟩⟩, ⟨.polynomial 32, [91, 6, 12], ⟨248, true, (362983/1000000)⟩⟩, ⟨.polynomial 33, [88, 7, 60], ⟨278, true, (279637/1000000)⟩⟩, ⟨.polynomial 34, [10, 78, 65], ⟨359, true, (49987/125000)⟩⟩, ⟨.polynomial 35, [73, 24, 64], ⟨148, true, (166311/500000)⟩⟩, ⟨.polynomial 36, [8, 59], ⟨17, true, (17203/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 24, 110, 32, 106, 29, 69], ⟨169, true, (25979/250000)⟩⟩]
def state4 : List Endpoint := [⟨169, true, (25979/250000)⟩, ⟨17, true, (17203/125000)⟩, ⟨148, true, (166311/500000)⟩, ⟨359, true, (49987/125000)⟩, ⟨278, true, (279637/1000000)⟩, ⟨248, true, (362983/1000000)⟩, ⟨15, true, (57281/200000)⟩, ⟨48, true, (2161/5000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨169, true, (25979/250000)⟩, ⟨17, true, (17203/125000)⟩, ⟨148, true, (166311/500000)⟩, ⟨359, true, (49987/125000)⟩, ⟨278, true, (279637/1000000)⟩, ⟨248, true, (362983/1000000)⟩, ⟨15, true, (57281/200000)⟩, ⟨48, true, (2161/5000)⟩, ⟨14, true, (164613/500000)⟩, ⟨37, true, (143653/500000)⟩, ⟨13, true, (187163/500000)⟩, ⟨279, true, (74083/500000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨578, true, (151457/1000000)⟩, ⟨357, true, (26737/125000)⟩, ⟨257, true, (7487/62500)⟩, ⟨568, true, (5659/25000)⟩, ⟨47, true, (135821/1000000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨16, true, (9001/50000)⟩, ⟨356, true, (1633/8000)⟩, ⟨137, true, (78967/500000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨358, true, (48377/500000)⟩, ⟨36, true, (50653/500000)⟩, ⟨123, true, (369703/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (332739/1000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨346, true, (175651326449/1000000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (176434134441/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (233371/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (8467503/39375625)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 25, 28, 31, 32, 33, 35, 40, 41, 42, 43, 45, 46, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 97, 98, 99, 100, 102, 105, 107, 110, 111, 114, 115, 118, 119, 120, 121, 122, 123, 124, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [44, 62, 20, 25, 80, 68, 59], ⟨456, true, (16517/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [42, 51, 2, 79, 89, 74, 73], ⟨247, true, (32157/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [43, 52, 3, 80, 83, 26, 25], ⟨378, true, (6769/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 53, 4, 81, 21, 2, 58], ⟨467, true, (164731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [45, 54, 5, 82, 11, 61, 6], ⟨478, true, (87281/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 21, 81, 84, 94, 80, 79], ⟨236, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [43, 72, 77, 0, 93, 88, 86], ⟨56, true, (259199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [44, 73, 78, 1, 93, 17, 15], ⟨16, true, (90061/500000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (90061/500000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨478, true, (87281/500000)⟩, ⟨467, true, (164731/1000000)⟩, ⟨378, true, (6769/62500)⟩, ⟨247, true, (32157/125000)⟩, ⟨456, true, (16517/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [45, 74, 79, 2, 92, 17, 25], ⟨67, true, (64493/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [46, 75, 80, 3, 35, 81], ⟨126, true, (23019/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 76, 81, 4, 25, 24, 68], ⟨567, true, (58583/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [47, 73, 1, 5, 84, 79, 70], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,8, true⟩, [48, 74, 2, 6, 17, 76, 14], ⟨468, true, (89603/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [49, 75, 3, 7, 17, 10, 61], ⟨678, true, (123569/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 76, 4, 8, 25, 74, 61], ⟨679, true, (100773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [50, 69, 85, 13, 89, 79, 38], ⟨378, true, (57383/500000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (57383/500000)⟩, ⟨679, true, (100773/1000000)⟩, ⟨678, true, (123569/1000000)⟩, ⟨468, true, (89603/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨567, true, (58583/500000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (64493/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 70, 38, 81, 19, 72, 65], ⟨579, true, (125563/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 0, 77, 31, 27, 23, 94], ⟨17, true, (163799/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [48, 1, 78, 32, 80, 69, 18], ⟨167, true, (130513/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [48, 4, 71, 15, 91, 9, 88], ⟨127, true, (193967/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [48, 1, 9, 70, 107, 106, 105], ⟨27, true, (1757/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [48, 69, 34, 71, 42, 83, 82], ⟨367, true, (105749/1000000)⟩⟩, ⟨.polynomial 0, [47, 14, 84], ⟨13, true, (93607/250000)⟩⟩, ⟨.polynomial 37, [48, 14, 1], ⟨37, true, (336041/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (336041/1000000)⟩, ⟨13, true, (93607/250000)⟩, ⟨367, true, (105749/1000000)⟩, ⟨27, true, (1757/15625)⟩, ⟨127, true, (193967/1000000)⟩, ⟨167, true, (130513/1000000)⟩, ⟨17, true, (163799/1000000)⟩, ⟨579, true, (125563/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, true, (336041/1000000)⟩, ⟨13, true, (93607/250000)⟩, ⟨367, true, (105749/1000000)⟩, ⟨27, true, (1757/15625)⟩, ⟨127, true, (193967/1000000)⟩, ⟨167, true, (130513/1000000)⟩, ⟨17, true, (163799/1000000)⟩, ⟨579, true, (125563/1000000)⟩, ⟨378, true, (57383/500000)⟩, ⟨678, true, (123569/1000000)⟩, ⟨468, true, (89603/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨126, true, (23019/125000)⟩, ⟨67, true, (64493/500000)⟩, ⟨16, true, (90061/500000)⟩, ⟨56, true, (259199/1000000)⟩, ⟨236, true, (26531/200000)⟩, ⟨478, true, (87281/500000)⟩, ⟨467, true, (164731/1000000)⟩, ⟨268, true, (93637/1000000)⟩, ⟨568, true, (5659/25000)⟩, ⟨46, true, (81427/500000)⟩, ⟨168, true, (156277/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 36, 40, 42, 43, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 109, 110, 111, 112, 113] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [21, 68, 10], ⟨48, true, (21753/50000)⟩⟩, ⟨.polynomial 39, [71, 7, 48], ⟨15, true, (349799/1000000)⟩⟩, ⟨.polynomial 40, [17, 70, 22], ⟨58, true, (578559/1000000)⟩⟩, ⟨.polynomial 2, [17, 71, 25], ⟨18, true, (429399/1000000)⟩⟩, ⟨.polynomial 41, [17, 72, 13], ⟨78, true, (69111/200000)⟩⟩, ⟨.polynomial 4, [21, 17, 63], ⟨123, true, (409807/1000000)⟩⟩, ⟨.polynomial 42, [70, 25, 16], ⟨248, true, (365843/1000000)⟩⟩, ⟨.polynomial 43, [58, 25, 12], ⟨146, true, (97061/250000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (97061/250000)⟩, ⟨248, true, (365843/1000000)⟩, ⟨123, true, (409807/1000000)⟩, ⟨78, true, (69111/200000)⟩, ⟨18, true, (429399/1000000)⟩, ⟨58, true, (578559/1000000)⟩, ⟨15, true, (349799/1000000)⟩, ⟨48, true, (21753/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [59, 25, 53], ⟨148, true, (180281/500000)⟩⟩, ⟨.polynomial 6, [82, 77, 81, 24, 46], ⟨36, true, (106763/1000000)⟩⟩, ⟨.polynomial 9, [11, 56, 79, 69, 48], ⟨139, true, (14667/100000)⟩⟩, ⟨.polynomial 11, [55, 84, 67, 9, 0, 81, 47], ⟨137, true, (169203/1000000)⟩⟩, ⟨.polynomial 44, [74, 80, 4, 84, 70, 11, 47], ⟨346, true, (19073/100000)⟩⟩, ⟨.polynomial 14, [72, 81, 61, 85, 71, 10, 48], ⟨356, true, (207227/1000000)⟩⟩, ⟨.polynomial 15, [36, 92, 82, 79, 10, 78, 45], ⟨16, true, (98967/500000)⟩⟩, ⟨.polynomial 16, [73, 8, 72, 80, 38, 79, 49], ⟨168, true, (83843/500000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (83843/500000)⟩, ⟨16, true, (98967/500000)⟩, ⟨356, true, (207227/1000000)⟩, ⟨346, true, (19073/100000)⟩, ⟨137, true, (169203/1000000)⟩, ⟨139, true, (14667/100000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨148, true, (180281/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [94, 74, 80, 17, 91, 78, 49], ⟨46, true, (17203/100000)⟩⟩, ⟨.polynomial 45, [92, 40, 85, 11, 91, 75, 58], ⟨268, true, (24141/250000)⟩⟩, ⟨.polynomial 18, [89, 6, 72, 19, 88, 80, 46], ⟨47, true, (72553/500000)⟩⟩, ⟨.polynomial 19, [2, 42, 87, 81, 18, 77, 60], ⟨468, true, (12341/62500)⟩⟩, ⟨.polynomial 20, [35, 43, 88, 79, 17, 78, 61], ⟨568, true, (241083/1000000)⟩⟩, ⟨.polynomial 23, [94, 72, 91, 83, 21, 76, 61], ⟨357, true, (55813/250000)⟩⟩, ⟨.polynomial 24, [92, 13, 17, 77, 19, 73, 62], ⟨578, true, (172667/1000000)⟩⟩, ⟨.polynomial 46, [96, 67, 21, 79, 24, 30, 51], ⟨79, true, (41371/250000)⟩⟩]
def state10 : List Endpoint := [⟨79, true, (41371/250000)⟩, ⟨578, true, (172667/1000000)⟩, ⟨357, true, (55813/250000)⟩, ⟨568, true, (241083/1000000)⟩, ⟨468, true, (12341/62500)⟩, ⟨47, true, (72553/500000)⟩, ⟨268, true, (24141/250000)⟩, ⟨46, true, (17203/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [14, 9, 82], ⟨13, true, (397697/1000000)⟩⟩, ⟨.polynomial 28, [15, 38, 27], ⟨37, true, (170749/500000)⟩⟩, ⟨.polynomial 29, [7, 32, 77], ⟨14, true, (80381/200000)⟩⟩, ⟨.polynomial 30, [10, 95, 7], ⟨48, true, (231243/500000)⟩⟩, ⟨.polynomial 47, [44, 92, 15], ⟨234, true, (83277/200000)⟩⟩, ⟨.polynomial 32, [93, 11, 9], ⟨248, true, (19351/50000)⟩⟩, ⟨.polynomial 34, [8, 86, 37], ⟨359, true, (88363/200000)⟩⟩, ⟨.polynomial 48, [2], ⟨123, true, (83277/200000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (83277/200000)⟩, ⟨359, true, (88363/200000)⟩, ⟨248, true, (19351/50000)⟩, ⟨234, true, (83277/200000)⟩, ⟨48, true, (231243/500000)⟩, ⟨14, true, (80381/200000)⟩, ⟨37, true, (170749/500000)⟩, ⟨13, true, (397697/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 19, 15, 22, 102, 10, 86], ⟨567, true, (24097/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 19, 48, 23, 102, 22, 79], ⟨169, true, (108871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 92, 19, 24, 29, 42, 79], ⟨678, true, (27023/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [76, 93, 20, 25, 11, 91, 79], ⟨679, true, (103213/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [75, 16, 104, 19, 115, 7, 103], ⟨236, true, (6647/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 84, 43, 107, 115, 103, 102], ⟨247, true, (25763/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [76, 85, 44, 108, 21, 49, 30], ⟨467, true, (17527/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [77, 86, 45, 109, 11, 92, 30], ⟨478, true, (182767/1000000)⟩⟩]
def state12 : List Endpoint := [⟨478, true, (182767/1000000)⟩, ⟨467, true, (17527/100000)⟩, ⟨247, true, (25763/100000)⟩, ⟨236, true, (6647/50000)⟩, ⟨679, true, (103213/1000000)⟩, ⟨678, true, (27023/200000)⟩, ⟨169, true, (108871/1000000)⟩, ⟨567, true, (24097/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨478, true, (182767/1000000)⟩, ⟨467, true, (17527/100000)⟩, ⟨247, true, (25763/100000)⟩, ⟨236, true, (6647/50000)⟩, ⟨679, true, (103213/1000000)⟩, ⟨678, true, (27023/200000)⟩, ⟨169, true, (108871/1000000)⟩, ⟨567, true, (24097/200000)⟩, ⟨123, true, (83277/200000)⟩, ⟨359, true, (88363/200000)⟩, ⟨248, true, (19351/50000)⟩, ⟨48, true, (231243/500000)⟩, ⟨14, true, (80381/200000)⟩, ⟨37, true, (170749/500000)⟩, ⟨13, true, (397697/1000000)⟩, ⟨79, true, (41371/250000)⟩, ⟨578, true, (172667/1000000)⟩, ⟨357, true, (55813/250000)⟩, ⟨568, true, (241083/1000000)⟩, ⟨47, true, (72553/500000)⟩, ⟨168, true, (83843/500000)⟩, ⟨356, true, (207227/1000000)⟩, ⟨346, true, (19073/100000)⟩, ⟨137, true, (169203/1000000)⟩, ⟨36, true, (106763/1000000)⟩, ⟨146, true, (97061/250000)⟩, ⟨15, true, (349799/1000000)⟩, ⟨27, true, (1757/15625)⟩, ⟨127, true, (193967/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 26, 27, 28, 30, 32, 38, 43, 44, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [41, 22, 70, 3, 83, 79, 77], ⟨56, true, (51861/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [42, 23, 71, 4, 83, 15, 13], ⟨16, true, (198157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 24, 72, 5, 29, 15, 21], ⟨67, true, (151301/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,1, true⟩, [44, 25, 73, 6, 11, 74], ⟨126, true, (95507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [43, 61, 32, 6, 77, 70, 34], ⟨378, true, (114797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 62, 28, 72, 70, 66], ⟨157, true, (18911/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 63, 29, 73, 15, 64, 59], ⟨579, true, (13001/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 62, 69, 74, 71, 32, 13], ⟨167, true, (132481/1000000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (132481/1000000)⟩, ⟨579, true, (13001/100000)⟩, ⟨157, true, (18911/200000)⟩, ⟨378, true, (114797/1000000)⟩, ⟨126, true, (95507/500000)⟩, ⟨67, true, (151301/1000000)⟩, ⟨16, true, (198157/1000000)⟩, ⟨56, true, (51861/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [42, 1, 70, 25, 22, 34, 83], ⟨17, true, (7093/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [42, 13, 64, 10, 80, 5, 78], ⟨127, true, (197081/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [42, 2, 17, 4, 93, 92, 91], ⟨27, true, (56371/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [42, 63, 27, 5, 32, 75, 74], ⟨367, true, (21221/200000)⟩⟩, ⟨.polynomial 0, [36, 10, 76], ⟨13, true, (2487/6250)⟩⟩, ⟨.polynomial 37, [37, 10, 1], ⟨37, true, (364169/1000000)⟩⟩, ⟨.polynomial 39, [90, 5, 8], ⟨15, true, (4561/12500)⟩⟩, ⟨.polynomial 40, [14, 89, 33], ⟨58, true, (148347/250000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (148347/250000)⟩, ⟨15, true, (4561/12500)⟩, ⟨37, true, (364169/1000000)⟩, ⟨13, true, (2487/6250)⟩, ⟨367, true, (21221/200000)⟩, ⟨27, true, (56371/500000)⟩, ⟨127, true, (197081/1000000)⟩, ⟨17, true, (7093/40000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 49, [92, 31, 9], ⟨59, true, (194247/500000)⟩⟩, ⟨.polynomial 2, [15, 91, 37], ⟨18, true, (458843/1000000)⟩⟩, ⟨.polynomial 41, [15, 92, 23], ⟨78, true, (47427/125000)⟩⟩, ⟨.polynomial 4, [22, 15, 83], ⟨123, true, (208477/500000)⟩⟩, ⟨.polynomial 43, [77, 21, 12], ⟨146, true, (400751/1000000)⟩⟩, ⟨.polynomial 5, [78, 21, 73], ⟨148, true, (368767/1000000)⟩⟩, ⟨.polynomial 6, [101, 96, 100, 21, 66], ⟨36, true, (13347/125000)⟩⟩, ⟨.polynomial 9, [10, 76, 98, 88, 68], ⟨139, true, (149981/1000000)⟩⟩]
def state15 : List Endpoint := [⟨139, true, (149981/1000000)⟩, ⟨36, true, (13347/125000)⟩, ⟨148, true, (368767/1000000)⟩, ⟨146, true, (400751/1000000)⟩, ⟨123, true, (208477/500000)⟩, ⟨78, true, (47427/125000)⟩, ⟨18, true, (458843/1000000)⟩, ⟨59, true, (194247/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 11, [75, 103, 86, 9, 0, 100, 67], ⟨137, true, (85897/500000)⟩⟩, ⟨.polynomial 50, [82, 8, 76, 102, 81, 101, 70], ⟨479, true, (93881/1000000)⟩⟩, ⟨.polynomial 13, [97, 100, 5, 106, 96, 8, 72], ⟨126, true, (97733/500000)⟩⟩, ⟨.polynomial 44, [95, 101, 6, 105, 91, 38, 69], ⟨346, true, (48979/250000)⟩⟩, ⟨.polynomial 14, [93, 102, 82, 106, 92, 12, 70], ⟨356, true, (209059/1000000)⟩⟩, ⟨.polynomial 15, [49, 113, 103, 100, 11, 99, 67], ⟨16, true, (205357/1000000)⟩⟩, ⟨.polynomial 16, [94, 40, 93, 101, 60, 100, 71], ⟨168, true, (17067/100000)⟩⟩, ⟨.polynomial 17, [115, 95, 101, 18, 112, 99, 71], ⟨46, true, (8767/50000)⟩⟩]
def state16 : List Endpoint := [⟨46, true, (8767/50000)⟩, ⟨168, true, (17067/100000)⟩, ⟨16, true, (205357/1000000)⟩, ⟨356, true, (209059/1000000)⟩, ⟨346, true, (48979/250000)⟩, ⟨126, true, (97733/500000)⟩, ⟨479, true, (93881/1000000)⟩, ⟨137, true, (85897/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨46, true, (8767/50000)⟩, ⟨168, true, (17067/100000)⟩, ⟨16, true, (205357/1000000)⟩, ⟨356, true, (209059/1000000)⟩, ⟨346, true, (48979/250000)⟩, ⟨126, true, (97733/500000)⟩, ⟨479, true, (93881/1000000)⟩, ⟨137, true, (85897/500000)⟩, ⟨139, true, (149981/1000000)⟩, ⟨36, true, (13347/125000)⟩, ⟨148, true, (368767/1000000)⟩, ⟨146, true, (400751/1000000)⟩, ⟨123, true, (208477/500000)⟩, ⟨78, true, (47427/125000)⟩, ⟨58, true, (148347/250000)⟩, ⟨15, true, (4561/12500)⟩, ⟨37, true, (364169/1000000)⟩, ⟨13, true, (2487/6250)⟩, ⟨27, true, (56371/500000)⟩, ⟨127, true, (197081/1000000)⟩, ⟨17, true, (7093/40000)⟩, ⟨579, true, (13001/100000)⟩, ⟨157, true, (18911/200000)⟩, ⟨378, true, (114797/1000000)⟩, ⟨56, true, (51861/200000)⟩, ⟨236, true, (6647/50000)⟩, ⟨48, true, (231243/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 31, 35, 43, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [78, 28, 71, 12, 77, 61, 46], ⟨268, true, (97571/1000000)⟩⟩, ⟨.polynomial 18, [75, 8, 58, 18, 74, 66, 34], ⟨47, true, (9259/62500)⟩⟩, ⟨.polynomial 19, [2, 30, 73, 67, 28, 63, 48], ⟨468, true, (202159/1000000)⟩⟩, ⟨.polynomial 20, [27, 31, 74, 65, 17, 64, 49], ⟨568, true, (152/625)⟩⟩, ⟨.polynomial 23, [80, 58, 77, 69, 20, 62, 49], ⟨357, true, (45573/200000)⟩⟩, ⟨.polynomial 24, [78, 15, 18, 63, 19, 59, 50], ⟨578, true, (90533/500000)⟩⟩, ⟨.polynomial 46, [82, 55, 21, 65, 23, 27, 39], ⟨79, true, (172469/1000000)⟩⟩, ⟨.polynomial 27, [16, 9, 68], ⟨13, true, (405133/1000000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (405133/1000000)⟩, ⟨79, true, (172469/1000000)⟩, ⟨578, true, (90533/500000)⟩, ⟨357, true, (45573/200000)⟩, ⟨568, true, (152/625)⟩, ⟨468, true, (202159/1000000)⟩, ⟨47, true, (9259/62500)⟩, ⟨268, true, (97571/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [8, 79, 5], ⟨48, true, (470499/1000000)⟩⟩, ⟨.polynomial 51, [11, 80, 10], ⟨18, true, (469027/1000000)⟩⟩, ⟨.polynomial 47, [35, 77, 14], ⟨234, true, (13183/31250)⟩⟩, ⟨.polynomial 32, [78, 10, 8], ⟨248, true, (39273/100000)⟩⟩, ⟨.polynomial 34, [7, 71, 33], ⟨359, true, (3607/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [61, 17, 13, 22, 86, 8, 70], ⟨567, true, (61003/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 17, 38, 23, 86, 22, 65], ⟨169, true, (109857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 76, 17, 24, 28, 38, 65], ⟨678, true, (140141/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (140141/1000000)⟩, ⟨169, true, (109857/1000000)⟩, ⟨567, true, (61003/500000)⟩, ⟨359, true, (3607/8000)⟩, ⟨248, true, (39273/100000)⟩, ⟨234, true, (13183/31250)⟩, ⟨18, true, (469027/1000000)⟩, ⟨48, true, (470499/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [62, 77, 18, 25, 9, 75, 65], ⟨679, true, (52099/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [61, 14, 88, 17, 99, 6, 87], ⟨236, true, (8351/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [61, 40, 38, 91, 99, 87, 86], ⟨247, true, (257823/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 41, 39, 92, 19, 46, 30], ⟨467, true, (44399/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [63, 42, 40, 93, 11, 76, 30], ⟨478, true, (92971/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [60, 25, 88, 3, 101, 97, 95], ⟨56, true, (129671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [59, 76, 41, 3, 92, 85, 50], ⟨378, true, (57407/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [59, 20, 22, 90, 41, 21, 36], ⟨67, true, (155553/1000000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (155553/1000000)⟩, ⟨378, true, (57407/500000)⟩, ⟨56, true, (129671/500000)⟩, ⟨478, true, (92971/500000)⟩, ⟨467, true, (44399/250000)⟩, ⟨247, true, (257823/1000000)⟩, ⟨236, true, (8351/62500)⟩, ⟨679, true, (52099/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [59, 78, 31, 88, 86, 82], ⟨157, true, (2373/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [60, 79, 32, 89, 12, 80, 76], ⟨579, true, (32743/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 32, 85, 90, 87, 37, 11], ⟨167, true, (8391/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [59, 1, 86, 22, 19, 42, 99], ⟨17, true, (18087/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [59, 11, 34, 8, 96, 33, 94], ⟨127, true, (621/3125)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [59, 2, 15, 4, 109, 108, 107], ⟨27, true, (56503/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 80, 24, 5, 33, 91, 90], ⟨367, true, (21263/200000)⟩⟩, ⟨.polynomial 37, [40, 7, 0], ⟨37, true, (92161/250000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (92161/250000)⟩, ⟨367, true, (21263/200000)⟩, ⟨27, true, (56503/500000)⟩, ⟨127, true, (621/3125)⟩, ⟨17, true, (18087/100000)⟩, ⟨167, true, (8391/62500)⟩, ⟨579, true, (32743/250000)⟩, ⟨157, true, (2373/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨37, true, (92161/250000)⟩, ⟨27, true, (56503/500000)⟩, ⟨127, true, (621/3125)⟩, ⟨17, true, (18087/100000)⟩, ⟨167, true, (8391/62500)⟩, ⟨579, true, (32743/250000)⟩, ⟨157, true, (2373/25000)⟩, ⟨67, true, (155553/1000000)⟩, ⟨378, true, (57407/500000)⟩, ⟨56, true, (129671/500000)⟩, ⟨478, true, (92971/500000)⟩, ⟨467, true, (44399/250000)⟩, ⟨236, true, (8351/62500)⟩, ⟨678, true, (140141/1000000)⟩, ⟨248, true, (39273/100000)⟩, ⟨18, true, (469027/1000000)⟩, ⟨48, true, (470499/1000000)⟩, ⟨13, true, (405133/1000000)⟩, ⟨79, true, (172469/1000000)⟩, ⟨568, true, (152/625)⟩, ⟨168, true, (17067/100000)⟩, ⟨126, true, (97733/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨469, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨129, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 22, 23, 24, 25, 28, 33, 37, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [68, 3, 6], ⟨15, true, (36879/100000)⟩⟩, ⟨.polynomial 40, [10, 67, 20], ⟨58, true, (297771/500000)⟩⟩, ⟨.polynomial 49, [70, 20, 7], ⟨59, true, (396441/1000000)⟩⟩, ⟨.polynomial 41, [10, 69, 16], ⟨78, true, (194347/500000)⟩⟩, ⟨.polynomial 4, [16, 25, 60], ⟨123, true, (211041/500000)⟩⟩, ⟨.polynomial 43, [54, 16, 9], ⟨146, true, (101213/250000)⟩⟩, ⟨.polynomial 5, [55, 16, 51], ⟨148, true, (185971/500000)⟩⟩, ⟨.polynomial 6, [78, 73, 77, 16, 44], ⟨36, true, (5339/50000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (5339/50000)⟩, ⟨148, true, (185971/500000)⟩, ⟨146, true, (101213/250000)⟩, ⟨123, true, (211041/500000)⟩, ⟨78, true, (194347/500000)⟩, ⟨59, true, (396441/1000000)⟩, ⟨58, true, (297771/500000)⟩, ⟨15, true, (36879/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 9, [25, 54, 75, 65, 46], ⟨139, true, (150997/1000000)⟩⟩, ⟨.polynomial 11, [53, 80, 63, 8, 0, 77, 45], ⟨137, true, (172489/1000000)⟩⟩, ⟨.polynomial 50, [59, 7, 54, 79, 58, 78, 48], ⟨479, true, (95001/1000000)⟩⟩, ⟨.polynomial 13, [74, 77, 5, 83, 73, 26, 50], ⟨126, true, (98657/500000)⟩⟩, ⟨.polynomial 44, [72, 78, 6, 82, 68, 28, 47], ⟨346, true, (24687/125000)⟩⟩, ⟨.polynomial 14, [70, 79, 60, 83, 69, 11, 48], ⟨356, true, (8373/40000)⟩⟩, ⟨.polynomial 15, [34, 90, 80, 77, 29, 76, 45], ⟨16, true, (207649/1000000)⟩⟩, ⟨.polynomial 16, [71, 29, 70, 78, 38, 77, 49], ⟨168, true, (6859/40000)⟩⟩]
def state22 : List Endpoint := [⟨168, true, (6859/40000)⟩, ⟨16, true, (207649/1000000)⟩, ⟨356, true, (8373/40000)⟩, ⟨346, true, (24687/125000)⟩, ⟨126, true, (98657/500000)⟩, ⟨479, true, (95001/1000000)⟩, ⟨137, true, (172489/1000000)⟩, ⟨139, true, (150997/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [92, 72, 78, 33, 89, 76, 49], ⟨46, true, (44089/250000)⟩⟩, ⟨.polynomial 45, [90, 40, 83, 12, 89, 73, 58], ⟨268, true, (49147/500000)⟩⟩, ⟨.polynomial 18, [87, 8, 70, 35, 86, 78, 46], ⟨47, true, (2329/15625)⟩⟩, ⟨.polynomial 19, [2, 42, 85, 79, 35, 75, 60], ⟨468, true, (40709/200000)⟩⟩, ⟨.polynomial 20, [29, 43, 86, 77, 18, 76, 61], ⟨568, true, (243513/1000000)⟩⟩, ⟨.polynomial 23, [92, 70, 89, 81, 21, 74, 61], ⟨357, true, (228599/1000000)⟩⟩, ⟨.polynomial 24, [90, 15, 18, 75, 20, 71, 62], ⟨578, true, (36649/200000)⟩⟩, ⟨.polynomial 46, [94, 67, 22, 77, 40, 28, 51], ⟨79, true, (87199/500000)⟩⟩]
def state23 : List Endpoint := [⟨79, true, (87199/500000)⟩, ⟨578, true, (36649/200000)⟩, ⟨357, true, (228599/1000000)⟩, ⟨568, true, (243513/1000000)⟩, ⟨468, true, (40709/200000)⟩, ⟨47, true, (2329/15625)⟩, ⟨268, true, (49147/500000)⟩, ⟨46, true, (44089/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 27, [16, 9, 80], ⟨13, true, (407429/1000000)⟩⟩, ⟨.polynomial 30, [8, 91, 5], ⟨48, true, (472901/1000000)⟩⟩, ⟨.polynomial 51, [11, 92, 10], ⟨18, true, (118031/250000)⟩⟩, ⟨.polynomial 47, [39, 89, 14], ⟨234, true, (26507/62500)⟩⟩, ⟨.polynomial 32, [90, 10, 8], ⟨248, true, (394839/1000000)⟩⟩, ⟨.polynomial 34, [7, 83, 34], ⟨359, true, (452571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 17, 13, 22, 98, 8, 82], ⟨567, true, (122333/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 17, 40, 23, 98, 22, 77], ⟨169, true, (1377/12500)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (1377/12500)⟩, ⟨567, true, (122333/1000000)⟩, ⟨359, true, (452571/1000000)⟩, ⟨248, true, (394839/1000000)⟩, ⟨234, true, (26507/62500)⟩, ⟨18, true, (118031/250000)⟩, ⟨48, true, (472901/1000000)⟩, ⟨13, true, (407429/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 88, 17, 24, 28, 40, 77], ⟨678, true, (141529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [74, 89, 18, 25, 9, 87, 77], ⟨679, true, (104469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 14, 100, 17, 111, 6, 99], ⟨236, true, (66947/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 41, 38, 103, 111, 99, 98], ⟨247, true, (128937/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 42, 39, 104, 19, 58, 30], ⟨467, true, (89171/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [75, 43, 40, 105, 11, 88, 30], ⟨478, true, (186943/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 25, 100, 3, 113, 109, 107], ⟨56, true, (259353/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 88, 41, 3, 104, 97, 62], ⟨378, true, (57409/500000)⟩⟩]
def state25 : List Endpoint := [⟨378, true, (57409/500000)⟩, ⟨56, true, (259353/1000000)⟩, ⟨478, true, (186943/1000000)⟩, ⟨467, true, (89171/500000)⟩, ⟨247, true, (128937/500000)⟩, ⟨236, true, (66947/500000)⟩, ⟨679, true, (104469/1000000)⟩, ⟨678, true, (141529/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [71, 20, 22, 102, 41, 21, 36], ⟨67, true, (78611/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [71, 90, 31, 100, 98, 94], ⟨157, true, (47509/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 91, 32, 101, 12, 92, 88], ⟨579, true, (8197/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [72, 32, 97, 102, 99, 37, 11], ⟨167, true, (8427/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 1, 98, 22, 19, 43, 111], ⟨17, true, (45457/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [71, 11, 34, 8, 108, 33, 106], ⟨127, true, (39881/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [71, 2, 15, 4, 121, 120, 119], ⟨27, true, (28273/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [71, 92, 24, 5, 33, 103, 102], ⟨367, true, (21269/200000)⟩⟩]
def state26 : List Endpoint := [⟨367, true, (21269/200000)⟩, ⟨27, true, (28273/250000)⟩, ⟨127, true, (39881/200000)⟩, ⟨17, true, (45457/250000)⟩, ⟨167, true, (8427/62500)⟩, ⟨579, true, (8197/62500)⟩, ⟨157, true, (47509/500000)⟩, ⟨67, true, (78611/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨367, true, (21269/200000)⟩, ⟨27, true, (28273/250000)⟩, ⟨127, true, (39881/200000)⟩, ⟨17, true, (45457/250000)⟩, ⟨167, true, (8427/62500)⟩, ⟨579, true, (8197/62500)⟩, ⟨157, true, (47509/500000)⟩, ⟨67, true, (78611/500000)⟩, ⟨378, true, (57409/500000)⟩, ⟨56, true, (259353/1000000)⟩, ⟨478, true, (186943/1000000)⟩, ⟨467, true, (89171/500000)⟩, ⟨236, true, (66947/500000)⟩, ⟨678, true, (141529/1000000)⟩, ⟨248, true, (394839/1000000)⟩, ⟨18, true, (118031/250000)⟩, ⟨48, true, (472901/1000000)⟩, ⟨13, true, (407429/1000000)⟩, ⟨79, true, (87199/500000)⟩, ⟨568, true, (243513/1000000)⟩, ⟨168, true, (6859/40000)⟩, ⟨126, true, (98657/500000)⟩, ⟨36, true, (5339/50000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨245, true, (12526359751/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 19, 21, 22, 23, 24, 27, 32, 36, 40, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [22, 7, 0], ⟨37, true, (370347/1000000)⟩⟩, ⟨.polynomial 39, [68, 4, 7], ⟨15, true, (184923/500000)⟩⟩, ⟨.polynomial 40, [11, 67, 21], ⟨58, true, (297933/500000)⟩⟩, ⟨.polynomial 49, [70, 21, 8], ⟨59, true, (7971/20000)⟩⟩, ⟨.polynomial 41, [11, 69, 17], ⟨78, true, (391751/1000000)⟩⟩, ⟨.polynomial 4, [17, 26, 61], ⟨123, true, (26513/62500)⟩⟩, ⟨.polynomial 43, [55, 17, 10], ⟨146, true, (203087/500000)⟩⟩, ⟨.polynomial 5, [56, 17, 52], ⟨148, true, (372943/1000000)⟩⟩]
def state27 : List Endpoint := [⟨148, true, (372943/1000000)⟩, ⟨146, true, (203087/500000)⟩, ⟨123, true, (26513/62500)⟩, ⟨78, true, (391751/1000000)⟩, ⟨59, true, (7971/20000)⟩, ⟨58, true, (297933/500000)⟩, ⟨15, true, (184923/500000)⟩, ⟨37, true, (370347/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [78, 73, 77, 17, 45], ⟨36, true, (53391/500000)⟩⟩, ⟨.polynomial 9, [26, 55, 75, 66, 47], ⟨139, true, (3783/25000)⟩⟩, ⟨.polynomial 11, [54, 80, 64, 8, 0, 77, 46], ⟨137, true, (172683/1000000)⟩⟩, ⟨.polynomial 50, [60, 7, 55, 79, 59, 78, 49], ⟨479, true, (47649/500000)⟩⟩, ⟨.polynomial 44, [72, 77, 5, 81, 68, 28, 47], ⟨346, true, (197983/1000000)⟩⟩, ⟨.polynomial 14, [70, 78, 60, 82, 69, 10, 48], ⟨356, true, (41873/200000)⟩⟩, ⟨.polynomial 15, [34, 89, 79, 76, 29, 75, 45], ⟨16, true, (52079/250000)⟩⟩, ⟨.polynomial 16, [71, 29, 70, 77, 39, 76, 49], ⟨168, true, (42943/250000)⟩⟩]
def state28 : List Endpoint := [⟨168, true, (42943/250000)⟩, ⟨16, true, (52079/250000)⟩, ⟨356, true, (41873/200000)⟩, ⟨346, true, (197983/1000000)⟩, ⟨479, true, (47649/500000)⟩, ⟨137, true, (172683/1000000)⟩, ⟨139, true, (3783/25000)⟩, ⟨36, true, (53391/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 17, [91, 72, 77, 33, 88, 76, 49], ⟨46, true, (4417/25000)⟩⟩, ⟨.polynomial 45, [89, 41, 82, 11, 88, 73, 58], ⟨268, true, (98593/1000000)⟩⟩, ⟨.polynomial 18, [86, 7, 70, 35, 85, 78, 46], ⟨47, true, (149341/1000000)⟩⟩, ⟨.polynomial 19, [2, 43, 84, 79, 35, 75, 60], ⟨468, true, (101983/500000)⟩⟩, ⟨.polynomial 20, [29, 44, 85, 77, 17, 76, 61], ⟨568, true, (243561/1000000)⟩⟩, ⟨.polynomial 23, [91, 70, 88, 81, 20, 74, 61], ⟨357, true, (114439/500000)⟩⟩, ⟨.polynomial 24, [89, 14, 17, 75, 19, 71, 62], ⟨578, true, (183911/1000000)⟩⟩, ⟨.polynomial 46, [93, 67, 21, 77, 40, 28, 51], ⟨79, true, (174937/1000000)⟩⟩]
def state29 : List Endpoint := [⟨79, true, (174937/1000000)⟩, ⟨578, true, (183911/1000000)⟩, ⟨357, true, (114439/500000)⟩, ⟨568, true, (243561/1000000)⟩, ⟨468, true, (101983/500000)⟩, ⟨47, true, (149341/1000000)⟩, ⟨268, true, (98593/1000000)⟩, ⟨46, true, (4417/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 27, [15, 9, 80], ⟨13, true, (204049/500000)⟩⟩, ⟨.polynomial 30, [8, 90, 5], ⟨48, true, (236823/500000)⟩⟩, ⟨.polynomial 51, [11, 91, 10], ⟨18, true, (7392/15625)⟩⟩, ⟨.polynomial 47, [39, 88, 14], ⟨234, true, (424877/1000000)⟩⟩, ⟨.polynomial 32, [89, 10, 8], ⟨248, true, (395559/1000000)⟩⟩, ⟨.polynomial 34, [7, 83, 34], ⟨359, true, (45303/100000)⟩⟩, ⟨.polynomial 48, [2], ⟨123, true, (424877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [74, 18, 14, 22, 98, 9, 83], ⟨567, true, (122447/1000000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (122447/1000000)⟩, ⟨123, true, (424877/1000000)⟩, ⟨359, true, (45303/100000)⟩, ⟨248, true, (395559/1000000)⟩, ⟨234, true, (424877/1000000)⟩, ⟨18, true, (7392/15625)⟩, ⟨48, true, (236823/500000)⟩, ⟨13, true, (204049/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 18, 41, 23, 98, 22, 78], ⟨169, true, (6891/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 89, 18, 24, 28, 41, 78], ⟨678, true, (141983/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 14, 99, 17, 110, 6, 98], ⟨236, true, (133989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [73, 41, 38, 102, 110, 98, 97], ⟨247, true, (8059/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 42, 39, 103, 19, 59, 29], ⟨467, true, (89291/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [75, 43, 40, 104, 11, 88, 29], ⟨478, true, (11703/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 25, 99, 3, 112, 108, 106], ⟨56, true, (64839/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 88, 41, 3, 103, 97, 63], ⟨378, true, (114819/1000000)⟩⟩]
def state31 : List Endpoint := [⟨378, true, (114819/1000000)⟩, ⟨56, true, (64839/250000)⟩, ⟨478, true, (11703/62500)⟩, ⟨467, true, (89291/500000)⟩, ⟨247, true, (8059/31250)⟩, ⟨236, true, (133989/1000000)⟩, ⟨678, true, (141983/1000000)⟩, ⟨169, true, (6891/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨378, true, (114819/1000000)⟩, ⟨56, true, (64839/250000)⟩, ⟨478, true, (11703/62500)⟩, ⟨467, true, (89291/500000)⟩, ⟨236, true, (133989/1000000)⟩, ⟨678, true, (141983/1000000)⟩, ⟨169, true, (6891/62500)⟩, ⟨567, true, (122447/1000000)⟩, ⟨123, true, (424877/1000000)⟩, ⟨359, true, (45303/100000)⟩, ⟨248, true, (395559/1000000)⟩, ⟨18, true, (7392/15625)⟩, ⟨48, true, (236823/500000)⟩, ⟨13, true, (204049/500000)⟩, ⟨79, true, (174937/1000000)⟩, ⟨578, true, (183911/1000000)⟩, ⟨357, true, (114439/500000)⟩, ⟨568, true, (243561/1000000)⟩, ⟨468, true, (101983/500000)⟩, ⟨47, true, (149341/1000000)⟩, ⟨268, true, (98593/1000000)⟩, ⟨168, true, (42943/250000)⟩, ⟨356, true, (41873/200000)⟩, ⟨479, true, (47649/500000)⟩, ⟨137, true, (172683/1000000)⟩, ⟨36, true, (53391/500000)⟩, ⟨146, true, (203087/500000)⟩, ⟨78, true, (391751/1000000)⟩, ⟨15, true, (184923/500000)⟩, ⟨27, true, (28273/250000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (2903323287/7812500000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨38, true, (5437679/50200000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 29, 31, 33, 35, 38, 41, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [37, 18, 20, 62, 29, 19, 27], ⟨67, true, (157773/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [37, 53, 25, 61, 60, 56], ⟨157, true, (19009/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 54, 26, 62, 11, 55, 51], ⟨579, true, (82/625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [38, 26, 59, 63, 61, 29, 9], ⟨167, true, (135017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [37, 1, 60, 20, 17, 32, 69], ⟨17, true, (36419/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [37, 1, 12, 3, 78, 77, 76], ⟨27, true, (113119/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [37, 54, 21, 4, 28, 64, 63], ⟨367, true, (2127/20000)⟩⟩, ⟨.polynomial 37, [32, 6, 0], ⟨37, true, (74181/200000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (74181/200000)⟩, ⟨367, true, (2127/20000)⟩, ⟨27, true, (113119/1000000)⟩, ⟨17, true, (36419/200000)⟩, ⟨167, true, (135017/1000000)⟩, ⟨579, true, (82/625)⟩, ⟨157, true, (19009/200000)⟩, ⟨67, true, (157773/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 39, [74, 3, 6], ⟨15, true, (18507/50000)⟩⟩, ⟨.polynomial 40, [10, 73, 26], ⟨58, true, (595917/1000000)⟩⟩, ⟨.polynomial 49, [76, 24, 7], ⟨59, true, (399137/1000000)⟩⟩, ⟨.polynomial 41, [10, 75, 16], ⟨78, true, (98189/250000)⟩⟩, ⟨.polynomial 43, [64, 15, 8], ⟨146, true, (406599/1000000)⟩⟩, ⟨.polynomial 5, [65, 15, 61], ⟨148, true, (5832/15625)⟩⟩, ⟨.polynomial 9, [27, 63, 79, 73, 56], ⟨139, true, (30283/200000)⟩⟩, ⟨.polynomial 11, [62, 84, 71, 6, 0, 81, 56], ⟨137, true, (86369/500000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (86369/500000)⟩, ⟨139, true, (30283/200000)⟩, ⟨148, true, (5832/15625)⟩, ⟨146, true, (406599/1000000)⟩, ⟨78, true, (98189/250000)⟩, ⟨59, true, (399137/1000000)⟩, ⟨58, true, (595917/1000000)⟩, ⟨15, true, (18507/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 50, [68, 5, 63, 83, 67, 82, 58], ⟨479, true, (95381/1000000)⟩⟩, ⟨.polynomial 44, [78, 81, 4, 85, 75, 29, 57], ⟨346, true, (24767/125000)⟩⟩, ⟨.polynomial 14, [77, 82, 68, 86, 76, 8, 58], ⟨356, true, (209371/1000000)⟩⟩, ⟨.polynomial 15, [40, 93, 83, 82, 30, 81, 56], ⟨16, true, (208537/1000000)⟩⟩, ⟨.polynomial 16, [78, 30, 77, 83, 50, 82, 59], ⟨168, true, (85937/500000)⟩⟩, ⟨.polynomial 17, [95, 79, 83, 34, 92, 82, 59], ⟨46, true, (88387/500000)⟩⟩, ⟨.polynomial 45, [93, 52, 86, 30, 92, 80, 66], ⟨268, true, (1542/15625)⟩⟩, ⟨.polynomial 18, [90, 7, 77, 36, 89, 84, 57], ⟨47, true, (149423/1000000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (149423/1000000)⟩, ⟨268, true, (1542/15625)⟩, ⟨46, true, (88387/500000)⟩, ⟨168, true, (85937/500000)⟩, ⟨16, true, (208537/1000000)⟩, ⟨356, true, (209371/1000000)⟩, ⟨346, true, (24767/125000)⟩, ⟨479, true, (95381/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨47, true, (149423/1000000)⟩, ⟨268, true, (1542/15625)⟩, ⟨46, true, (88387/500000)⟩, ⟨168, true, (85937/500000)⟩, ⟨16, true, (208537/1000000)⟩, ⟨356, true, (209371/1000000)⟩, ⟨346, true, (24767/125000)⟩, ⟨479, true, (95381/1000000)⟩, ⟨137, true, (86369/500000)⟩, ⟨139, true, (30283/200000)⟩, ⟨148, true, (5832/15625)⟩, ⟨146, true, (406599/1000000)⟩, ⟨78, true, (98189/250000)⟩, ⟨58, true, (595917/1000000)⟩, ⟨15, true, (18507/50000)⟩, ⟨37, true, (74181/200000)⟩, ⟨27, true, (113119/1000000)⟩, ⟨579, true, (82/625)⟩, ⟨378, true, (114819/1000000)⟩, ⟨56, true, (64839/250000)⟩, ⟨236, true, (133989/1000000)⟩, ⟨48, true, (236823/500000)⟩, ⟨36, true, (53391/500000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨158, false, (25534387033/31500500000)⟩, ⟨156, false, (8150874617/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (50474640249/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (51361471943/63001000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5966112967/31500500000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 21, 24, 25, 28, 36, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 19, [2, 23, 54, 51, 21, 48, 36], ⟨468, true, (40819/200000)⟩⟩, ⟨.polynomial 23, [59, 43, 57, 52, 16, 46, 36], ⟨357, true, (22897/100000)⟩⟩, ⟨.polynomial 24, [58, 12, 14, 47, 15, 44, 37], ⟨578, true, (184119/1000000)⟩⟩, ⟨.polynomial 27, [25, 7, 51], ⟨13, true, (408319/1000000)⟩⟩, ⟨.polynomial 30, [6, 58, 3], ⟨48, true, (473869/1000000)⟩⟩, ⟨.polynomial 51, [9, 59, 8], ⟨18, true, (473411/1000000)⟩⟩, ⟨.polynomial 47, [26, 58, 12], ⟨234, true, (3401/8000)⟩⟩, ⟨.polynomial 32, [59, 8, 6], ⟨248, true, (395783/1000000)⟩⟩]
def state35 : List Endpoint := [⟨248, true, (395783/1000000)⟩, ⟨234, true, (3401/8000)⟩, ⟨18, true, (473411/1000000)⟩, ⟨48, true, (473869/1000000)⟩, ⟨13, true, (408319/1000000)⟩, ⟨578, true, (184119/1000000)⟩, ⟨357, true, (22897/100000)⟩, ⟨468, true, (40819/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 34, [6, 54, 25], ⟨359, true, (45317/100000)⟩⟩, ⟨.polynomial 48, [2], ⟨123, true, (3401/8000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 16, 12, 32, 66, 8, 54], ⟨567, true, (61241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 16, 30, 33, 66, 20, 52], ⟨169, true, (22057/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [48, 60, 16, 34, 24, 30, 52], ⟨678, true, (142133/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [43, 12, 14, 65, 29, 13, 25], ⟨67, true, (157951/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 56, 22, 64, 63, 59], ⟨157, true, (95053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 57, 23, 65, 6, 58, 56], ⟨579, true, (26243/200000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (26243/200000)⟩, ⟨157, true, (95053/1000000)⟩, ⟨67, true, (157951/1000000)⟩, ⟨678, true, (142133/1000000)⟩, ⟨169, true, (22057/200000)⟩, ⟨567, true, (61241/500000)⟩, ⟨123, true, (3401/8000)⟩, ⟨359, true, (45317/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 23, 62, 66, 64, 27, 4], ⟨167, true, (33769/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [43, 1, 63, 15, 13, 31, 72], ⟨17, true, (5693/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [43, 1, 7, 3, 80, 79, 78], ⟨27, true, (14141/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 59, 16, 4, 24, 67, 66], ⟨367, true, (106351/1000000)⟩⟩, ⟨.polynomial 37, [42, 6, 0], ⟨37, true, (92771/250000)⟩⟩, ⟨.polynomial 39, [77, 3, 6], ⟨15, true, (370229/1000000)⟩⟩, ⟨.polynomial 41, [8, 76, 9], ⟨78, true, (98271/250000)⟩⟩, ⟨.polynomial 9, [19, 64, 78, 72, 57], ⟨139, true, (75723/500000)⟩⟩]
def state37 : List Endpoint := [⟨139, true, (75723/500000)⟩, ⟨78, true, (98271/250000)⟩, ⟨15, true, (370229/1000000)⟩, ⟨37, true, (92771/250000)⟩, ⟨367, true, (106351/1000000)⟩, ⟨27, true, (14141/125000)⟩, ⟨17, true, (5693/31250)⟩, ⟨167, true, (33769/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨139, true, (75723/500000)⟩, ⟨78, true, (98271/250000)⟩, ⟨15, true, (370229/1000000)⟩, ⟨37, true, (92771/250000)⟩, ⟨367, true, (106351/1000000)⟩, ⟨27, true, (14141/125000)⟩, ⟨579, true, (26243/200000)⟩, ⟨123, true, (3401/8000)⟩, ⟨248, true, (395783/1000000)⟩, ⟨18, true, (473411/1000000)⟩, ⟨48, true, (473869/1000000)⟩, ⟨13, true, (408319/1000000)⟩, ⟨168, true, (85937/500000)⟩, ⟨36, true, (53391/500000)⟩, ⟨138, true, (167159/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨134, true, (328507/500000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (11639528057/63001000000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨28, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (5966112967/31500500000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 8, 14, 16, 18, 19, 20, 27, 46, 47, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 11, [25, 43, 31, 2, 0, 41, 21], ⟨137, true, (34551/200000)⟩⟩, ⟨.polynomial 15, [13, 47, 40, 39, 10, 38, 19], ⟨16, true, (52153/250000)⟩⟩, ⟨.polynomial 16, [35, 10, 34, 40, 16, 39, 22], ⟨168, true, (34381/200000)⟩⟩, ⟨.polynomial 17, [49, 36, 40, 14, 48, 39, 22], ⟨46, true, (35361/200000)⟩⟩, ⟨.polynomial 45, [49, 18, 43, 11, 48, 37, 28], ⟨268, true, (98723/1000000)⟩⟩, ⟨.polynomial 18, [47, 4, 34, 16, 46, 41, 21], ⟨47, true, (2989/20000)⟩⟩, ⟨.polynomial 19, [2, 20, 45, 42, 16, 39, 30], ⟨468, true, (102067/500000)⟩⟩, ⟨.polynomial 23, [50, 34, 48, 43, 10, 37, 30], ⟨357, true, (228999/1000000)⟩⟩]
def state38 : List Endpoint := [⟨357, true, (228999/1000000)⟩, ⟨468, true, (102067/500000)⟩, ⟨47, true, (2989/20000)⟩, ⟨268, true, (98723/1000000)⟩, ⟨46, true, (35361/200000)⟩, ⟨168, true, (34381/200000)⟩, ⟨16, true, (52153/250000)⟩, ⟨137, true, (34551/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 27, [21, 6, 41], ⟨13, true, (204197/500000)⟩⟩, ⟨.polynomial 51, [7, 48, 6], ⟨18, true, (473517/1000000)⟩⟩, ⟨.polynomial 32, [47, 5, 3], ⟨248, true, (395857/1000000)⟩⟩, ⟨.polynomial 34, [3, 42, 17], ⟨359, true, (226607/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [30, 5, 7, 49, 17, 6, 13], ⟨67, true, (15801/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [30, 40, 12, 48, 47, 43], ⟨157, true, (19011/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 41, 13, 49, 2, 42, 40], ⟨579, true, (6561/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [30, 0, 46, 7, 6, 17, 55], ⟨17, true, (91101/500000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (91101/500000)⟩, ⟨579, true, (6561/50000)⟩, ⟨157, true, (19011/200000)⟩, ⟨67, true, (15801/100000)⟩, ⟨359, true, (226607/500000)⟩, ⟨248, true, (395857/1000000)⟩, ⟨18, true, (473517/1000000)⟩, ⟨13, true, (204197/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [29, 3, 20], ⟨37, true, (371143/1000000)⟩⟩, ⟨.polynomial 39, [58, 1, 3], ⟨15, true, (370257/1000000)⟩⟩, ⟨.polynomial 9, [9, 44, 58, 52, 40], ⟨139, true, (4733/31250)⟩⟩, ⟨.polynomial 11, [44, 62, 50, 1, 0, 60, 40], ⟨137, true, (4319/25000)⟩⟩, ⟨.polynomial 15, [17, 66, 59, 58, 10, 57, 38], ⟨16, true, (52159/250000)⟩⟩, ⟨.polynomial 16, [54, 10, 53, 59, 35, 58, 41], ⟨168, true, (42979/250000)⟩⟩, ⟨.polynomial 23, [65, 49, 63, 58, 5, 52, 45], ⟨357, true, (229009/1000000)⟩⟩, ⟨.polynomial 27, [36, 2, 56], ⟨13, true, (204209/500000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (204209/500000)⟩, ⟨357, true, (229009/1000000)⟩, ⟨168, true, (42979/250000)⟩, ⟨16, true, (52159/250000)⟩, ⟨137, true, (4319/25000)⟩, ⟨139, true, (4733/31250)⟩, ⟨15, true, (370257/1000000)⟩, ⟨37, true, (371143/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨13, true, (204209/500000)⟩, ⟨357, true, (229009/1000000)⟩, ⟨168, true, (42979/250000)⟩, ⟨16, true, (52159/250000)⟩, ⟨137, true, (4319/25000)⟩, ⟨15, true, (370257/1000000)⟩, ⟨579, true, (6561/50000)⟩, ⟨36, true, (53391/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (167277581/251000000)⟩, ⟨347, true, (52594678093/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (328507/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (704309296729/1000000000000)⟩, ⟨24, true, (5966112967/31500500000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 6, 9, 37, 39, 40, 41, 42, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 67, 70] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [3, 24, 2], ⟨18, true, (29597/62500)⟩⟩, ⟨.polynomial 34, [2, 19, 7], ⟨359, true, (453229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [12, 17, 6, 23, 22, 19], ⟨157, true, (5941/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [13, 18, 7, 24, 1, 19, 17], ⟨579, true, (131221/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [12, 0, 22, 5, 4, 9, 29], ⟨17, true, (18221/100000)⟩⟩, ⟨.polynomial 39, [31, 0, 2], ⟨15, true, (185133/500000)⟩⟩, ⟨.polynomial 15, [8, 34, 30, 29, 5, 28, 17], ⟨16, true, (52161/250000)⟩⟩, ⟨.polynomial 46, [34, 20, 1, 25, 7, 3, 16], ⟨79, true, (87581/500000)⟩⟩]
def state41 : List Endpoint := [⟨79, true, (87581/500000)⟩, ⟨16, true, (52161/250000)⟩, ⟨15, true, (185133/500000)⟩, ⟨17, true, (18221/100000)⟩, ⟨579, true, (131221/1000000)⟩, ⟨157, true, (5941/62500)⟩, ⟨359, true, (453229/1000000)⟩, ⟨18, true, (29597/62500)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,9, false⟩, [20, 27, 1, 15, 0, 26, 21], ⟨679, true, (104577/1000000)⟩⟩]
def state42 : List Endpoint := [⟨679, true, (104577/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-104577/1000000),[])]
def factor1 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨679, true, (104577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((104577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(380603/1000000)), ((31/251),(266629/1000000)), ((733371/1000000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((328507/500000),(220/251)), ((89223/200000),(110777/200000)), ((43301/200000),(12971/40000)), ((7861/25000),(110777/200000)), ((10881/20000),(156699/200000)), ((175409/200000),1), ((31/251),(365079/1000000)), ((31/251),(82119/200000)), ((101431/125000),1)]

def cutGroup0 : List Cut := [⟨0,8,true,(7861/25000)⟩, ⟨0,12,false,(82119/200000)⟩, ⟨1,9,true,(10881/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppmmmp.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmppmmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  exact coordinate_bounds p hbox hs hstate42


end Stage0

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmppmmmp.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS
  exact Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAPR hBEP hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.BoundsRpmppmmmpm
