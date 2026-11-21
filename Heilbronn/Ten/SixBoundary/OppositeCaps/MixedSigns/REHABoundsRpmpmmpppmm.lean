module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmpppm

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmpppmm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,7,2) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43872311913/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-310907861/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-28322026119/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-238358828821/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((14091195555747/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-147282047259/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-10000653663/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-264642017481/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb19 := (Bracket.fact (5,7,2) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central true, .hull 3, false, false⟩]) ht18 (by rfl)
  exact ht19

def seeds : List Endpoint := [⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨147, false, (4416957/7843750)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (21605027/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (23243253957/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (2575304582477/12550000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345294079971/1000000000000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (552210035461/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (44235445089/100000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (43872311913/250000000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (52965444459903/125500000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (8507342571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((8507342571/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (5380890389/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((5380890389/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (4416957/7843750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((4416957/7843750))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (23243253957/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-23243253957/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (131350314499/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-131350314499/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (345294079971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-345294079971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (149867881/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-149867881/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (552210035461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-552210035461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (168547569581/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-168547569581/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (44235445089/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-44235445089/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-3404047353557/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (43872311913/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-43872311913/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (52965444459903/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-52965444459903/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11316476499/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmpmmpppm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11316476499/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(-1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (1,[379, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (1,[568, 347]), (-1,[468, 357]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(1,[126, 59]), (-1,[169, 25]), (-1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 77, 41], ⟨49, true, (391203/1000000)⟩⟩, ⟨.polynomial 1, [74, 66, 50], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [75, 62, 50], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [64, 63, 32], ⟨289, true, (385163/1000000)⟩⟩, ⟨.polynomial 4, [55, 50, 39], ⟨359, true, (37777/125000)⟩⟩, ⟨.polynomial 5, [43, 41, 36], ⟨158, true, (4487/10000)⟩⟩, ⟨.polynomial 6, [90, 85, 89, 87, 29], ⟨46, true, (24053/250000)⟩⟩, ⟨.polynomial 7, [76, 67, 75, 70, 19], ⟨126, true, (9811/100000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (9811/100000)⟩, ⟨46, true, (24053/250000)⟩, ⟨158, true, (4487/10000)⟩, ⟨359, true, (37777/125000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨49, true, (391203/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 62, 79, 65, 27], ⟨138, true, (127721/1000000)⟩⟩, ⟨.polynomial 9, [62, 41, 58, 46, 11], ⟨139, true, (167159/1000000)⟩⟩, ⟨.polynomial 10, [4, 42, 47, 43, 12], ⟨189, true, (120731/1000000)⟩⟩, ⟨.polynomial 11, [97, 39, 86, 58, 31], ⟨389, true, (115683/1000000)⟩⟩, ⟨.polynomial 12, [61, 11, 44, 102, 2, 5, 36], ⟨369, true, (121799/1000000)⟩⟩, ⟨.polynomial 13, [68, 109, 80, 102, 85, 97, 32], ⟨57, true, (73643/500000)⟩⟩, ⟨.polynomial 14, [1, 110, 74, 103, 11, 95, 35], ⟨236, true, (85559/500000)⟩⟩, ⟨.polynomial 15, [64, 95, 47, 104, 5, 96, 38], ⟨369, true, (155449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (155449/1000000)⟩, ⟨236, true, (85559/500000)⟩, ⟨57, true, (73643/500000)⟩, ⟨369, true, (121799/1000000)⟩, ⟨389, true, (115683/1000000)⟩, ⟨189, true, (120731/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (127721/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 96, 44, 105, 4, 2, 38], ⟨379, true, (59377/500000)⟩⟩, ⟨.polynomial 17, [106, 84, 68, 114, 104, 87, 36], ⟨57, true, (20877/125000)⟩⟩, ⟨.polynomial 18, [69, 84, 1, 88, 13, 85, 37], ⟨579, true, (153641/1000000)⟩⟩, ⟨.polynomial 19, [50, 93, 66, 88, 10, 86, 32], ⟨137, true, (19039/125000)⟩⟩, ⟨.polynomial 20, [67, 86, 48, 94, 8, 87, 33], ⟨379, true, (133427/1000000)⟩⟩, ⟨.polynomial 21, [110, 81, 73, 112, 102, 18, 46], ⟨259, true, (60349/200000)⟩⟩, ⟨.polynomial 22, [79, 82, 71, 88, 78, 85, 37], ⟨146, true, (95809/500000)⟩⟩, ⟨.polynomial 23, [120, 74, 90, 112, 116, 81, 41], ⟨47, true, (23717/200000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (23717/200000)⟩, ⟨146, true, (95809/500000)⟩, ⟨259, true, (60349/200000)⟩, ⟨379, true, (133427/1000000)⟩, ⟨137, true, (19039/125000)⟩, ⟨579, true, (153641/1000000)⟩, ⟨57, true, (20877/125000)⟩, ⟨379, true, (59377/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [52, 113, 99, 75, 100, 74, 29], ⟨78, true, (170239/1000000)⟩⟩, ⟨.polynomial 25, [94, 76, 89, 83, 92, 78, 43], ⟨147, true, (3284/15625)⟩⟩, ⟨.polynomial 25, [95, 77, 90, 84, 93, 79, 30], ⟨235, true, (140521/500000)⟩⟩, ⟨.polynomial 26, [94, 22, 86, 85, 93, 78, 45], ⟨479, true, (15129/100000)⟩⟩, ⟨.polynomial 27, [56, 81, 17, 79, 58, 78, 33], ⟨178, true, (107543/1000000)⟩⟩, ⟨.polynomial 28, [125, 78, 110, 27, 123, 82, 55], ⟨256, true, (81427/500000)⟩⟩, ⟨.polynomial 29, [100, 10, 74, 28, 97, 83, 38], ⟨257, true, (33659/250000)⟩⟩, ⟨.polynomial 30, [99, 21, 91, 88, 97, 80, 48], ⟨469, true, (216413/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (216413/1000000)⟩, ⟨257, true, (33659/250000)⟩, ⟨256, true, (81427/500000)⟩, ⟨178, true, (107543/1000000)⟩, ⟨479, true, (15129/100000)⟩, ⟨235, true, (140521/500000)⟩, ⟨147, true, (3284/15625)⟩, ⟨78, true, (170239/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (216413/1000000)⟩, ⟨257, true, (33659/250000)⟩, ⟨256, true, (81427/500000)⟩, ⟨178, true, (107543/1000000)⟩, ⟨479, true, (15129/100000)⟩, ⟨235, true, (140521/500000)⟩, ⟨147, true, (3284/15625)⟩, ⟨78, true, (170239/1000000)⟩, ⟨47, true, (23717/200000)⟩, ⟨146, true, (95809/500000)⟩, ⟨259, true, (60349/200000)⟩, ⟨379, true, (133427/1000000)⟩, ⟨137, true, (19039/125000)⟩, ⟨579, true, (153641/1000000)⟩, ⟨57, true, (20877/125000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨236, true, (85559/500000)⟩, ⟨389, true, (115683/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (127721/1000000)⟩, ⟨126, true, (9811/100000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345294079971/1000000000000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (44235445089/100000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 24, 28, 30, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 58, 59, 60, 64, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 99, 101, 102, 103, 106, 107, 109, 110, 111, 113, 115, 116, 117, 118, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [2, 18, 69, 62, 10, 58, 38], ⟨569, true, (88173/500000)⟩⟩, ⟨.polynomial 32, [77, 4, 74, 58, 23, 53, 30], ⟨278, true, (69293/500000)⟩⟩, ⟨.polynomial 33, [64, 47, 51, 59, 20, 50, 28], ⟨178, true, (56639/500000)⟩⟩, ⟨.polynomial 34, [90, 48, 63, 80, 17, 20, 26], ⟨37, true, (36009/200000)⟩⟩, ⟨.polynomial 35, [9, 49, 64, 25, 5, 21, 27], ⟨237, true, (7177/62500)⟩⟩, ⟨.polynomial 36, [13, 12, 57], ⟨48, true, (5966/15625)⟩⟩, ⟨.polynomial 37, [1, 78, 70], ⟨234, true, (9401/31250)⟩⟩, ⟨.polynomial 38, [2, 8, 67], ⟨235, true, (85617/250000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (85617/250000)⟩, ⟨234, true, (9401/31250)⟩, ⟨48, true, (5966/15625)⟩, ⟨237, true, (7177/62500)⟩, ⟨37, true, (36009/200000)⟩, ⟨178, true, (56639/500000)⟩, ⟨278, true, (69293/500000)⟩, ⟨569, true, (88173/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [24, 77, 23], ⟨239, true, (419567/1000000)⟩⟩, ⟨.polynomial 40, [11, 78, 8], ⟨259, true, (2161/5000)⟩⟩, ⟨.polynomial 41, [30, 80, 57], ⟨127, true, (28411/100000)⟩⟩, ⟨.polynomial 42, [71, 22, 24], ⟨359, true, (95017/250000)⟩⟩, ⟨.polynomial 43, [18, 64, 9], ⟨148, true, (208227/500000)⟩⟩, ⟨.polynomial 44, [61, 26, 58], ⟨589, true, (339641/1000000)⟩⟩, ⟨.polynomial 45, [5, 44], ⟨237, true, (148883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 75, 29, 11, 9, 78, 69], ⟨478, true, (24729/200000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (24729/200000)⟩, ⟨237, true, (148883/1000000)⟩, ⟨589, true, (339641/1000000)⟩, ⟨148, true, (208227/500000)⟩, ⟨359, true, (95017/250000)⟩, ⟨127, true, (28411/100000)⟩, ⟨259, true, (2161/5000)⟩, ⟨239, true, (419567/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [59, 74, 96, 102, 99, 83, 72], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 68, 97, 98, 111, 91, 90], ⟨246, true, (125049/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [60, 69, 98, 99, 108, 19, 7], ⟨267, true, (3947/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 18, 97, 100, 114, 11, 10], ⟨236, true, (174169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 84, 92, 5, 113, 107, 103], ⟨57, true, (257417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 85, 93, 6, 23, 82, 4], ⟨567, true, (33231/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 82, 23, 7, 93, 40, 71], ⟨179, true, (108151/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 81, 43, 3, 13, 11, 72], ⟨569, true, (18347/100000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (18347/100000)⟩, ⟨179, true, (108151/1000000)⟩, ⟨567, true, (33231/200000)⟩, ⟨57, true, (257417/1000000)⟩, ⟨236, true, (174169/1000000)⟩, ⟨267, true, (3947/31250)⟩, ⟨246, true, (125049/500000)⟩, ⟨456, true, (134119/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 82, 44, 4, 92, 35, 1], ⟨679, true, (67991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 34, 45, 7, 100, 88, 44], ⟨368, true, (102907/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [60, 10, 24, 98, 16, 79, 12], ⟨579, true, (191301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 27, 96, 9, 119, 109, 106], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 28, 97, 10, 101, 99], ⟨126, true, (51221/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [61, 80, 0, 31, 101, 84, 35], ⟨467, true, (116407/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 34, 41, 94, 88, 39, 76], ⟨167, true, (6827/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 81, 43, 91, 94, 85, 18], ⟨478, true, (127319/1000000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (127319/1000000)⟩, ⟨167, true, (6827/62500)⟩, ⟨467, true, (116407/1000000)⟩, ⟨126, true, (51221/500000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (191301/1000000)⟩, ⟨368, true, (102907/1000000)⟩, ⟨679, true, (67991/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨478, true, (127319/1000000)⟩, ⟨167, true, (6827/62500)⟩, ⟨467, true, (116407/1000000)⟩, ⟨126, true, (51221/500000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (191301/1000000)⟩, ⟨368, true, (102907/1000000)⟩, ⟨679, true, (67991/500000)⟩, ⟨569, true, (18347/100000)⟩, ⟨567, true, (33231/200000)⟩, ⟨57, true, (257417/1000000)⟩, ⟨236, true, (174169/1000000)⟩, ⟨267, true, (3947/31250)⟩, ⟨246, true, (125049/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨239, true, (419567/1000000)⟩, ⟨234, true, (9401/31250)⟩, ⟨178, true, (56639/500000)⟩, ⟨469, true, (216413/1000000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (15129/100000)⟩, ⟨379, true, (133427/1000000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (127721/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (345294079971/1000000000000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 23, 25, 29, 32, 34, 36, 43, 47, 50, 51, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 110, 111, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [27, 46, 20, 0, 16, 69, 15], ⟨237, true, (91069/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [28, 47, 21, 1, 62, 7, 23], ⟨367, true, (18211/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [27, 48, 7, 50, 84, 81, 80], ⟨27, true, (56809/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [28, 49, 8, 51, 80, 78, 77], ⟨37, true, (27207/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [29, 50, 9, 52, 62, 28, 27], ⟨137, true, (206059/1000000)⟩⟩, ⟨.polynomial 46, [81, 9, 60], ⟨13, true, (200653/500000)⟩⟩, ⟨.polynomial 47, [78, 76, 14], ⟨59, true, (36947/100000)⟩⟩, ⟨.polynomial 48, [6, 73, 67], ⟨234, true, (184069/500000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (184069/500000)⟩, ⟨59, true, (36947/100000)⟩, ⟨13, true, (200653/500000)⟩, ⟨137, true, (206059/1000000)⟩, ⟨37, true, (27207/125000)⟩, ⟨27, true, (56809/500000)⟩, ⟨367, true, (18211/125000)⟩, ⟨237, true, (91069/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [19, 11, 63], ⟨123, true, (369611/1000000)⟩⟩, ⟨.polynomial 2, [20, 73, 31], ⟨239, true, (211309/500000)⟩⟩, ⟨.polynomial 49, [23, 74, 28], ⟨249, true, (559511/1000000)⟩⟩, ⟨.polynomial 50, [30, 75, 19], ⟨259, true, (109831/250000)⟩⟩, ⟨.polynomial 51, [15, 24, 13], ⟨127, true, (168989/500000)⟩⟩, ⟨.polynomial 52, [25, 77, 20], ⟨279, true, (177643/500000)⟩⟩, ⟨.polynomial 53, [74, 12, 16], ⟨346, true, (71019/200000)⟩⟩, ⟨.polynomial 54, [72, 13, 24], ⟨356, true, (404843/1000000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (404843/1000000)⟩, ⟨346, true, (71019/200000)⟩, ⟨279, true, (177643/500000)⟩, ⟨127, true, (168989/500000)⟩, ⟨259, true, (109831/250000)⟩, ⟨249, true, (559511/1000000)⟩, ⟨239, true, (211309/500000)⟩, ⟨123, true, (369611/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [73, 37, 21], ⟨359, true, (6527/15625)⟩⟩, ⟨.polynomial 55, [65, 22, 63], ⟨589, true, (377301/1000000)⟩⟩, ⟨.polynomial 8, [9, 77, 87, 80, 59], ⟨138, true, (68109/500000)⟩⟩, ⟨.polynomial 56, [88, 40, 9, 73, 57], ⟨389, true, (123989/1000000)⟩⟩, ⟨.polynomial 14, [42, 102, 84, 97, 10, 92, 62], ⟨236, true, (196741/1000000)⟩⟩, ⟨.polynomial 15, [76, 14, 68, 98, 44, 93, 64], ⟨369, true, (168197/1000000)⟩⟩, ⟨.polynomial 20, [76, 11, 68, 14, 2, 88, 57], ⟨379, true, (148187/1000000)⟩⟩, ⟨.polynomial 21, [100, 87, 7, 101, 95, 13, 55], ⟨36, true, (191581/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (191581/1000000)⟩, ⟨379, true, (148187/1000000)⟩, ⟨369, true, (168197/1000000)⟩, ⟨236, true, (196741/1000000)⟩, ⟨389, true, (123989/1000000)⟩, ⟨138, true, (68109/500000)⟩, ⟨589, true, (377301/1000000)⟩, ⟨359, true, (6527/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [86, 88, 79, 13, 9, 89, 61], ⟨146, true, (19393/100000)⟩⟩, ⟨.polynomial 57, [83, 89, 80, 13, 9, 90, 62], ⟨156, true, (48411/250000)⟩⟩, ⟨.polynomial 25, [93, 83, 13, 89, 92, 84, 66], ⟨147, true, (219849/1000000)⟩⟩, ⟨.polynomial 26, [93, 10, 13, 90, 16, 84, 67], ⟨479, true, (178971/1000000)⟩⟩, ⟨.polynomial 28, [110, 83, 100, 19, 108, 86, 72], ⟨256, true, (171351/1000000)⟩⟩, ⟨.polynomial 58, [109, 52, 93, 23, 107, 84, 68], ⟨69, true, (47683/500000)⟩⟩, ⟨.polynomial 29, [98, 25, 83, 21, 96, 88, 61], ⟨257, true, (152363/1000000)⟩⟩, ⟨.polynomial 30, [44, 54, 95, 93, 20, 86, 70], ⟨469, true, (2829/12500)⟩⟩]
def state11 : List Endpoint := [⟨469, true, (2829/12500)⟩, ⟨257, true, (152363/1000000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (171351/1000000)⟩, ⟨479, true, (178971/1000000)⟩, ⟨147, true, (219849/1000000)⟩, ⟨156, true, (48411/250000)⟩, ⟨146, true, (19393/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [3, 55, 96, 90, 20, 87, 71], ⟨569, true, (39577/200000)⟩⟩, ⟨.polynomial 59, [110, 79, 26, 87, 107, 81, 61], ⟨78, true, (180379/1000000)⟩⟩, ⟨.polynomial 60, [26, 80, 23, 88, 24, 34, 64], ⟨278, true, (21601/125000)⟩⟩, ⟨.polynomial 61, [11, 5, 13], ⟨39, true, (56893/125000)⟩⟩, ⟨.polynomial 62, [108, 40, 10], ⟨15, true, (419299/1000000)⟩⟩, ⟨.polynomial 63, [109, 7, 4], ⟨59, true, (386251/1000000)⟩⟩, ⟨.polynomial 38, [37, 7, 95], ⟨235, true, (427501/1000000)⟩⟩, ⟨.polynomial 64, [18, 42, 94], ⟨123, true, (392183/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (392183/1000000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨59, true, (386251/1000000)⟩, ⟨15, true, (419299/1000000)⟩, ⟨39, true, (56893/125000)⟩, ⟨278, true, (21601/125000)⟩, ⟨78, true, (180379/1000000)⟩, ⟨569, true, (39577/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (392183/1000000)⟩, ⟨235, true, (427501/1000000)⟩, ⟨59, true, (386251/1000000)⟩, ⟨15, true, (419299/1000000)⟩, ⟨39, true, (56893/125000)⟩, ⟨278, true, (21601/125000)⟩, ⟨78, true, (180379/1000000)⟩, ⟨569, true, (39577/200000)⟩, ⟨469, true, (2829/12500)⟩, ⟨257, true, (152363/1000000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (171351/1000000)⟩, ⟨479, true, (178971/1000000)⟩, ⟨147, true, (219849/1000000)⟩, ⟨156, true, (48411/250000)⟩, ⟨146, true, (19393/100000)⟩, ⟨36, true, (191581/1000000)⟩, ⟨379, true, (148187/1000000)⟩, ⟨369, true, (168197/1000000)⟩, ⟨236, true, (196741/1000000)⟩, ⟨138, true, (68109/500000)⟩, ⟨589, true, (377301/1000000)⟩, ⟨356, true, (404843/1000000)⟩, ⟨279, true, (177643/500000)⟩, ⟨234, true, (184069/500000)⟩, ⟨137, true, (206059/1000000)⟩, ⟨37, true, (27207/125000)⟩, ⟨27, true, (56809/500000)⟩, ⟨237, true, (91069/500000)⟩, ⟨478, true, (127319/1000000)⟩, ⟨126, true, (51221/500000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (191301/1000000)⟩, ⟨57, true, (257417/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨178, true, (56639/500000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 26, 32, 35, 36, 37, 39, 40, 43, 44, 45, 50, 54, 57, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 117, 118, 120, 121, 122, 123, 124] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [19, 75, 18], ⟨239, true, (228969/500000)⟩⟩, ⟨.polynomial 65, [78, 6, 30], ⟨248, true, (393127/1000000)⟩⟩, ⟨.polynomial 40, [13, 77, 9], ⟨259, true, (115559/250000)⟩⟩, ⟨.polynomial 42, [72, 20, 35], ⟨359, true, (54061/125000)⟩⟩, ⟨.polynomial 43, [17, 33, 39], ⟨148, true, (230223/500000)⟩⟩, ⟨.polynomial 66, [8], ⟨13, true, (419299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 75, 39, 32, 87, 42, 67], ⟨179, true, (114779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [63, 74, 38, 23, 9, 3, 68], ⟨569, true, (202557/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (202557/1000000)⟩, ⟨179, true, (114779/1000000)⟩, ⟨13, true, (419299/1000000)⟩, ⟨148, true, (230223/500000)⟩, ⟨359, true, (54061/125000)⟩, ⟨259, true, (115559/250000)⟩, ⟨248, true, (393127/1000000)⟩, ⟨239, true, (228969/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 75, 39, 24, 14, 74, 43], ⟨678, true, (55599/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [64, 23, 40, 91, 100, 10, 9], ⟨236, true, (202391/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 24, 41, 92, 100, 89, 88], ⟨246, true, (31293/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [65, 3, 21, 93, 38, 20, 34], ⟨267, true, (15327/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 84, 89, 40, 101, 97, 95], ⟨57, true, (64473/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 85, 90, 41, 24, 35, 47], ⟨567, true, (177513/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [66, 83, 23, 42, 12, 85, 78], ⟨478, true, (32517/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 82, 45, 5, 38, 32, 8], ⟨679, true, (76927/500000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (76927/500000)⟩, ⟨478, true, (32517/250000)⟩, ⟨567, true, (177513/1000000)⟩, ⟨57, true, (64473/250000)⟩, ⟨267, true, (15327/100000)⟩, ⟨246, true, (31293/125000)⟩, ⟨236, true, (202391/1000000)⟩, ⟨678, true, (55599/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 34, 91, 6, 104, 10, 97], ⟨16, true, (1333/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 32, 47, 6, 97, 88, 37], ⟨368, true, (105343/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 3, 23, 95, 15, 81, 39], ⟨579, true, (51457/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [65, 27, 94, 8, 97, 95], ⟨126, true, (102473/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [65, 34, 0, 31, 97, 85, 33], ⟨467, true, (119661/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 83, 46, 90, 112, 110, 109], ⟨27, true, (57831/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [63, 84, 47, 91, 93, 86, 17], ⟨478, true, (131987/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [63, 4, 40, 92, 90, 37, 82], ⟨167, true, (56403/500000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (56403/500000)⟩, ⟨478, true, (131987/1000000)⟩, ⟨27, true, (57831/500000)⟩, ⟨467, true, (119661/1000000)⟩, ⟨126, true, (102473/1000000)⟩, ⟨579, true, (51457/250000)⟩, ⟨368, true, (105343/1000000)⟩, ⟨16, true, (1333/10000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [63, 82, 36, 1, 48, 104, 23], ⟨237, true, (100471/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [62, 83, 6, 85, 110, 109, 29], ⟨37, true, (22057/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [63, 84, 7, 86, 96, 46, 62], ⟨137, true, (42443/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [64, 85, 8, 87, 49, 9, 45], ⟨367, true, (77627/500000)⟩⟩, ⟨.polynomial 47, [110, 38, 20], ⟨59, true, (390923/1000000)⟩⟩, ⟨.polynomial 48, [4, 106, 101], ⟨234, true, (193471/500000)⟩⟩, ⟨.polynomial 1, [20, 10, 97], ⟨123, true, (49733/125000)⟩⟩, ⟨.polynomial 2, [21, 106, 49], ⟨239, true, (115897/250000)⟩⟩]
def state16 : List Endpoint := [⟨239, true, (115897/250000)⟩, ⟨123, true, (49733/125000)⟩, ⟨234, true, (193471/500000)⟩, ⟨59, true, (390923/1000000)⟩, ⟨367, true, (77627/500000)⟩, ⟨137, true, (42443/200000)⟩, ⟨37, true, (22057/100000)⟩, ⟨237, true, (100471/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨239, true, (115897/250000)⟩, ⟨123, true, (49733/125000)⟩, ⟨234, true, (193471/500000)⟩, ⟨59, true, (390923/1000000)⟩, ⟨367, true, (77627/500000)⟩, ⟨137, true, (42443/200000)⟩, ⟨37, true, (22057/100000)⟩, ⟨237, true, (100471/500000)⟩, ⟨167, true, (56403/500000)⟩, ⟨478, true, (131987/1000000)⟩, ⟨27, true, (57831/500000)⟩, ⟨467, true, (119661/1000000)⟩, ⟨126, true, (102473/1000000)⟩, ⟨579, true, (51457/250000)⟩, ⟨16, true, (1333/10000)⟩, ⟨679, true, (76927/500000)⟩, ⟨567, true, (177513/1000000)⟩, ⟨57, true, (64473/250000)⟩, ⟨267, true, (15327/100000)⟩, ⟨246, true, (31293/125000)⟩, ⟨678, true, (55599/500000)⟩, ⟨569, true, (202557/1000000)⟩, ⟨13, true, (419299/1000000)⟩, ⟨278, true, (21601/125000)⟩, ⟨469, true, (2829/12500)⟩, ⟨256, true, (171351/1000000)⟩, ⟨379, true, (148187/1000000)⟩, ⟨369, true, (168197/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 26, 37, 40, 43, 49, 50, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 67, [69, 23, 9], ⟨248, true, (79559/200000)⟩⟩, ⟨.polynomial 49, [20, 68, 25], ⟨249, true, (8901/15625)⟩⟩, ⟨.polynomial 50, [27, 69, 23], ⟨259, true, (116727/250000)⟩⟩, ⟨.polynomial 51, [15, 21, 11], ⟨127, true, (368549/1000000)⟩⟩, ⟨.polynomial 52, [22, 71, 19], ⟨279, true, (100031/250000)⟩⟩, ⟨.polynomial 53, [69, 9, 16], ⟨346, true, (73583/200000)⟩⟩, ⟨.polynomial 54, [67, 10, 22], ⟨356, true, (425767/1000000)⟩⟩, ⟨.polynomial 4, [68, 33, 20], ⟨359, true, (89403/200000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (89403/200000)⟩, ⟨356, true, (425767/1000000)⟩, ⟨346, true, (73583/200000)⟩, ⟨279, true, (100031/250000)⟩, ⟨127, true, (368549/1000000)⟩, ⟨259, true, (116727/250000)⟩, ⟨249, true, (8901/15625)⟩, ⟨248, true, (79559/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 68, [19, 17, 28], ⟨468, true, (181423/500000)⟩⟩, ⟨.polynomial 8, [10, 72, 81, 74, 55], ⟨138, true, (140199/1000000)⟩⟩, ⟨.polynomial 56, [82, 36, 10, 68, 53], ⟨389, true, (4263/31250)⟩⟩, ⟨.polynomial 14, [38, 92, 78, 88, 11, 85, 58], ⟨236, true, (206173/1000000)⟩⟩, ⟨.polynomial 15, [71, 15, 64, 89, 41, 86, 60], ⟨369, true, (8561/50000)⟩⟩, ⟨.polynomial 69, [74, 12, 71, 84, 73, 82, 59], ⟨578, true, (11899/125000)⟩⟩, ⟨.polynomial 20, [72, 12, 65, 16, 3, 83, 54], ⟨379, true, (154019/1000000)⟩⟩, ⟨.polynomial 21, [92, 82, 8, 93, 89, 15, 52], ⟨36, true, (199651/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (199651/1000000)⟩, ⟨379, true, (154019/1000000)⟩, ⟨578, true, (11899/125000)⟩, ⟨369, true, (8561/50000)⟩, ⟨236, true, (206173/1000000)⟩, ⟨389, true, (4263/31250)⟩, ⟨138, true, (140199/1000000)⟩, ⟨468, true, (181423/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [81, 83, 75, 14, 10, 84, 58], ⟨146, true, (49257/250000)⟩⟩, ⟨.polynomial 57, [79, 84, 76, 14, 10, 85, 59], ⟨156, true, (200061/1000000)⟩⟩, ⟨.polynomial 25, [88, 79, 14, 84, 87, 80, 63], ⟨147, true, (7027/31250)⟩⟩, ⟨.polynomial 26, [88, 11, 14, 85, 17, 80, 64], ⟨479, true, (47799/250000)⟩⟩, ⟨.polynomial 28, [101, 79, 94, 21, 99, 82, 69], ⟨256, true, (43833/250000)⟩⟩, ⟨.polynomial 58, [100, 50, 88, 43, 99, 80, 65], ⟨69, true, (48951/500000)⟩⟩, ⟨.polynomial 29, [93, 27, 79, 23, 91, 84, 58], ⟨257, true, (156659/1000000)⟩⟩, ⟨.polynomial 30, [42, 52, 90, 88, 21, 82, 67], ⟨469, true, (227813/1000000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (227813/1000000)⟩, ⟨257, true, (156659/1000000)⟩, ⟨69, true, (48951/500000)⟩, ⟨256, true, (43833/250000)⟩, ⟨479, true, (47799/250000)⟩, ⟨147, true, (7027/31250)⟩, ⟨156, true, (200061/1000000)⟩, ⟨146, true, (49257/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [3, 53, 91, 86, 21, 83, 68], ⟨569, true, (10139/50000)⟩⟩, ⟨.polynomial 70, [53, 83, 16, 86, 81, 29, 56], ⟨347, true, (46883/500000)⟩⟩, ⟨.polynomial 60, [28, 77, 24, 84, 26, 35, 61], ⟨278, true, (92617/500000)⟩⟩, ⟨.polynomial 33, [89, 78, 80, 85, 56, 13, 60], ⟨178, true, (28441/250000)⟩⟩, ⟨.polynomial 61, [12, 6, 15], ⟨39, true, (468773/1000000)⟩⟩, ⟨.polynomial 62, [103, 43, 11], ⟨15, true, (426361/1000000)⟩⟩, ⟨.polynomial 63, [104, 8, 5], ⟨59, true, (196841/500000)⟩⟩, ⟨.polynomial 37, [38, 100, 5], ⟨234, true, (96927/250000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (96927/250000)⟩, ⟨59, true, (196841/500000)⟩, ⟨15, true, (426361/1000000)⟩, ⟨39, true, (468773/1000000)⟩, ⟨178, true, (28441/250000)⟩, ⟨278, true, (92617/500000)⟩, ⟨347, true, (46883/500000)⟩, ⟨569, true, (10139/50000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [39, 9, 93], ⟨235, true, (450601/1000000)⟩⟩, ⟨.polynomial 64, [21, 45, 92], ⟨123, true, (200823/500000)⟩⟩, ⟨.polynomial 39, [22, 101, 21], ⟨239, true, (470393/1000000)⟩⟩, ⟨.polynomial 65, [104, 8, 44], ⟨248, true, (410221/1000000)⟩⟩, ⟨.polynomial 40, [15, 103, 11], ⟨259, true, (58889/125000)⟩⟩, ⟨.polynomial 42, [98, 22, 50], ⟨359, true, (452847/1000000)⟩⟩, ⟨.polynomial 43, [19, 47, 10], ⟨148, true, (94123/200000)⟩⟩, ⟨.polynomial 44, [25, 52, 90], ⟨589, true, (19701/50000)⟩⟩]
def state21 : List Endpoint := [⟨589, true, (19701/50000)⟩, ⟨148, true, (94123/200000)⟩, ⟨359, true, (452847/1000000)⟩, ⟨259, true, (58889/125000)⟩, ⟨248, true, (410221/1000000)⟩, ⟨239, true, (470393/1000000)⟩, ⟨123, true, (200823/500000)⟩, ⟨235, true, (450601/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨589, true, (19701/50000)⟩, ⟨148, true, (94123/200000)⟩, ⟨359, true, (452847/1000000)⟩, ⟨259, true, (58889/125000)⟩, ⟨248, true, (410221/1000000)⟩, ⟨239, true, (470393/1000000)⟩, ⟨123, true, (200823/500000)⟩, ⟨235, true, (450601/1000000)⟩, ⟨234, true, (96927/250000)⟩, ⟨59, true, (196841/500000)⟩, ⟨15, true, (426361/1000000)⟩, ⟨39, true, (468773/1000000)⟩, ⟨278, true, (92617/500000)⟩, ⟨347, true, (46883/500000)⟩, ⟨469, true, (227813/1000000)⟩, ⟨257, true, (156659/1000000)⟩, ⟨69, true, (48951/500000)⟩, ⟨256, true, (43833/250000)⟩, ⟨479, true, (47799/250000)⟩, ⟨147, true, (7027/31250)⟩, ⟨156, true, (200061/1000000)⟩, ⟨146, true, (49257/250000)⟩, ⟨36, true, (199651/1000000)⟩, ⟨379, true, (154019/1000000)⟩, ⟨578, true, (11899/125000)⟩, ⟨369, true, (8561/50000)⟩, ⟨138, true, (140199/1000000)⟩, ⟨356, true, (425767/1000000)⟩, ⟨279, true, (100031/250000)⟩, ⟨137, true, (42443/200000)⟩, ⟨37, true, (22057/100000)⟩, ⟨237, true, (100471/500000)⟩, ⟨27, true, (57831/500000)⟩, ⟨126, true, (102473/1000000)⟩, ⟨16, true, (1333/10000)⟩, ⟨57, true, (64473/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 33, 35, 45, 46, 47, 50, 52, 54, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 66, [10], ⟨13, true, (426361/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 70, 36, 31, 81, 38, 62], ⟨179, true, (114819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [59, 69, 36, 24, 11, 4, 63], ⟨569, true, (13003/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [59, 23, 37, 84, 93, 10, 9], ⟨236, true, (208717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [60, 24, 38, 85, 93, 82, 81], ⟨246, true, (250349/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [60, 2, 21, 86, 37, 20, 33], ⟨267, true, (161827/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 19, 82, 37, 94, 90, 88], ⟨57, true, (258161/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 20, 83, 38, 24, 34, 43], ⟨567, true, (18107/100000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (18107/100000)⟩, ⟨57, true, (258161/1000000)⟩, ⟨267, true, (161827/1000000)⟩, ⟨246, true, (250349/1000000)⟩, ⟨236, true, (208717/1000000)⟩, ⟨569, true, (13003/62500)⟩, ⟨179, true, (114819/1000000)⟩, ⟨13, true, (426361/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [61, 77, 23, 39, 12, 79, 72], ⟨478, true, (132179/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 76, 42, 5, 37, 32, 7], ⟨679, true, (40277/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 35, 84, 6, 97, 9, 90], ⟨16, true, (33543/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [61, 36, 85, 7, 23, 77, 70], ⟨678, true, (28493/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 33, 45, 7, 91, 83, 38], ⟨368, true, (106481/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [61, 4, 25, 89, 16, 76, 13], ⟨579, true, (211143/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [60, 34, 47, 31, 90, 79, 33], ⟨467, true, (121359/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 77, 44, 84, 105, 103, 102], ⟨27, true, (116339/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (116339/1000000)⟩, ⟨467, true, (121359/1000000)⟩, ⟨579, true, (211143/1000000)⟩, ⟨368, true, (106481/1000000)⟩, ⟨678, true, (28493/250000)⟩, ⟨16, true, (33543/250000)⟩, ⟨679, true, (40277/250000)⟩, ⟨478, true, (132179/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 78, 45, 85, 87, 80, 17], ⟨478, true, (66533/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [58, 3, 40, 86, 84, 37, 77], ⟨167, true, (57449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [58, 77, 36, 1, 26, 97, 23], ⟨237, true, (12913/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [57, 78, 5, 43, 103, 102, 30], ⟨37, true, (55917/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [58, 79, 6, 44, 90, 46, 57], ⟨137, true, (215187/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 80, 7, 45, 48, 8, 46], ⟨367, true, (159587/1000000)⟩⟩, ⟨.polynomial 46, [44, 11, 89], ⟨13, true, (426823/1000000)⟩⟩, ⟨.polynomial 47, [104, 39, 20], ⟨59, true, (7979/20000)⟩⟩]
def state24 : List Endpoint := [⟨59, true, (7979/20000)⟩, ⟨13, true, (426823/1000000)⟩, ⟨367, true, (159587/1000000)⟩, ⟨137, true, (215187/1000000)⟩, ⟨37, true, (55917/250000)⟩, ⟨237, true, (12913/62500)⟩, ⟨167, true, (57449/500000)⟩, ⟨478, true, (66533/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨59, true, (7979/20000)⟩, ⟨13, true, (426823/1000000)⟩, ⟨367, true, (159587/1000000)⟩, ⟨137, true, (215187/1000000)⟩, ⟨37, true, (55917/250000)⟩, ⟨237, true, (12913/62500)⟩, ⟨167, true, (57449/500000)⟩, ⟨478, true, (66533/500000)⟩, ⟨27, true, (116339/1000000)⟩, ⟨467, true, (121359/1000000)⟩, ⟨579, true, (211143/1000000)⟩, ⟨678, true, (28493/250000)⟩, ⟨16, true, (33543/250000)⟩, ⟨679, true, (40277/250000)⟩, ⟨567, true, (18107/100000)⟩, ⟨57, true, (258161/1000000)⟩, ⟨267, true, (161827/1000000)⟩, ⟨246, true, (250349/1000000)⟩, ⟨236, true, (208717/1000000)⟩, ⟨569, true, (13003/62500)⟩, ⟨278, true, (92617/500000)⟩, ⟨347, true, (46883/500000)⟩, ⟨469, true, (227813/1000000)⟩, ⟨256, true, (43833/250000)⟩, ⟨379, true, (154019/1000000)⟩, ⟨369, true, (8561/50000)⟩, ⟨126, true, (102473/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 36, 37, 38, 41, 47, 49, 57, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [5, 67, 21], ⟨234, true, (196687/500000)⟩⟩, ⟨.polynomial 1, [19, 27, 59], ⟨123, true, (40419/100000)⟩⟩, ⟨.polynomial 2, [20, 67, 27], ⟨239, true, (472937/1000000)⟩⟩, ⟨.polynomial 67, [70, 23, 10], ⟨248, true, (4113/10000)⟩⟩, ⟨.polynomial 49, [21, 69, 26], ⟨249, true, (285581/500000)⟩⟩, ⟨.polynomial 50, [28, 70, 24], ⟨259, true, (23819/50000)⟩⟩, ⟨.polynomial 51, [32, 22, 12], ⟨127, true, (189599/500000)⟩⟩, ⟨.polynomial 52, [23, 72, 20], ⟨279, true, (83187/200000)⟩⟩]
def state25 : List Endpoint := [⟨279, true, (83187/200000)⟩, ⟨127, true, (189599/500000)⟩, ⟨259, true, (23819/50000)⟩, ⟨249, true, (285581/500000)⟩, ⟨248, true, (4113/10000)⟩, ⟨239, true, (472937/1000000)⟩, ⟨123, true, (40419/100000)⟩, ⟨234, true, (196687/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [29, 10, 17], ⟨346, true, (46839/125000)⟩⟩, ⟨.polynomial 54, [69, 11, 23], ⟨356, true, (433657/1000000)⟩⟩, ⟨.polynomial 4, [70, 34, 20], ⟨359, true, (229081/500000)⟩⟩, ⟨.polynomial 68, [20, 18, 22], ⟨468, true, (368397/1000000)⟩⟩, ⟨.polynomial 8, [10, 74, 82, 75, 57], ⟨138, true, (14109/100000)⟩⟩, ⟨.polynomial 56, [83, 37, 10, 70, 55], ⟨389, true, (139801/1000000)⟩⟩, ⟨.polynomial 15, [72, 14, 65, 89, 42, 86, 61], ⟨369, true, (172351/1000000)⟩⟩, ⟨.polynomial 69, [75, 11, 72, 84, 74, 82, 60], ⟨578, true, (19419/200000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (19419/200000)⟩, ⟨369, true, (172351/1000000)⟩, ⟨389, true, (139801/1000000)⟩, ⟨138, true, (14109/100000)⟩, ⟨468, true, (368397/1000000)⟩, ⟨359, true, (229081/500000)⟩, ⟨356, true, (433657/1000000)⟩, ⟨346, true, (46839/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 20, [73, 11, 66, 15, 2, 83, 55], ⟨379, true, (155613/1000000)⟩⟩, ⟨.polynomial 21, [92, 82, 7, 93, 89, 14, 53], ⟨36, true, (201941/1000000)⟩⟩, ⟨.polynomial 22, [81, 83, 76, 13, 9, 84, 59], ⟨146, true, (198191/1000000)⟩⟩, ⟨.polynomial 57, [80, 84, 77, 13, 9, 85, 60], ⟨156, true, (101183/500000)⟩⟩, ⟨.polynomial 25, [88, 80, 13, 84, 87, 81, 64], ⟨147, true, (22661/100000)⟩⟩, ⟨.polynomial 26, [88, 10, 13, 85, 16, 81, 65], ⟨479, true, (195351/1000000)⟩⟩, ⟨.polynomial 28, [101, 80, 94, 20, 99, 83, 70], ⟨256, true, (176223/1000000)⟩⟩, ⟨.polynomial 58, [100, 51, 88, 24, 99, 81, 66], ⟨69, true, (49481/500000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (49481/500000)⟩, ⟨256, true, (176223/1000000)⟩, ⟨479, true, (195351/1000000)⟩, ⟨147, true, (22661/100000)⟩, ⟨156, true, (101183/500000)⟩, ⟨146, true, (198191/1000000)⟩, ⟨36, true, (201941/1000000)⟩, ⟨379, true, (155613/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 29, [93, 27, 80, 22, 91, 85, 59], ⟨257, true, (39489/250000)⟩⟩, ⟨.polynomial 30, [42, 53, 90, 88, 20, 83, 68], ⟨469, true, (114013/500000)⟩⟩, ⟨.polynomial 70, [53, 83, 14, 86, 81, 28, 56], ⟨347, true, (95187/1000000)⟩⟩, ⟨.polynomial 60, [26, 77, 22, 84, 24, 34, 61], ⟨278, true, (23537/125000)⟩⟩, ⟨.polynomial 61, [10, 4, 13], ⟨39, true, (236627/500000)⟩⟩, ⟨.polynomial 62, [101, 41, 9], ⟨15, true, (214769/500000)⟩⟩, ⟨.polynomial 63, [102, 6, 49], ⟨59, true, (40001/100000)⟩⟩, ⟨.polynomial 37, [36, 98, 4], ⟨234, true, (78959/200000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (78959/200000)⟩, ⟨59, true, (40001/100000)⟩, ⟨15, true, (214769/500000)⟩, ⟨39, true, (236627/500000)⟩, ⟨278, true, (23537/125000)⟩, ⟨347, true, (95187/1000000)⟩, ⟨469, true, (114013/500000)⟩, ⟨257, true, (39489/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 38, [37, 7, 92], ⟨235, true, (114391/250000)⟩⟩, ⟨.polynomial 39, [51, 98, 18], ⟨239, true, (118517/250000)⟩⟩, ⟨.polynomial 40, [11, 99, 53], ⟨259, true, (477271/1000000)⟩⟩, ⟨.polynomial 42, [95, 18, 45], ⟨359, true, (114939/250000)⟩⟩, ⟨.polynomial 71, [43, 14, 86], ⟨489, true, (421417/1000000)⟩⟩, ⟨.polynomial 44, [21, 47, 87], ⟨589, true, (200619/500000)⟩⟩, ⟨.polynomial 66, [8], ⟨13, true, (214769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [88, 99, 54, 43, 110, 67, 91], ⟨179, true, (57421/500000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (57421/500000)⟩, ⟨13, true, (214769/500000)⟩, ⟨589, true, (200619/500000)⟩, ⟨489, true, (421417/1000000)⟩, ⟨359, true, (114939/250000)⟩, ⟨259, true, (477271/1000000)⟩, ⟨239, true, (118517/250000)⟩, ⟨235, true, (114391/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨179, true, (57421/500000)⟩, ⟨13, true, (214769/500000)⟩, ⟨589, true, (200619/500000)⟩, ⟨489, true, (421417/1000000)⟩, ⟨359, true, (114939/250000)⟩, ⟨259, true, (477271/1000000)⟩, ⟨239, true, (118517/250000)⟩, ⟨235, true, (114391/250000)⟩, ⟨234, true, (78959/200000)⟩, ⟨59, true, (40001/100000)⟩, ⟨39, true, (236627/500000)⟩, ⟨278, true, (23537/125000)⟩, ⟨347, true, (95187/1000000)⟩, ⟨469, true, (114013/500000)⟩, ⟨257, true, (39489/250000)⟩, ⟨69, true, (49481/500000)⟩, ⟨256, true, (176223/1000000)⟩, ⟨479, true, (195351/1000000)⟩, ⟨147, true, (22661/100000)⟩, ⟨156, true, (101183/500000)⟩, ⟨146, true, (198191/1000000)⟩, ⟨36, true, (201941/1000000)⟩, ⟨379, true, (155613/1000000)⟩, ⟨578, true, (19419/200000)⟩, ⟨369, true, (172351/1000000)⟩, ⟨138, true, (14109/100000)⟩, ⟨356, true, (433657/1000000)⟩, ⟨279, true, (83187/200000)⟩, ⟨123, true, (40419/100000)⟩, ⟨137, true, (215187/1000000)⟩, ⟨237, true, (12913/62500)⟩, ⟨478, true, (66533/500000)⟩, ⟨27, true, (116339/1000000)⟩, ⟨16, true, (33543/250000)⟩, ⟨126, true, (102473/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 32, 38, 43, 45, 47, 48, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [56, 66, 33, 21, 9, 4, 60], ⟨569, true, (10541/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [56, 20, 34, 81, 90, 8, 29], ⟨236, true, (210963/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 21, 35, 82, 90, 79, 78], ⟨246, true, (62589/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [57, 2, 18, 83, 35, 17, 30], ⟨267, true, (32959/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [57, 16, 79, 34, 91, 87, 85], ⟨57, true, (129121/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [58, 17, 80, 35, 21, 31, 40], ⟨567, true, (182399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [57, 72, 40, 4, 33, 28, 6], ⟨679, true, (163599/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 31, 80, 5, 93, 8, 86], ⟨16, true, (26913/200000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (26913/200000)⟩, ⟨679, true, (163599/1000000)⟩, ⟨567, true, (182399/1000000)⟩, ⟨57, true, (129121/500000)⟩, ⟨267, true, (32959/200000)⟩, ⟨246, true, (62589/250000)⟩, ⟨236, true, (210963/1000000)⟩, ⟨569, true, (10541/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [57, 32, 81, 6, 19, 73, 66], ⟨678, true, (28703/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 29, 43, 6, 87, 79, 34], ⟨368, true, (6671/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [57, 41, 21, 85, 15, 72, 12], ⟨579, true, (21391/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 24, 84, 8, 87, 85], ⟨126, true, (51237/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [57, 31, 0, 28, 87, 76, 30], ⟨467, true, (3047/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 74, 42, 81, 102, 100, 99], ⟨27, true, (58333/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [54, 3, 36, 82, 84, 77, 17], ⟨478, true, (66781/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [55, 4, 37, 83, 81, 34, 74], ⟨167, true, (115601/1000000)⟩⟩]
def state31 : List Endpoint := [⟨167, true, (115601/1000000)⟩, ⟨478, true, (66781/500000)⟩, ⟨27, true, (58333/500000)⟩, ⟨467, true, (3047/25000)⟩, ⟨126, true, (51237/500000)⟩, ⟨579, true, (21391/100000)⟩, ⟨368, true, (6671/62500)⟩, ⟨678, true, (28703/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [55, 74, 33, 1, 24, 94, 22], ⟨237, true, (41713/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [54, 75, 6, 40, 100, 99, 27], ⟨37, true, (225371/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 76, 7, 41, 87, 43, 54], ⟨137, true, (215903/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 77, 8, 42, 45, 9, 43], ⟨367, true, (80601/500000)⟩⟩, ⟨.polynomial 72, [100, 12, 39], ⟨15, true, (429931/1000000)⟩⟩, ⟨.polynomial 47, [101, 36, 20], ⟨59, true, (201391/500000)⟩⟩, ⟨.polynomial 48, [5, 97, 34], ⟨234, true, (24797/62500)⟩⟩, ⟨.polynomial 1, [21, 11, 89], ⟨123, true, (406437/1000000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (406437/1000000)⟩, ⟨234, true, (24797/62500)⟩, ⟨59, true, (201391/500000)⟩, ⟨15, true, (429931/1000000)⟩, ⟨367, true, (80601/500000)⟩, ⟨137, true, (215903/1000000)⟩, ⟨37, true, (225371/1000000)⟩, ⟨237, true, (41713/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 2, [22, 97, 48], ⟨239, true, (238157/500000)⟩⟩, ⟨.polynomial 67, [100, 36, 10], ⟨248, true, (207429/500000)⟩⟩, ⟨.polynomial 49, [23, 99, 39], ⟨249, true, (285691/500000)⟩⟩, ⟨.polynomial 50, [43, 100, 26], ⟨259, true, (480043/1000000)⟩⟩, ⟨.polynomial 51, [16, 24, 12], ⟨127, true, (38287/100000)⟩⟩, ⟨.polynomial 52, [25, 102, 22], ⟨279, true, (210697/500000)⟩⟩, ⟨.polynomial 53, [42, 10, 17], ⟨346, true, (378269/1000000)⟩⟩, ⟨.polynomial 54, [99, 11, 25], ⟨356, true, (436601/1000000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (436601/1000000)⟩, ⟨346, true, (378269/1000000)⟩, ⟨279, true, (210697/500000)⟩, ⟨127, true, (38287/100000)⟩, ⟨259, true, (480043/1000000)⟩, ⟨249, true, (285691/500000)⟩, ⟨248, true, (207429/500000)⟩, ⟨239, true, (238157/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨356, true, (436601/1000000)⟩, ⟨346, true, (378269/1000000)⟩, ⟨279, true, (210697/500000)⟩, ⟨127, true, (38287/100000)⟩, ⟨259, true, (480043/1000000)⟩, ⟨249, true, (285691/500000)⟩, ⟨248, true, (207429/500000)⟩, ⟨239, true, (238157/500000)⟩, ⟨123, true, (406437/1000000)⟩, ⟨234, true, (24797/62500)⟩, ⟨59, true, (201391/500000)⟩, ⟨15, true, (429931/1000000)⟩, ⟨367, true, (80601/500000)⟩, ⟨137, true, (215903/1000000)⟩, ⟨37, true, (225371/1000000)⟩, ⟨237, true, (41713/200000)⟩, ⟨478, true, (66781/500000)⟩, ⟨27, true, (58333/500000)⟩, ⟨467, true, (3047/25000)⟩, ⟨579, true, (21391/100000)⟩, ⟨678, true, (28703/250000)⟩, ⟨16, true, (26913/200000)⟩, ⟨57, true, (129121/500000)⟩, ⟨246, true, (62589/250000)⟩, ⟨236, true, (210963/1000000)⟩, ⟨569, true, (10541/50000)⟩, ⟨13, true, (214769/500000)⟩, ⟨379, true, (155613/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 27, 29, 30, 31, 33, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [61, 27, 19], ⟨359, true, (462523/1000000)⟩⟩, ⟨.polynomial 68, [19, 17, 21], ⟨468, true, (185127/500000)⟩⟩, ⟨.polynomial 8, [10, 65, 73, 66, 48], ⟨138, true, (141407/1000000)⟩⟩, ⟨.polynomial 56, [74, 30, 10, 61, 46], ⟨389, true, (14091/100000)⟩⟩, ⟨.polynomial 73, [56, 84, 70, 15, 71, 77, 51], ⟨126, true, (102533/1000000)⟩⟩, ⟨.polynomial 15, [64, 15, 57, 81, 34, 78, 53], ⟨369, true, (172891/1000000)⟩⟩, ⟨.polynomial 69, [67, 12, 64, 76, 66, 74, 52], ⟨578, true, (24399/250000)⟩⟩, ⟨.polynomial 20, [65, 12, 58, 16, 3, 75, 47], ⟨379, true, (39069/250000)⟩⟩]
def state34 : List Endpoint := [⟨379, true, (39069/250000)⟩, ⟨578, true, (24399/250000)⟩, ⟨369, true, (172891/1000000)⟩, ⟨126, true, (102533/1000000)⟩, ⟨389, true, (14091/100000)⟩, ⟨138, true, (141407/1000000)⟩, ⟨468, true, (185127/500000)⟩, ⟨359, true, (462523/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 21, [84, 74, 8, 85, 81, 15, 45], ⟨36, true, (202781/1000000)⟩⟩, ⟨.polynomial 22, [73, 75, 68, 14, 10, 76, 51], ⟨146, true, (19873/100000)⟩⟩, ⟨.polynomial 57, [72, 76, 69, 14, 10, 77, 52], ⟨156, true, (101621/500000)⟩⟩, ⟨.polynomial 25, [80, 72, 14, 76, 79, 73, 56], ⟨147, true, (227213/1000000)⟩⟩, ⟨.polynomial 26, [80, 11, 14, 77, 17, 73, 57], ⟨479, true, (196813/1000000)⟩⟩, ⟨.polynomial 28, [93, 72, 86, 21, 91, 75, 62], ⟨256, true, (8827/50000)⟩⟩, ⟨.polynomial 58, [92, 43, 80, 40, 91, 73, 58], ⟨69, true, (6209/62500)⟩⟩, ⟨.polynomial 29, [85, 28, 72, 23, 83, 77, 51], ⟨257, true, (79173/500000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (79173/500000)⟩, ⟨69, true, (6209/62500)⟩, ⟨256, true, (8827/50000)⟩, ⟨479, true, (196813/1000000)⟩, ⟨147, true, (227213/1000000)⟩, ⟨156, true, (101621/500000)⟩, ⟨146, true, (19873/100000)⟩, ⟨36, true, (202781/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 30, [39, 45, 82, 80, 21, 75, 60], ⟨469, true, (114029/500000)⟩⟩, ⟨.polynomial 70, [45, 75, 15, 78, 73, 29, 48], ⟨347, true, (95687/1000000)⟩⟩, ⟨.polynomial 60, [27, 69, 23, 76, 25, 34, 53], ⟨278, true, (37911/200000)⟩⟩, ⟨.polynomial 61, [10, 4, 13], ⟨39, true, (59377/125000)⟩⟩, ⟨.polynomial 62, [93, 41, 9], ⟨15, true, (430807/1000000)⟩⟩, ⟨.polynomial 63, [94, 6, 46], ⟨59, true, (100791/250000)⟩⟩, ⟨.polynomial 37, [37, 90, 4], ⟨234, true, (99313/250000)⟩⟩, ⟨.polynomial 38, [38, 7, 84], ⟨235, true, (459911/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (459911/1000000)⟩, ⟨234, true, (99313/250000)⟩, ⟨59, true, (100791/250000)⟩, ⟨15, true, (430807/1000000)⟩, ⟨39, true, (59377/125000)⟩, ⟨278, true, (37911/200000)⟩, ⟨347, true, (95687/1000000)⟩, ⟨469, true, (114029/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 64, [48, 19, 83], ⟨123, true, (12703/31250)⟩⟩, ⟨.polynomial 39, [49, 91, 19], ⟨239, true, (238427/500000)⟩⟩, ⟨.polynomial 40, [12, 92, 51], ⟨259, true, (12009/25000)⟩⟩, ⟨.polynomial 42, [88, 19, 46], ⟨359, true, (231593/500000)⟩⟩, ⟨.polynomial 71, [44, 15, 79], ⟨489, true, (3387/8000)⟩⟩, ⟨.polynomial 44, [22, 48, 80], ⟨589, true, (202253/500000)⟩⟩, ⟨.polynomial 66, [9], ⟨13, true, (430807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 92, 53, 45, 103, 60, 84], ⟨179, true, (114849/1000000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (114849/1000000)⟩, ⟨13, true, (430807/1000000)⟩, ⟨589, true, (202253/500000)⟩, ⟨489, true, (3387/8000)⟩, ⟨359, true, (231593/500000)⟩, ⟨259, true, (12009/25000)⟩, ⟨239, true, (238427/500000)⟩, ⟨123, true, (12703/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [81, 91, 53, 23, 10, 4, 85], ⟨569, true, (106091/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [81, 22, 54, 106, 115, 9, 8], ⟨236, true, (13249/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [82, 23, 55, 107, 115, 104, 103], ⟨246, true, (250359/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [82, 2, 20, 108, 52, 19, 37], ⟨267, true, (165879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [82, 18, 104, 51, 116, 112, 110], ⟨57, true, (25827/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [83, 19, 105, 52, 23, 37, 65], ⟨567, true, (45723/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [82, 97, 33, 4, 40, 30, 6], ⟨679, true, (514/3125)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 33, 105, 5, 118, 8, 111], ⟨16, true, (134721/1000000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (134721/1000000)⟩, ⟨679, true, (514/3125)⟩, ⟨567, true, (45723/250000)⟩, ⟨57, true, (25827/100000)⟩, ⟨267, true, (165879/1000000)⟩, ⟨246, true, (250359/1000000)⟩, ⟨236, true, (13249/62500)⟩, ⟨569, true, (106091/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨16, true, (134721/1000000)⟩, ⟨679, true, (514/3125)⟩, ⟨567, true, (45723/250000)⟩, ⟨57, true, (25827/100000)⟩, ⟨267, true, (165879/1000000)⟩, ⟨246, true, (250359/1000000)⟩, ⟨236, true, (13249/62500)⟩, ⟨569, true, (106091/500000)⟩, ⟨13, true, (430807/1000000)⟩, ⟨589, true, (202253/500000)⟩, ⟨489, true, (3387/8000)⟩, ⟨259, true, (12009/25000)⟩, ⟨239, true, (238427/500000)⟩, ⟨234, true, (99313/250000)⟩, ⟨39, true, (59377/125000)⟩, ⟨278, true, (37911/200000)⟩, ⟨347, true, (95687/1000000)⟩, ⟨469, true, (114029/500000)⟩, ⟨69, true, (6209/62500)⟩, ⟨256, true, (8827/50000)⟩, ⟨479, true, (196813/1000000)⟩, ⟨147, true, (227213/1000000)⟩, ⟨156, true, (101621/500000)⟩, ⟨146, true, (19873/100000)⟩, ⟨379, true, (39069/250000)⟩, ⟨578, true, (24399/250000)⟩, ⟨369, true, (172891/1000000)⟩, ⟨126, true, (102533/1000000)⟩, ⟨138, true, (141407/1000000)⟩, ⟨356, true, (436601/1000000)⟩, ⟨137, true, (215903/1000000)⟩, ⟨478, true, (66781/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 37, 40, 53, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [46, 26, 70, 6, 15, 62, 55], ⟨678, true, (115169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 24, 28, 6, 76, 68, 29], ⟨368, true, (53413/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [46, 33, 17, 74, 13, 61, 11], ⟨579, true, (53821/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [45, 25, 30, 22, 75, 64, 24], ⟨467, true, (122063/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 62, 34, 69, 90, 88, 87], ⟨27, true, (23349/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [42, 2, 29, 70, 72, 65, 15], ⟨478, true, (133803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [43, 3, 30, 71, 69, 28, 62], ⟨167, true, (115879/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [43, 62, 27, 1, 20, 82, 19], ⟨237, true, (209579/1000000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (209579/1000000)⟩, ⟨167, true, (115879/1000000)⟩, ⟨478, true, (133803/1000000)⟩, ⟨27, true, (23349/200000)⟩, ⟨467, true, (122063/1000000)⟩, ⟨579, true, (53821/250000)⟩, ⟨368, true, (53413/500000)⟩, ⟨678, true, (115169/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [42, 63, 5, 33, 88, 87, 22], ⟨37, true, (56477/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 64, 6, 34, 75, 37, 42], ⟨137, true, (4323/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 65, 7, 35, 39, 8, 36], ⟨367, true, (161799/1000000)⟩⟩, ⟨.polynomial 72, [88, 11, 33], ⟨15, true, (430963/1000000)⟩⟩, ⟨.polynomial 47, [89, 30, 19], ⟨59, true, (202263/500000)⟩⟩, ⟨.polynomial 48, [5, 85, 29], ⟨234, true, (199133/500000)⟩⟩, ⟨.polynomial 1, [20, 41, 77], ⟨123, true, (407517/1000000)⟩⟩, ⟨.polynomial 2, [21, 85, 41], ⟨239, true, (3823/8000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (3823/8000)⟩, ⟨123, true, (407517/1000000)⟩, ⟨234, true, (199133/500000)⟩, ⟨59, true, (202263/500000)⟩, ⟨15, true, (430963/1000000)⟩, ⟨367, true, (161799/1000000)⟩, ⟨137, true, (4323/20000)⟩, ⟨37, true, (56477/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 67, [88, 31, 10], ⟨248, true, (208179/500000)⟩⟩, ⟨.polynomial 49, [22, 87, 34], ⟨249, true, (571417/1000000)⟩⟩, ⟨.polynomial 50, [37, 88, 25], ⟨259, true, (240861/500000)⟩⟩, ⟨.polynomial 51, [46, 23, 12], ⟨127, true, (384291/1000000)⟩⟩, ⟨.polynomial 52, [24, 90, 21], ⟨279, true, (423359/1000000)⟩⟩, ⟨.polynomial 53, [37, 10, 17], ⟨346, true, (379549/1000000)⟩⟩, ⟨.polynomial 54, [87, 11, 24], ⟨356, true, (437691/1000000)⟩⟩, ⟨.polynomial 4, [88, 47, 20], ⟨359, true, (5807/12500)⟩⟩]
def state41 : List Endpoint := [⟨359, true, (5807/12500)⟩, ⟨356, true, (437691/1000000)⟩, ⟨346, true, (379549/1000000)⟩, ⟨279, true, (423359/1000000)⟩, ⟨127, true, (384291/1000000)⟩, ⟨259, true, (240861/500000)⟩, ⟨249, true, (571417/1000000)⟩, ⟨248, true, (208179/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [20, 18, 23], ⟨468, true, (74207/200000)⟩⟩, ⟨.polynomial 8, [10, 92, 100, 93, 75], ⟨138, true, (141559/1000000)⟩⟩, ⟨.polynomial 56, [101, 50, 10, 88, 73], ⟨389, true, (70703/500000)⟩⟩, ⟨.polynomial 73, [83, 111, 97, 15, 98, 104, 78], ⟨126, true, (102679/1000000)⟩⟩, ⟨.polynomial 15, [91, 15, 84, 108, 61, 105, 80], ⟨369, true, (173137/1000000)⟩⟩, ⟨.polynomial 69, [94, 12, 91, 103, 93, 101, 79], ⟨578, true, (97807/1000000)⟩⟩, ⟨.polynomial 20, [92, 12, 85, 16, 3, 102, 74], ⟨379, true, (31313/200000)⟩⟩, ⟨.polynomial 21, [111, 101, 8, 112, 108, 15, 72], ⟨36, true, (203131/1000000)⟩⟩]
def state42 : List Endpoint := [⟨36, true, (203131/1000000)⟩, ⟨379, true, (31313/200000)⟩, ⟨578, true, (97807/1000000)⟩, ⟨369, true, (173137/1000000)⟩, ⟨126, true, (102679/1000000)⟩, ⟨389, true, (70703/500000)⟩, ⟨138, true, (141559/1000000)⟩, ⟨468, true, (74207/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨36, true, (203131/1000000)⟩, ⟨379, true, (31313/200000)⟩, ⟨578, true, (97807/1000000)⟩, ⟨369, true, (173137/1000000)⟩, ⟨126, true, (102679/1000000)⟩, ⟨138, true, (141559/1000000)⟩, ⟨468, true, (74207/200000)⟩, ⟨359, true, (5807/12500)⟩, ⟨356, true, (437691/1000000)⟩, ⟨346, true, (379549/1000000)⟩, ⟨279, true, (423359/1000000)⟩, ⟨127, true, (384291/1000000)⟩, ⟨259, true, (240861/500000)⟩, ⟨249, true, (571417/1000000)⟩, ⟨239, true, (3823/8000)⟩, ⟨123, true, (407517/1000000)⟩, ⟨234, true, (199133/500000)⟩, ⟨367, true, (161799/1000000)⟩, ⟨137, true, (4323/20000)⟩, ⟨37, true, (56477/250000)⟩, ⟨237, true, (209579/1000000)⟩, ⟨478, true, (133803/1000000)⟩, ⟨27, true, (23349/200000)⟩, ⟨579, true, (53821/250000)⟩, ⟨16, true, (134721/1000000)⟩, ⟨57, true, (25827/100000)⟩, ⟨246, true, (250359/1000000)⟩, ⟨236, true, (13249/62500)⟩, ⟨569, true, (106091/500000)⟩, ⟨13, true, (430807/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 26, 27, 29, 32, 35, 37, 38, 39, 40, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [66, 68, 61, 13, 9, 69, 44], ⟨146, true, (99459/500000)⟩⟩, ⟨.polynomial 57, [65, 69, 62, 13, 9, 70, 45], ⟨156, true, (101803/500000)⟩⟩, ⟨.polynomial 25, [73, 65, 13, 69, 72, 66, 49], ⟨147, true, (113723/500000)⟩⟩, ⟨.polynomial 26, [73, 10, 13, 70, 16, 66, 50], ⟨479, true, (197391/1000000)⟩⟩, ⟨.polynomial 28, [86, 65, 79, 19, 84, 68, 55], ⟨256, true, (44173/250000)⟩⟩, ⟨.polynomial 58, [85, 36, 73, 34, 84, 66, 51], ⟨69, true, (99523/1000000)⟩⟩, ⟨.polynomial 29, [78, 24, 65, 21, 76, 70, 44], ⟨257, true, (9907/62500)⟩⟩, ⟨.polynomial 30, [33, 38, 75, 73, 20, 68, 53], ⟨469, true, (7127/31250)⟩⟩]
def state43 : List Endpoint := [⟨469, true, (7127/31250)⟩, ⟨257, true, (9907/62500)⟩, ⟨69, true, (99523/1000000)⟩, ⟨256, true, (44173/250000)⟩, ⟨479, true, (197391/1000000)⟩, ⟨147, true, (113723/500000)⟩, ⟨156, true, (101803/500000)⟩, ⟨146, true, (99459/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 70, [38, 68, 14, 71, 66, 25, 41], ⟨347, true, (19177/200000)⟩⟩, ⟨.polynomial 60, [25, 62, 22, 69, 23, 30, 46], ⟨278, true, (47533/250000)⟩⟩, ⟨.polynomial 61, [10, 4, 13], ⟨39, true, (475791/1000000)⟩⟩, ⟨.polynomial 62, [86, 35, 9], ⟨15, true, (431327/1000000)⟩⟩, ⟨.polynomial 63, [87, 6, 40], ⟨59, true, (80941/200000)⟩⟩, ⟨.polynomial 37, [33, 83, 4], ⟨234, true, (6226/15625)⟩⟩, ⟨.polynomial 38, [34, 7, 77], ⟨235, true, (461091/1000000)⟩⟩, ⟨.polynomial 64, [42, 19, 76], ⟨123, true, (407663/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (407663/1000000)⟩, ⟨235, true, (461091/1000000)⟩, ⟨234, true, (6226/15625)⟩, ⟨59, true, (80941/200000)⟩, ⟨15, true, (431327/1000000)⟩, ⟨39, true, (475791/1000000)⟩, ⟨278, true, (47533/250000)⟩, ⟨347, true, (19177/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 39, [43, 84, 19], ⟨239, true, (478121/1000000)⟩⟩, ⟨.polynomial 40, [12, 85, 45], ⟨259, true, (240937/500000)⟩⟩, ⟨.polynomial 42, [81, 19, 41], ⟨359, true, (464849/1000000)⟩⟩, ⟨.polynomial 71, [40, 15, 72], ⟨489, true, (212097/500000)⟩⟩, ⟨.polynomial 44, [22, 43, 73], ⟨589, true, (406091/1000000)⟩⟩, ⟨.polynomial 66, [9], ⟨13, true, (431327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 85, 47, 41, 96, 53, 77], ⟨179, true, (114851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [74, 84, 47, 23, 10, 4, 78], ⟨569, true, (106413/500000)⟩⟩]
def state45 : List Endpoint := [⟨569, true, (106413/500000)⟩, ⟨179, true, (114851/1000000)⟩, ⟨13, true, (431327/1000000)⟩, ⟨589, true, (406091/1000000)⟩, ⟨489, true, (212097/500000)⟩, ⟨359, true, (464849/1000000)⟩, ⟨259, true, (240937/500000)⟩, ⟨239, true, (478121/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [74, 22, 48, 99, 108, 9, 8], ⟨236, true, (53119/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [75, 23, 49, 100, 108, 97, 96], ⟨246, true, (6259/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [75, 2, 20, 101, 48, 19, 36], ⟨267, true, (20781/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [75, 18, 97, 47, 109, 105, 103], ⟨57, true, (64571/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [76, 19, 98, 48, 23, 36, 58], ⟨567, true, (4577/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 90, 33, 4, 39, 30, 6], ⟨679, true, (41203/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 33, 98, 5, 111, 8, 104], ⟨16, true, (67393/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [75, 34, 99, 6, 21, 91, 84], ⟨678, true, (115333/1000000)⟩⟩]
def state46 : List Endpoint := [⟨678, true, (115333/1000000)⟩, ⟨16, true, (67393/500000)⟩, ⟨679, true, (41203/250000)⟩, ⟨567, true, (4577/25000)⟩, ⟨57, true, (64571/250000)⟩, ⟨267, true, (20781/125000)⟩, ⟨246, true, (6259/25000)⟩, ⟨236, true, (53119/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [75, 31, 36, 6, 105, 97, 37], ⟨368, true, (10687/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [75, 54, 23, 103, 15, 90, 12], ⟨579, true, (53989/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [74, 32, 38, 29, 104, 93, 31], ⟨467, true, (122139/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [71, 91, 53, 98, 119, 117, 116], ⟨27, true, (29193/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [71, 2, 37, 99, 101, 94, 16], ⟨478, true, (26781/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [72, 3, 38, 100, 98, 35, 91], ⟨167, true, (115997/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [72, 91, 34, 1, 24, 111, 21], ⟨237, true, (4201/20000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [71, 92, 5, 41, 117, 116, 28], ⟨37, true, (11307/50000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (11307/50000)⟩, ⟨237, true, (4201/20000)⟩, ⟨167, true, (115997/1000000)⟩, ⟨478, true, (26781/200000)⟩, ⟨27, true, (29193/250000)⟩, ⟨467, true, (122139/1000000)⟩, ⟨579, true, (53989/250000)⟩, ⟨368, true, (10687/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨37, true, (11307/50000)⟩, ⟨237, true, (4201/20000)⟩, ⟨167, true, (115997/1000000)⟩, ⟨478, true, (26781/200000)⟩, ⟨27, true, (29193/250000)⟩, ⟨467, true, (122139/1000000)⟩, ⟨579, true, (53989/250000)⟩, ⟨368, true, (10687/100000)⟩, ⟨678, true, (115333/1000000)⟩, ⟨16, true, (67393/500000)⟩, ⟨679, true, (41203/250000)⟩, ⟨567, true, (4577/25000)⟩, ⟨57, true, (64571/250000)⟩, ⟨267, true, (20781/125000)⟩, ⟨246, true, (6259/25000)⟩, ⟨236, true, (53119/250000)⟩, ⟨569, true, (106413/500000)⟩, ⟨13, true, (431327/1000000)⟩, ⟨278, true, (47533/250000)⟩, ⟨347, true, (19177/200000)⟩, ⟨469, true, (7127/31250)⟩, ⟨69, true, (99523/1000000)⟩, ⟨256, true, (44173/250000)⟩, ⟨156, true, (101803/500000)⟩, ⟨379, true, (31313/200000)⟩, ⟨578, true, (97807/1000000)⟩, ⟨369, true, (173137/1000000)⟩, ⟨126, true, (102679/1000000)⟩, ⟨138, true, (141559/1000000)⟩, ⟨356, true, (437691/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 30, 31, 32, 34, 35, 38, 41, 42, 43, 44, 45, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 118, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [32, 53, 6, 25, 64, 28, 31], ⟨137, true, (216267/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [33, 54, 7, 26, 30, 8, 27], ⟨367, true, (162037/1000000)⟩⟩, ⟨.polynomial 72, [77, 11, 25], ⟨15, true, (13481/31250)⟩⟩, ⟨.polynomial 47, [78, 24, 19], ⟨59, true, (405349/1000000)⟩⟩, ⟨.polynomial 48, [5, 74, 23], ⟨234, true, (79787/200000)⟩⟩, ⟨.polynomial 1, [20, 32, 66], ⟨123, true, (81631/200000)⟩⟩, ⟨.polynomial 2, [21, 74, 32], ⟨239, true, (478613/1000000)⟩⟩, ⟨.polynomial 67, [77, 25, 10], ⟨248, true, (417037/1000000)⟩⟩]
def state48 : List Endpoint := [⟨248, true, (417037/1000000)⟩, ⟨239, true, (478613/1000000)⟩, ⟨123, true, (81631/200000)⟩, ⟨234, true, (79787/200000)⟩, ⟨59, true, (405349/1000000)⟩, ⟨15, true, (13481/31250)⟩, ⟨367, true, (162037/1000000)⟩, ⟨137, true, (216267/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 49, [22, 76, 28], ⟨249, true, (17857/31250)⟩⟩, ⟨.polynomial 50, [31, 77, 25], ⟨259, true, (241259/500000)⟩⟩, ⟨.polynomial 51, [37, 23, 12], ⟨127, true, (96231/250000)⟩⟩, ⟨.polynomial 52, [24, 79, 21], ⟨279, true, (21203/50000)⟩⟩, ⟨.polynomial 53, [31, 10, 17], ⟨346, true, (380061/1000000)⟩⟩, ⟨.polynomial 54, [76, 11, 24], ⟨356, true, (438117/1000000)⟩⟩, ⟨.polynomial 4, [77, 38, 20], ⟨359, true, (465521/1000000)⟩⟩, ⟨.polynomial 68, [20, 18, 23], ⟨468, true, (371377/1000000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (371377/1000000)⟩, ⟨359, true, (465521/1000000)⟩, ⟨356, true, (438117/1000000)⟩, ⟨346, true, (380061/1000000)⟩, ⟨279, true, (21203/50000)⟩, ⟨127, true, (96231/250000)⟩, ⟨259, true, (241259/500000)⟩, ⟨249, true, (17857/31250)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 8, [10, 81, 89, 82, 64], ⟨138, true, (141649/1000000)⟩⟩, ⟨.polynomial 56, [90, 41, 10, 77, 62], ⟨389, true, (28327/200000)⟩⟩, ⟨.polynomial 73, [72, 98, 86, 15, 87, 93, 67], ⟨126, true, (102739/1000000)⟩⟩, ⟨.polynomial 15, [80, 15, 73, 95, 50, 94, 69], ⟨369, true, (173253/1000000)⟩⟩, ⟨.polynomial 69, [83, 12, 80, 92, 82, 90, 68], ⟨578, true, (97903/1000000)⟩⟩, ⟨.polynomial 20, [81, 12, 74, 16, 3, 91, 63], ⟨379, true, (39173/250000)⟩⟩, ⟨.polynomial 21, [98, 90, 8, 99, 97, 15, 61], ⟨36, true, (203283/1000000)⟩⟩, ⟨.polynomial 22, [89, 91, 84, 14, 10, 92, 67], ⟨146, true, (198993/1000000)⟩⟩]
def state50 : List Endpoint := [⟨146, true, (198993/1000000)⟩, ⟨36, true, (203283/1000000)⟩, ⟨379, true, (39173/250000)⟩, ⟨578, true, (97903/1000000)⟩, ⟨369, true, (173253/1000000)⟩, ⟨126, true, (102739/1000000)⟩, ⟨389, true, (28327/200000)⟩, ⟨138, true, (141649/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 57, [88, 92, 85, 14, 10, 93, 68], ⟨156, true, (101883/500000)⟩⟩, ⟨.polynomial 25, [96, 88, 14, 92, 95, 89, 72], ⟨147, true, (227549/1000000)⟩⟩, ⟨.polynomial 26, [96, 11, 14, 93, 17, 89, 73], ⟨479, true, (1581/8000)⟩⟩, ⟨.polynomial 28, [107, 88, 102, 21, 105, 91, 78], ⟨256, true, (88391/500000)⟩⟩, ⟨.polynomial 58, [106, 59, 96, 45, 105, 89, 74], ⟨69, true, (99597/1000000)⟩⟩, ⟨.polynomial 29, [101, 28, 88, 23, 99, 93, 67], ⟨257, true, (31721/200000)⟩⟩, ⟨.polynomial 30, [44, 61, 98, 96, 21, 91, 76], ⟨469, true, (45613/200000)⟩⟩, ⟨.polynomial 70, [61, 91, 15, 94, 89, 29, 64], ⟨347, true, (2999/31250)⟩⟩]
def state51 : List Endpoint := [⟨347, true, (2999/31250)⟩, ⟨469, true, (45613/200000)⟩, ⟨257, true, (31721/200000)⟩, ⟨69, true, (99597/1000000)⟩, ⟨256, true, (88391/500000)⟩, ⟨479, true, (1581/8000)⟩, ⟨147, true, (227549/1000000)⟩, ⟨156, true, (101883/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [27, 85, 23, 92, 25, 35, 69], ⟨278, true, (190391/1000000)⟩⟩, ⟨.polynomial 62, [108, 42, 8], ⟨15, true, (6743/15625)⟩⟩, ⟨.polynomial 63, [109, 5, 50], ⟨59, true, (405423/1000000)⟩⟩, ⟨.polynomial 37, [36, 105, 3], ⟨234, true, (199509/500000)⟩⟩, ⟨.polynomial 38, [37, 6, 99], ⟨235, true, (92331/200000)⟩⟩, ⟨.polynomial 64, [52, 18, 98], ⟨123, true, (81643/200000)⟩⟩, ⟨.polynomial 39, [53, 106, 18], ⟨239, true, (478729/1000000)⟩⟩, ⟨.polynomial 74, [53, 107, 8], ⟨249, true, (22857/40000)⟩⟩]
def state52 : List Endpoint := [⟨249, true, (22857/40000)⟩, ⟨239, true, (478729/1000000)⟩, ⟨123, true, (81643/200000)⟩, ⟨235, true, (92331/200000)⟩, ⟨234, true, (199509/500000)⟩, ⟨59, true, (405423/1000000)⟩, ⟨15, true, (6743/15625)⟩, ⟨278, true, (190391/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨249, true, (22857/40000)⟩, ⟨239, true, (478729/1000000)⟩, ⟨123, true, (81643/200000)⟩, ⟨235, true, (92331/200000)⟩, ⟨234, true, (199509/500000)⟩, ⟨59, true, (405423/1000000)⟩, ⟨15, true, (6743/15625)⟩, ⟨278, true, (190391/1000000)⟩, ⟨347, true, (2999/31250)⟩, ⟨257, true, (31721/200000)⟩, ⟨69, true, (99597/1000000)⟩, ⟨256, true, (88391/500000)⟩, ⟨479, true, (1581/8000)⟩, ⟨147, true, (227549/1000000)⟩, ⟨156, true, (101883/500000)⟩, ⟨146, true, (198993/1000000)⟩, ⟨36, true, (203283/1000000)⟩, ⟨379, true, (39173/250000)⟩, ⟨578, true, (97903/1000000)⟩, ⟨369, true, (173253/1000000)⟩, ⟨126, true, (102739/1000000)⟩, ⟨138, true, (141649/1000000)⟩, ⟨356, true, (438117/1000000)⟩, ⟨279, true, (21203/50000)⟩, ⟨137, true, (216267/1000000)⟩, ⟨37, true, (11307/50000)⟩, ⟨237, true, (4201/20000)⟩, ⟨478, true, (26781/200000)⟩, ⟨27, true, (29193/250000)⟩, ⟨579, true, (53989/250000)⟩, ⟨16, true, (67393/500000)⟩, ⟨57, true, (64571/250000)⟩, ⟨246, true, (6259/25000)⟩, ⟨569, true, (106413/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (131350314499/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 28, 39, 40, 41, 43, 44, 46, 49, 52, 54, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 40, [11, 72, 33], ⟨259, true, (30163/62500)⟩⟩, ⟨.polynomial 42, [68, 18, 30], ⟨359, true, (29103/62500)⟩⟩, ⟨.polynomial 71, [29, 14, 59], ⟨489, true, (42453/100000)⟩⟩, ⟨.polynomial 44, [21, 32, 60], ⟨589, true, (406859/1000000)⟩⟩, ⟨.polynomial 66, [10], ⟨13, true, (6743/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 72, 36, 30, 83, 40, 64], ⟨179, true, (114853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 71, 36, 22, 11, 4, 65], ⟨569, true, (213127/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 21, 37, 86, 93, 10, 9], ⟨236, true, (42541/200000)⟩⟩]
def state53 : List Endpoint := [⟨236, true, (42541/200000)⟩, ⟨569, true, (213127/1000000)⟩, ⟨179, true, (114853/1000000)⟩, ⟨13, true, (6743/15625)⟩, ⟨589, true, (406859/1000000)⟩, ⟨489, true, (42453/100000)⟩, ⟨359, true, (29103/62500)⟩, ⟨259, true, (30163/62500)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [61, 1, 18, 87, 36, 17, 31], ⟨267, true, (33277/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 17, 83, 35, 20, 31, 43], ⟨567, true, (183159/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 75, 30, 2, 33, 27, 4], ⟨679, true, (20617/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 30, 83, 3, 94, 6, 89], ⟨16, true, (134813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [60, 31, 84, 4, 19, 76, 69], ⟨678, true, (7213/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 28, 33, 45, 90, 82, 34], ⟨368, true, (6681/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [60, 41, 21, 88, 13, 75, 10], ⟨579, true, (216273/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [59, 29, 35, 26, 89, 78, 28], ⟨467, true, (1909/15625)⟩⟩]
def state54 : List Endpoint := [⟨467, true, (1909/15625)⟩, ⟨579, true, (216273/1000000)⟩, ⟨368, true, (6681/62500)⟩, ⟨678, true, (7213/62500)⟩, ⟨16, true, (134813/1000000)⟩, ⟨679, true, (20617/125000)⟩, ⟨567, true, (183159/1000000)⟩, ⟨267, true, (33277/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 76, 40, 83, 102, 100, 99], ⟨27, true, (23357/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [56, 2, 34, 84, 86, 79, 14], ⟨478, true, (66973/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [57, 3, 35, 85, 83, 32, 76], ⟨167, true, (116049/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [57, 76, 31, 1, 23, 96, 20], ⟨237, true, (52567/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 77, 5, 38, 88, 41, 55], ⟨137, true, (43267/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 78, 6, 39, 43, 7, 40], ⟨367, true, (162141/1000000)⟩⟩, ⟨.polynomial 72, [101, 10, 36], ⟨15, true, (431579/1000000)⟩⟩, ⟨.polynomial 47, [102, 33, 16], ⟨59, true, (101431/250000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (101431/250000)⟩, ⟨15, true, (431579/1000000)⟩, ⟨367, true, (162141/1000000)⟩, ⟨137, true, (43267/200000)⟩, ⟨237, true, (52567/250000)⟩, ⟨167, true, (116049/1000000)⟩, ⟨478, true, (66973/500000)⟩, ⟨27, true, (23357/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨59, true, (101431/250000)⟩, ⟨15, true, (431579/1000000)⟩, ⟨367, true, (162141/1000000)⟩, ⟨137, true, (43267/200000)⟩, ⟨237, true, (52567/250000)⟩, ⟨167, true, (116049/1000000)⟩, ⟨478, true, (66973/500000)⟩, ⟨27, true, (23357/200000)⟩, ⟨467, true, (1909/15625)⟩, ⟨579, true, (216273/1000000)⟩, ⟨678, true, (7213/62500)⟩, ⟨16, true, (134813/1000000)⟩, ⟨679, true, (20617/125000)⟩, ⟨567, true, (183159/1000000)⟩, ⟨267, true, (33277/200000)⟩, ⟨236, true, (42541/200000)⟩, ⟨569, true, (213127/1000000)⟩, ⟨179, true, (114853/1000000)⟩, ⟨13, true, (6743/15625)⟩, ⟨249, true, (22857/40000)⟩, ⟨278, true, (190391/1000000)⟩, ⟨347, true, (2999/31250)⟩, ⟨256, true, (88391/500000)⟩, ⟨379, true, (39173/250000)⟩, ⟨369, true, (173253/1000000)⟩, ⟨126, true, (102739/1000000)⟩, ⟨246, true, (6259/25000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (168547569581/250000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11316476499/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 31, 32, 35, 41, 43, 44, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [4, 63, 21], ⟨234, true, (99809/250000)⟩⟩, ⟨.polynomial 1, [16, 26, 55], ⟨123, true, (102111/250000)⟩⟩, ⟨.polynomial 2, [17, 63, 26], ⟨239, true, (239479/500000)⟩⟩, ⟨.polynomial 67, [66, 23, 9], ⟨248, true, (417337/1000000)⟩⟩, ⟨.polynomial 50, [26, 65, 20], ⟨259, true, (482909/1000000)⟩⟩, ⟨.polynomial 51, [30, 19, 10], ⟨127, true, (385173/1000000)⟩⟩, ⟨.polynomial 52, [20, 67, 18], ⟨279, true, (424321/1000000)⟩⟩, ⟨.polynomial 54, [63, 9, 20], ⟨356, true, (4383/10000)⟩⟩]
def state56 : List Endpoint := [⟨356, true, (4383/10000)⟩, ⟨279, true, (424321/1000000)⟩, ⟨127, true, (385173/1000000)⟩, ⟨259, true, (482909/1000000)⟩, ⟨248, true, (417337/1000000)⟩, ⟨239, true, (239479/500000)⟩, ⟨123, true, (102111/250000)⟩, ⟨234, true, (99809/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 4, [64, 31, 17], ⟨359, true, (93193/200000)⟩⟩, ⟨.polynomial 68, [17, 15, 19], ⟨468, true, (37153/100000)⟩⟩, ⟨.polynomial 8, [8, 68, 76, 69, 53], ⟨138, true, (14169/100000)⟩⟩, ⟨.polynomial 56, [77, 34, 8, 64, 51], ⟨389, true, (7087/50000)⟩⟩, ⟨.polynomial 73, [60, 85, 73, 13, 74, 80, 56], ⟨126, true, (51383/500000)⟩⟩, ⟨.polynomial 15, [67, 13, 61, 82, 41, 81, 58], ⟨369, true, (86653/500000)⟩⟩, ⟨.polynomial 69, [70, 10, 67, 79, 69, 77, 57], ⟨578, true, (19589/200000)⟩⟩, ⟨.polynomial 20, [68, 34, 62, 14, 3, 78, 53], ⟨379, true, (156749/1000000)⟩⟩]
def state57 : List Endpoint := [⟨379, true, (156749/1000000)⟩, ⟨578, true, (19589/200000)⟩, ⟨369, true, (86653/500000)⟩, ⟨126, true, (51383/500000)⟩, ⟨389, true, (7087/50000)⟩, ⟨138, true, (14169/100000)⟩, ⟨468, true, (37153/100000)⟩, ⟨359, true, (93193/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 21, [85, 77, 8, 86, 84, 13, 51], ⟨36, true, (25419/125000)⟩⟩, ⟨.polynomial 57, [74, 78, 71, 12, 9, 79, 56], ⟨156, true, (637/3125)⟩⟩, ⟨.polynomial 25, [82, 74, 12, 78, 81, 75, 60], ⟨147, true, (22759/100000)⟩⟩, ⟨.polynomial 26, [82, 10, 12, 79, 38, 75, 61], ⟨479, true, (197723/1000000)⟩⟩, ⟨.polynomial 28, [93, 74, 88, 18, 91, 77, 66], ⟨256, true, (176823/1000000)⟩⟩, ⟨.polynomial 58, [92, 49, 82, 39, 91, 75, 62], ⟨69, true, (24907/250000)⟩⟩, ⟨.polynomial 29, [87, 25, 74, 20, 85, 79, 56], ⟨257, true, (3173/20000)⟩⟩, ⟨.polynomial 30, [49, 51, 84, 82, 42, 77, 64], ⟨469, true, (114033/500000)⟩⟩]
def state58 : List Endpoint := [⟨469, true, (114033/500000)⟩, ⟨257, true, (3173/20000)⟩, ⟨69, true, (24907/250000)⟩, ⟨256, true, (176823/1000000)⟩, ⟨479, true, (197723/1000000)⟩, ⟨147, true, (22759/100000)⟩, ⟨156, true, (637/3125)⟩, ⟨36, true, (25419/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 70, [51, 77, 14, 80, 75, 26, 54], ⟨347, true, (19201/200000)⟩⟩, ⟨.polynomial 60, [24, 72, 44, 78, 22, 31, 58], ⟨278, true, (190507/1000000)⟩⟩, ⟨.polynomial 62, [94, 37, 8], ⟨15, true, (431653/1000000)⟩⟩, ⟨.polynomial 63, [95, 5, 43], ⟨59, true, (81151/200000)⟩⟩, ⟨.polynomial 37, [32, 91, 3], ⟨234, true, (399273/1000000)⟩⟩, ⟨.polynomial 38, [33, 6, 85], ⟨235, true, (230959/500000)⟩⟩, ⟨.polynomial 64, [45, 17, 84], ⟨123, true, (408471/1000000)⟩⟩, ⟨.polynomial 39, [46, 92, 17], ⟨239, true, (479011/1000000)⟩⟩]
def state59 : List Endpoint := [⟨239, true, (479011/1000000)⟩, ⟨123, true, (408471/1000000)⟩, ⟨235, true, (230959/500000)⟩, ⟨234, true, (399273/1000000)⟩, ⟨59, true, (81151/200000)⟩, ⟨15, true, (431653/1000000)⟩, ⟨278, true, (190507/1000000)⟩, ⟨347, true, (19201/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 40, [11, 93, 48], ⟨259, true, (9659/20000)⟩⟩, ⟨.polynomial 42, [89, 17, 42], ⟨359, true, (233011/500000)⟩⟩, ⟨.polynomial 71, [40, 14, 81], ⟨489, true, (424669/1000000)⟩⟩, ⟨.polynomial 44, [20, 44, 82], ⟨589, true, (203609/500000)⟩⟩, ⟨.polynomial 66, [9], ⟨13, true, (431653/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [83, 91, 48, 20, 9, 3, 86], ⟨569, true, (106633/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [83, 20, 49, 106, 113, 8, 7], ⟨236, true, (21281/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [84, 21, 50, 107, 113, 104, 103], ⟨246, true, (250361/1000000)⟩⟩]
def state60 : List Endpoint := [⟨246, true, (250361/1000000)⟩, ⟨236, true, (21281/100000)⟩, ⟨569, true, (106633/500000)⟩, ⟨13, true, (431653/1000000)⟩, ⟨589, true, (203609/500000)⟩, ⟨489, true, (424669/1000000)⟩, ⟨359, true, (233011/500000)⟩, ⟨259, true, (9659/20000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨246, true, (250361/1000000)⟩, ⟨236, true, (21281/100000)⟩, ⟨569, true, (106633/500000)⟩, ⟨13, true, (431653/1000000)⟩, ⟨589, true, (203609/500000)⟩, ⟨489, true, (424669/1000000)⟩, ⟨259, true, (9659/20000)⟩, ⟨239, true, (479011/1000000)⟩, ⟨234, true, (399273/1000000)⟩, ⟨278, true, (190507/1000000)⟩, ⟨347, true, (19201/200000)⟩, ⟨469, true, (114033/500000)⟩, ⟨257, true, (3173/20000)⟩, ⟨69, true, (24907/250000)⟩, ⟨256, true, (176823/1000000)⟩, ⟨479, true, (197723/1000000)⟩, ⟨147, true, (22759/100000)⟩, ⟨156, true, (637/3125)⟩, ⟨379, true, (156749/1000000)⟩, ⟨578, true, (19589/200000)⟩, ⟨369, true, (86653/500000)⟩, ⟨126, true, (51383/500000)⟩, ⟨389, true, (7087/50000)⟩, ⟨138, true, (14169/100000)⟩, ⟨356, true, (4383/10000)⟩, ⟨279, true, (424321/1000000)⟩, ⟨237, true, (52567/250000)⟩, ⟨478, true, (66973/500000)⟩, ⟨27, true, (23357/200000)⟩, ⟨179, true, (114853/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (149867881/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 44, 46, 47, 57, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [47, 2, 13, 70, 28, 12, 25], ⟨267, true, (166439/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [47, 11, 67, 27, 15, 25, 31], ⟨567, true, (183193/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 59, 23, 3, 27, 20, 31], ⟨679, true, (20623/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 23, 67, 4, 77, 6, 72], ⟨16, true, (67413/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [46, 24, 68, 5, 13, 60, 54], ⟨678, true, (115441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [46, 32, 14, 71, 11, 58, 9], ⟨579, true, (216417/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [46, 17, 70, 6, 74, 67, 28], ⟨368, true, (53461/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [46, 24, 28, 21, 73, 62, 23], ⟨467, true, (122191/1000000)⟩⟩]
def state61 : List Endpoint := [⟨467, true, (122191/1000000)⟩, ⟨368, true, (53461/500000)⟩, ⟨579, true, (216417/1000000)⟩, ⟨678, true, (115441/1000000)⟩, ⟨16, true, (67413/500000)⟩, ⟨679, true, (20623/125000)⟩, ⟨567, true, (183193/1000000)⟩, ⟨267, true, (166439/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [43, 2, 26, 67, 69, 62, 13], ⟨478, true, (133963/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [43, 59, 24, 0, 17, 77, 16], ⟨237, true, (210367/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [42, 60, 4, 29, 70, 33, 41], ⟨137, true, (108183/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 61, 5, 30, 35, 4, 31], ⟨367, true, (40549/250000)⟩⟩, ⟨.polynomial 72, [82, 8, 29], ⟨15, true, (215833/500000)⟩⟩, ⟨.polynomial 47, [83, 26, 15], ⟨59, true, (202947/500000)⟩⟩, ⟨.polynomial 48, [4, 80, 24], ⟨234, true, (99843/250000)⟩⟩, ⟨.polynomial 1, [16, 36, 72], ⟨123, true, (6384/15625)⟩⟩]
def state62 : List Endpoint := [⟨123, true, (6384/15625)⟩, ⟨234, true, (99843/250000)⟩, ⟨59, true, (202947/500000)⟩, ⟨15, true, (215833/500000)⟩, ⟨367, true, (40549/250000)⟩, ⟨137, true, (108183/500000)⟩, ⟨237, true, (210367/1000000)⟩, ⟨478, true, (133963/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 2, [17, 80, 36], ⟨239, true, (119779/250000)⟩⟩, ⟨.polynomial 67, [83, 26, 8], ⟨248, true, (41747/100000)⟩⟩, ⟨.polynomial 49, [18, 82, 29], ⟨249, true, (571427/1000000)⟩⟩, ⟨.polynomial 50, [33, 83, 21], ⟨259, true, (483089/1000000)⟩⟩, ⟨.polynomial 52, [19, 84, 17], ⟨279, true, (424423/1000000)⟩⟩, ⟨.polynomial 54, [80, 9, 19], ⟨356, true, (438389/1000000)⟩⟩, ⟨.polynomial 4, [81, 40, 16], ⟨359, true, (233083/500000)⟩⟩, ⟨.polynomial 68, [15, 14, 18], ⟨468, true, (74319/200000)⟩⟩]
def state63 : List Endpoint := [⟨468, true, (74319/200000)⟩, ⟨359, true, (233083/500000)⟩, ⟨356, true, (438389/1000000)⟩, ⟨279, true, (424423/1000000)⟩, ⟨259, true, (483089/1000000)⟩, ⟨249, true, (571427/1000000)⟩, ⟨248, true, (41747/100000)⟩, ⟨239, true, (119779/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 8, [8, 85, 92, 86, 70], ⟨138, true, (35427/250000)⟩⟩, ⟨.polynomial 56, [93, 43, 8, 81, 68], ⟨389, true, (35447/250000)⟩⟩, ⟨.polynomial 73, [77, 101, 90, 13, 91, 96, 73], ⟨126, true, (51389/500000)⟩⟩, ⟨.polynomial 15, [84, 13, 78, 98, 58, 97, 75], ⟨369, true, (17333/100000)⟩⟩, ⟨.polynomial 69, [87, 10, 84, 95, 86, 94, 74], ⟨578, true, (24491/250000)⟩⟩, ⟨.polynomial 20, [85, 10, 79, 14, 3, 95, 70], ⟨379, true, (19597/125000)⟩⟩, ⟨.polynomial 21, [101, 94, 8, 102, 100, 13, 68], ⟨36, true, (40677/200000)⟩⟩, ⟨.polynomial 57, [91, 95, 88, 11, 9, 96, 73], ⟨156, true, (1631/8000)⟩⟩]
def state64 : List Endpoint := [⟨156, true, (1631/8000)⟩, ⟨36, true, (40677/200000)⟩, ⟨379, true, (19597/125000)⟩, ⟨578, true, (24491/250000)⟩, ⟨369, true, (17333/100000)⟩, ⟨126, true, (51389/500000)⟩, ⟨389, true, (35447/250000)⟩, ⟨138, true, (35427/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨156, true, (1631/8000)⟩, ⟨36, true, (40677/200000)⟩, ⟨379, true, (19597/125000)⟩, ⟨578, true, (24491/250000)⟩, ⟨369, true, (17333/100000)⟩, ⟨126, true, (51389/500000)⟩, ⟨389, true, (35447/250000)⟩, ⟨138, true, (35427/250000)⟩, ⟨468, true, (74319/200000)⟩, ⟨359, true, (233083/500000)⟩, ⟨356, true, (438389/1000000)⟩, ⟨279, true, (424423/1000000)⟩, ⟨249, true, (571427/1000000)⟩, ⟨239, true, (119779/250000)⟩, ⟨123, true, (6384/15625)⟩, ⟨234, true, (99843/250000)⟩, ⟨367, true, (40549/250000)⟩, ⟨137, true, (108183/500000)⟩, ⟨237, true, (210367/1000000)⟩, ⟨478, true, (133963/1000000)⟩, ⟨579, true, (216417/1000000)⟩, ⟨16, true, (67413/500000)⟩, ⟨246, true, (250361/1000000)⟩, ⟨236, true, (21281/100000)⟩, ⟨569, true, (106633/500000)⟩, ⟨13, true, (431653/1000000)⟩, ⟨469, true, (114033/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 20, 21, 22, 23, 26, 28, 32, 33, 34, 35, 43, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 26, [59, 9, 11, 56, 12, 53, 39], ⟨479, true, (39553/200000)⟩⟩, ⟨.polynomial 28, [69, 52, 64, 15, 67, 55, 44], ⟨256, true, (176841/1000000)⟩⟩, ⟨.polynomial 58, [68, 30, 59, 27, 67, 53, 40], ⟨69, true, (49821/500000)⟩⟩, ⟨.polynomial 29, [63, 20, 52, 17, 62, 57, 37], ⟨257, true, (15867/100000)⟩⟩, ⟨.polynomial 70, [31, 54, 12, 57, 52, 20, 34], ⟨347, true, (48011/500000)⟩⟩, ⟨.polynomial 60, [20, 49, 17, 55, 18, 24, 38], ⟨278, true, (190559/1000000)⟩⟩, ⟨.polynomial 61, [7, 3, 10], ⟨39, true, (476357/1000000)⟩⟩, ⟨.polynomial 62, [70, 28, 7], ⟨15, true, (431701/1000000)⟩⟩]
def state65 : List Endpoint := [⟨15, true, (431701/1000000)⟩, ⟨39, true, (476357/1000000)⟩, ⟨278, true, (190559/1000000)⟩, ⟨347, true, (48011/500000)⟩, ⟨257, true, (15867/100000)⟩, ⟨69, true, (49821/500000)⟩, ⟨256, true, (176841/1000000)⟩, ⟨479, true, (39553/200000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 63, [71, 5, 32], ⟨59, true, (101477/250000)⟩⟩, ⟨.polynomial 37, [27, 68, 4], ⟨234, true, (399389/1000000)⟩⟩, ⟨.polynomial 38, [28, 6, 63], ⟨235, true, (462037/1000000)⟩⟩, ⟨.polynomial 64, [34, 16, 62], ⟨123, true, (102147/250000)⟩⟩, ⟨.polynomial 39, [35, 69, 16], ⟨239, true, (23957/50000)⟩⟩, ⟨.polynomial 40, [11, 70, 37], ⟨259, true, (483107/1000000)⟩⟩, ⟨.polynomial 42, [67, 16, 34], ⟨359, true, (466193/1000000)⟩⟩, ⟨.polynomial 71, [34, 14, 59], ⟨489, true, (53091/125000)⟩⟩]
def state66 : List Endpoint := [⟨489, true, (53091/125000)⟩, ⟨359, true, (466193/1000000)⟩, ⟨259, true, (483107/1000000)⟩, ⟨239, true, (23957/50000)⟩, ⟨123, true, (102147/250000)⟩, ⟨235, true, (462037/1000000)⟩, ⟨234, true, (399389/1000000)⟩, ⟨59, true, (101477/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 44, [19, 36, 60], ⟨589, true, (407381/1000000)⟩⟩, ⟨.polynomial 66, [9], ⟨13, true, (431701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 69, 39, 19, 9, 3, 64], ⟨569, true, (21333/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 19, 40, 82, 88, 8, 7], ⟨236, true, (106429/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 15, 79, 38, 18, 30, 47], ⟨567, true, (183209/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 25, 78, 1, 88, 3, 83], ⟨16, true, (8427/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [58, 41, 16, 81, 8, 69, 5], ⟨579, true, (108241/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [58, 49, 80, 45, 84, 78, 29], ⟨368, true, (21387/200000)⟩⟩]
def state67 : List Endpoint := [⟨368, true, (21387/200000)⟩, ⟨579, true, (108241/500000)⟩, ⟨16, true, (8427/62500)⟩, ⟨567, true, (183209/1000000)⟩, ⟨236, true, (106429/500000)⟩, ⟨569, true, (21333/100000)⟩, ⟨13, true, (431701/1000000)⟩, ⟨589, true, (407381/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨368, true, (21387/200000)⟩, ⟨579, true, (108241/500000)⟩, ⟨16, true, (8427/62500)⟩, ⟨567, true, (183209/1000000)⟩, ⟨236, true, (106429/500000)⟩, ⟨569, true, (21333/100000)⟩, ⟨489, true, (53091/125000)⟩, ⟨239, true, (23957/50000)⟩, ⟨234, true, (399389/1000000)⟩, ⟨39, true, (476357/1000000)⟩, ⟨278, true, (190559/1000000)⟩, ⟨347, true, (48011/500000)⟩, ⟨69, true, (49821/500000)⟩, ⟨256, true, (176841/1000000)⟩, ⟨479, true, (39553/200000)⟩, ⟨156, true, (1631/8000)⟩, ⟨379, true, (19597/125000)⟩, ⟨578, true, (24491/250000)⟩, ⟨369, true, (17333/100000)⟩, ⟨126, true, (51389/500000)⟩, ⟨138, true, (35427/250000)⟩, ⟨356, true, (438389/1000000)⟩, ⟨249, true, (571427/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 8, 11, 14, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 34, 36, 52, 53, 55, 56, 57, 58, 61, 64, 65, 66, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 92, 93] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [26, 1, 16, 40, 42, 35, 6], ⟨478, true, (133971/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [26, 34, 15, 0, 9, 48, 8], ⟨237, true, (210413/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [26, 35, 3, 19, 43, 22, 25], ⟨137, true, (10819/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [27, 36, 4, 20, 24, 3, 21], ⟨367, true, (162223/1000000)⟩⟩, ⟨.polynomial 72, [52, 6, 19], ⟨15, true, (431707/1000000)⟩⟩, ⟨.polynomial 47, [53, 17, 10], ⟨59, true, (101493/250000)⟩⟩, ⟨.polynomial 48, [4, 51, 17], ⟨234, true, (79887/200000)⟩⟩, ⟨.polynomial 1, [11, 26, 45], ⟨123, true, (102159/250000)⟩⟩]
def state68 : List Endpoint := [⟨123, true, (102159/250000)⟩, ⟨234, true, (79887/200000)⟩, ⟨59, true, (101493/250000)⟩, ⟨15, true, (431707/1000000)⟩, ⟨367, true, (162223/1000000)⟩, ⟨137, true, (10819/50000)⟩, ⟨237, true, (210413/1000000)⟩, ⟨478, true, (133971/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 2, [12, 51, 26], ⟨239, true, (119797/250000)⟩⟩, ⟨.polynomial 67, [54, 19, 8], ⟨248, true, (41753/100000)⟩⟩, ⟨.polynomial 50, [23, 53, 15], ⟨259, true, (483171/1000000)⟩⟩, ⟨.polynomial 54, [51, 7, 14], ⟨356, true, (13701/31250)⟩⟩, ⟨.polynomial 73, [46, 62, 55, 7, 56, 60, 43], ⟨126, true, (1606/15625)⟩⟩, ⟨.polynomial 15, [51, 7, 47, 62, 36, 61, 45], ⟨369, true, (173341/1000000)⟩⟩, ⟨.polynomial 69, [54, 4, 51, 60, 53, 59, 44], ⟨578, true, (97973/1000000)⟩⟩, ⟨.polynomial 57, [56, 58, 53, 4, 3, 59, 44], ⟨156, true, (50973/250000)⟩⟩]
def state69 : List Endpoint := [⟨156, true, (50973/250000)⟩, ⟨578, true, (97973/1000000)⟩, ⟨369, true, (173341/1000000)⟩, ⟨126, true, (1606/15625)⟩, ⟨356, true, (13701/31250)⟩, ⟨259, true, (483171/1000000)⟩, ⟨248, true, (41753/100000)⟩, ⟨239, true, (119797/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨156, true, (50973/250000)⟩, ⟨578, true, (97973/1000000)⟩, ⟨369, true, (173341/1000000)⟩, ⟨126, true, (1606/15625)⟩, ⟨239, true, (119797/250000)⟩, ⟨123, true, (102159/250000)⟩, ⟨234, true, (79887/200000)⟩, ⟨59, true, (101493/250000)⟩, ⟨137, true, (10819/50000)⟩, ⟨237, true, (210413/1000000)⟩, ⟨478, true, (133971/1000000)⟩, ⟨16, true, (8427/62500)⟩, ⟨236, true, (106429/500000)⟩, ⟨39, true, (476357/1000000)⟩, ⟨249, true, (571427/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 7, 8, 9, 10, 13, 14, 15, 18, 20, 25, 38, 42, 43, 44, 45, 48, 49, 52, 53, 54, 56, 57, 59, 61, 62, 64, 65, 67] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 29, [28, 8, 21, 5, 27, 25, 17], ⟨257, true, (158679/1000000)⟩⟩, ⟨.polynomial 59, [31, 21, 8, 23, 14, 2, 16], ⟨78, true, (193267/1000000)⟩⟩, ⟨.polynomial 60, [8, 22, 16, 24, 6, 12, 18], ⟨278, true, (190583/1000000)⟩⟩, ⟨.polynomial 38, [12, 2, 27], ⟨235, true, (115523/250000)⟩⟩, ⟨.polynomial 64, [16, 7, 27], ⟨123, true, (204321/500000)⟩⟩, ⟨.polynomial 65, [32, 2, 15], ⟨248, true, (208777/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [25, 6, 17, 35, 37, 2, 1], ⟨236, true, (2661/12500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [25, 9, 33, 0, 4, 29, 27], ⟨678, true, (14433/125000)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (14433/125000)⟩, ⟨236, true, (2661/12500)⟩, ⟨248, true, (208777/500000)⟩, ⟨123, true, (204321/500000)⟩, ⟨235, true, (115523/250000)⟩, ⟨278, true, (190583/1000000)⟩, ⟨78, true, (193267/1000000)⟩, ⟨257, true, (158679/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-208777/500000),[])]
def factor1 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-193267/1000000),[])]
def factor2 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-14433/125000),[])]
def factor3 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨248, true, (208777/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((208777/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (193267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((193267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (14433/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((14433/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((599897/1000000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((562349/1000000),(156699/200000)), ((332739/1000000),(110777/200000)), ((101431/125000),1), ((31/251),(195697/500000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(599897/1000000)⟩, ⟨0,11,false,(400103/1000000)⟩, ⟨1,9,true,(79193/250000)⟩, ⟨2,9,true,(332739/1000000)⟩, ⟨2,11,false,(195697/500000)⟩, ⟨3,8,true,(562349/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmpmmpppm.Stage1.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state70, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsRpmpmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  exact coordinate_bounds p hbox hs hstate70


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-193373747061/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-22773069/196878125))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-5959892349/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-934646395311/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((4664614108719/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-259928707383/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3691030667729/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-82282430403/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((184485781377/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-11152239099/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8481321117/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1053309369859/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((13082226649547/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨147, false, (136482511/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (21605027/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (2371940949/20000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (2575304582477/12550000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (352620327273/1000000000000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (552551842893/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (449771760933/1000000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (193373747061/1000000000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (54780944308529/125500000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (375229983/3937562500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (8507342571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((8507342571/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,8) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((8150874617/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (5380890389/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((5380890389/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (136482511/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((136482511/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (3,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((33131449/50200000))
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
    cap_seed hs (2,5,1) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51361471943/63001000000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,7,9) false (2371940949/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-2371940949/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (10714534653/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-10714534653/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (332739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (352620327273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-352620327273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (154711841/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-154711841/251000000))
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (552551842893/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-552551842893/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (341285197589/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-341285197589/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (449771760933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-449771760933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (3404047353557/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-3404047353557/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (193373747061/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-193373747061/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (54780944308529/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-54780944308529/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (375229983/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-375229983/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (11487798557/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-11487798557/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,1,6⟩
def clause : Clause := [[(-1,[45, 16]), (-1,[14, 56]), (1,[46, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(-1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (1,[379, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 7 4 5 6 8
def clause : Clause := [[(-1,[456, 378]), (1,[568, 347]), (-1,[468, 357]), (-1,[458, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    signed_clause hs C64.terms (by simpa [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 77, 41], ⟨49, true, (391203/1000000)⟩⟩, ⟨.polynomial 1, [74, 66, 50], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [75, 62, 50], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [64, 63, 32], ⟨289, true, (385163/1000000)⟩⟩, ⟨.polynomial 4, [55, 50, 39], ⟨359, true, (304597/1000000)⟩⟩, ⟨.polynomial 5, [43, 41, 36], ⟨158, true, (453863/1000000)⟩⟩, ⟨.polynomial 6, [90, 85, 89, 87, 29], ⟨46, true, (24053/250000)⟩⟩, ⟨.polynomial 7, [76, 67, 75, 70, 19], ⟨126, true, (98999/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (98999/1000000)⟩, ⟨46, true, (24053/250000)⟩, ⟨158, true, (453863/1000000)⟩, ⟨359, true, (304597/1000000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨49, true, (391203/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 62, 79, 65, 27], ⟨138, true, (3261/25000)⟩⟩, ⟨.polynomial 9, [62, 41, 58, 46, 11], ⟨139, true, (167159/1000000)⟩⟩, ⟨.polynomial 10, [4, 42, 47, 43, 12], ⟨189, true, (60941/500000)⟩⟩, ⟨.polynomial 11, [97, 39, 86, 58, 31], ⟨389, true, (58643/500000)⟩⟩, ⟨.polynomial 12, [61, 11, 44, 102, 2, 5, 36], ⟨369, true, (61793/500000)⟩⟩, ⟨.polynomial 13, [68, 109, 80, 102, 85, 97, 32], ⟨57, true, (73643/500000)⟩⟩, ⟨.polynomial 14, [1, 110, 74, 103, 11, 95, 35], ⟨236, true, (171631/1000000)⟩⟩, ⟨.polynomial 15, [64, 95, 47, 104, 5, 96, 38], ⟨369, true, (155449/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (155449/1000000)⟩, ⟨236, true, (171631/1000000)⟩, ⟨57, true, (73643/500000)⟩, ⟨369, true, (61793/500000)⟩, ⟨389, true, (58643/500000)⟩, ⟨189, true, (60941/500000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (3261/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 96, 44, 105, 4, 2, 38], ⟨379, true, (7439/62500)⟩⟩, ⟨.polynomial 17, [106, 84, 68, 114, 104, 87, 36], ⟨57, true, (86203/500000)⟩⟩, ⟨.polynomial 18, [69, 84, 1, 88, 13, 85, 37], ⟨579, true, (1541/10000)⟩⟩, ⟨.polynomial 19, [50, 93, 66, 88, 10, 86, 32], ⟨137, true, (38469/250000)⟩⟩, ⟨.polynomial 20, [67, 86, 48, 94, 8, 87, 33], ⟨379, true, (66851/500000)⟩⟩, ⟨.polynomial 21, [110, 81, 73, 112, 102, 18, 46], ⟨259, true, (60349/200000)⟩⟩, ⟨.polynomial 22, [79, 82, 71, 88, 78, 85, 37], ⟨146, true, (97549/500000)⟩⟩, ⟨.polynomial 23, [120, 74, 90, 112, 116, 81, 41], ⟨47, true, (119297/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (119297/1000000)⟩, ⟨146, true, (97549/500000)⟩, ⟨259, true, (60349/200000)⟩, ⟨379, true, (66851/500000)⟩, ⟨137, true, (38469/250000)⟩, ⟨579, true, (1541/10000)⟩, ⟨57, true, (86203/500000)⟩, ⟨379, true, (7439/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [52, 113, 99, 75, 100, 74, 29], ⟨78, true, (34231/200000)⟩⟩, ⟨.polynomial 25, [94, 76, 89, 83, 92, 78, 43], ⟨147, true, (211211/1000000)⟩⟩, ⟨.polynomial 25, [95, 77, 90, 84, 93, 79, 30], ⟨235, true, (292483/1000000)⟩⟩, ⟨.polynomial 26, [94, 22, 86, 85, 93, 78, 45], ⟨479, true, (75813/500000)⟩⟩, ⟨.polynomial 27, [56, 81, 17, 79, 58, 78, 33], ⟨178, true, (53843/500000)⟩⟩, ⟨.polynomial 28, [125, 78, 110, 27, 123, 82, 55], ⟨256, true, (81427/500000)⟩⟩, ⟨.polynomial 29, [100, 10, 74, 28, 97, 83, 38], ⟨257, true, (67483/500000)⟩⟩, ⟨.polynomial 30, [99, 21, 91, 88, 97, 80, 48], ⟨469, true, (219181/1000000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (219181/1000000)⟩, ⟨257, true, (67483/500000)⟩, ⟨256, true, (81427/500000)⟩, ⟨178, true, (53843/500000)⟩, ⟨479, true, (75813/500000)⟩, ⟨235, true, (292483/1000000)⟩, ⟨147, true, (211211/1000000)⟩, ⟨78, true, (34231/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (219181/1000000)⟩, ⟨257, true, (67483/500000)⟩, ⟨256, true, (81427/500000)⟩, ⟨178, true, (53843/500000)⟩, ⟨479, true, (75813/500000)⟩, ⟨235, true, (292483/1000000)⟩, ⟨147, true, (211211/1000000)⟩, ⟨78, true, (34231/200000)⟩, ⟨47, true, (119297/1000000)⟩, ⟨146, true, (97549/500000)⟩, ⟨259, true, (60349/200000)⟩, ⟨379, true, (66851/500000)⟩, ⟨137, true, (38469/250000)⟩, ⟨579, true, (1541/10000)⟩, ⟨57, true, (86203/500000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨236, true, (171631/1000000)⟩, ⟨389, true, (58643/500000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (3261/25000)⟩, ⟨126, true, (98999/1000000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨156, true, (175651326449/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (352620327273/1000000000000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (193373747061/1000000000000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (375229983/3937562500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 22, 23, 24, 28, 30, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 58, 59, 60, 64, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 99, 101, 102, 103, 106, 109, 110, 111, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [2, 18, 69, 62, 10, 58, 38], ⟨569, true, (88173/500000)⟩⟩, ⟨.polynomial 32, [77, 4, 74, 58, 23, 53, 30], ⟨278, true, (139521/1000000)⟩⟩, ⟨.polynomial 33, [64, 47, 51, 59, 20, 50, 28], ⟨178, true, (56639/500000)⟩⟩, ⟨.polynomial 34, [8, 48, 63, 24, 4, 20, 26], ⟨237, true, (23357/200000)⟩⟩, ⟨.polynomial 35, [12, 11, 56], ⟨48, true, (95863/250000)⟩⟩, ⟨.polynomial 36, [1, 77, 69], ⟨234, true, (60557/200000)⟩⟩, ⟨.polynomial 37, [2, 7, 66], ⟨235, true, (344751/1000000)⟩⟩, ⟨.polynomial 38, [23, 76, 22], ⟨239, true, (5251/12500)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (5251/12500)⟩, ⟨235, true, (344751/1000000)⟩, ⟨234, true, (60557/200000)⟩, ⟨48, true, (95863/250000)⟩, ⟨237, true, (23357/200000)⟩, ⟨178, true, (56639/500000)⟩, ⟨278, true, (139521/1000000)⟩, ⟨569, true, (88173/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [10, 77, 7], ⟨259, true, (2161/5000)⟩⟩, ⟨.polynomial 40, [29, 79, 56], ⟨127, true, (284999/1000000)⟩⟩, ⟨.polynomial 41, [70, 21, 23], ⟨359, true, (190401/500000)⟩⟩, ⟨.polynomial 42, [17, 63, 8], ⟨148, true, (417489/1000000)⟩⟩, ⟨.polynomial 43, [60, 25, 57], ⟨589, true, (3401/10000)⟩⟩, ⟨.polynomial 44, [5, 43], ⟨237, true, (29813/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 74, 28, 99, 9, 77, 68], ⟨478, true, (61909/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [58, 73, 94, 101, 97, 82, 71], ⟨456, true, (134119/1000000)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (134119/1000000)⟩, ⟨478, true, (61909/500000)⟩, ⟨237, true, (29813/200000)⟩, ⟨589, true, (3401/10000)⟩, ⟨148, true, (417489/1000000)⟩, ⟨359, true, (190401/500000)⟩, ⟨127, true, (284999/1000000)⟩, ⟨259, true, (2161/5000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 67, 95, 96, 110, 90, 89], ⟨246, true, (253199/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [59, 68, 96, 97, 107, 18, 7], ⟨267, true, (1281/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [60, 69, 97, 98, 26, 73, 24], ⟨467, true, (7291/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [60, 18, 96, 99, 114, 12, 11], ⟨236, true, (174563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [60, 84, 92, 6, 113, 107, 102], ⟨57, true, (257419/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [61, 85, 93, 7, 23, 82, 5], ⟨567, true, (33231/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 82, 23, 8, 93, 40, 71], ⟨179, true, (13523/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 81, 43, 3, 14, 12, 72], ⟨569, true, (183967/1000000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (183967/1000000)⟩, ⟨179, true, (13523/125000)⟩, ⟨567, true, (33231/200000)⟩, ⟨57, true, (257419/1000000)⟩, ⟨236, true, (174563/1000000)⟩, ⟨467, true, (7291/62500)⟩, ⟨267, true, (1281/10000)⟩, ⟨246, true, (253199/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 82, 44, 4, 92, 35, 1], ⟨679, true, (136081/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 34, 45, 8, 100, 88, 44], ⟨368, true, (20763/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [60, 11, 24, 98, 17, 79, 13], ⟨579, true, (38291/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 27, 96, 10, 119, 108, 105], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 28, 97, 11, 101, 99], ⟨126, true, (20743/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [57, 33, 40, 93, 87, 38, 75], ⟨167, true, (1373/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 80, 42, 90, 93, 84, 18], ⟨478, true, (127429/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [56, 76, 35, 0, 25, 106, 23], ⟨237, true, (22819/125000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (22819/125000)⟩, ⟨478, true, (127429/1000000)⟩, ⟨167, true, (1373/12500)⟩, ⟨126, true, (20743/200000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (38291/200000)⟩, ⟨368, true, (20763/200000)⟩, ⟨679, true, (136081/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨237, true, (22819/125000)⟩, ⟨478, true, (127429/1000000)⟩, ⟨167, true, (1373/12500)⟩, ⟨126, true, (20743/200000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (38291/200000)⟩, ⟨368, true, (20763/200000)⟩, ⟨679, true, (136081/1000000)⟩, ⟨569, true, (183967/1000000)⟩, ⟨567, true, (33231/200000)⟩, ⟨57, true, (257419/1000000)⟩, ⟨236, true, (174563/1000000)⟩, ⟨467, true, (7291/62500)⟩, ⟨267, true, (1281/10000)⟩, ⟨246, true, (253199/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨178, true, (56639/500000)⟩, ⟨469, true, (219181/1000000)⟩, ⟨256, true, (81427/500000)⟩, ⟨479, true, (75813/500000)⟩, ⟨379, true, (66851/500000)⟩, ⟨369, true, (155449/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨138, true, (3261/25000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (352620327273/1000000000000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (3404047353557/7843750000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 29, 32, 34, 36, 43, 47, 50, 51, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 85, 86, 87, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 109, 110, 112, 114, 115, 116, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [26, 45, 19, 1, 60, 6, 21], ⟨367, true, (147309/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [25, 46, 6, 48, 82, 79, 78], ⟨27, true, (56809/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [26, 47, 7, 49, 78, 76, 75], ⟨37, true, (27207/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [27, 48, 8, 50, 60, 26, 25], ⟨137, true, (208029/1000000)⟩⟩, ⟨.polynomial 45, [79, 8, 58], ⟨13, true, (200653/500000)⟩⟩, ⟨.polynomial 46, [76, 74, 13], ⟨59, true, (369967/1000000)⟩⟩, ⟨.polynomial 47, [6, 71, 65], ⟨234, true, (46069/125000)⟩⟩, ⟨.polynomial 1, [18, 10, 61], ⟨123, true, (185639/500000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (185639/500000)⟩, ⟨234, true, (46069/125000)⟩, ⟨59, true, (369967/1000000)⟩, ⟨13, true, (200653/500000)⟩, ⟨137, true, (208029/1000000)⟩, ⟨37, true, (27207/125000)⟩, ⟨27, true, (56809/500000)⟩, ⟨367, true, (147309/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 2, [19, 71, 29], ⟨239, true, (105753/250000)⟩⟩, ⟨.polynomial 48, [23, 72, 26], ⟨249, true, (28269/50000)⟩⟩, ⟨.polynomial 49, [28, 73, 18], ⟨259, true, (439821/1000000)⟩⟩, ⟨.polynomial 50, [14, 24, 13], ⟨127, true, (68331/200000)⟩⟩, ⟨.polynomial 51, [25, 75, 19], ⟨279, true, (357181/1000000)⟩⟩, ⟨.polynomial 52, [72, 12, 25], ⟨346, true, (71393/200000)⟩⟩, ⟨.polynomial 53, [70, 13, 23], ⟨356, true, (6351/15625)⟩⟩, ⟨.polynomial 4, [71, 35, 20], ⟨359, true, (418157/1000000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (418157/1000000)⟩, ⟨356, true, (6351/15625)⟩, ⟨346, true, (71393/200000)⟩, ⟨279, true, (357181/1000000)⟩, ⟨127, true, (68331/200000)⟩, ⟨259, true, (439821/1000000)⟩, ⟨249, true, (28269/50000)⟩, ⟨239, true, (105753/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [63, 21, 61], ⟨589, true, (75491/200000)⟩⟩, ⟨.polynomial 8, [9, 75, 85, 78, 57], ⟨138, true, (34793/250000)⟩⟩, ⟨.polynomial 55, [86, 38, 9, 71, 55], ⟨389, true, (62069/500000)⟩⟩, ⟨.polynomial 56, [81, 15, 80, 75, 47], ⟨347, true, (47357/500000)⟩⟩, ⟨.polynomial 14, [41, 101, 83, 96, 11, 91, 61], ⟨236, true, (196797/1000000)⟩⟩, ⟨.polynomial 15, [75, 15, 67, 97, 43, 92, 63], ⟨369, true, (168267/1000000)⟩⟩, ⟨.polynomial 20, [75, 12, 67, 15, 3, 87, 56], ⟨379, true, (74547/500000)⟩⟩, ⟨.polynomial 21, [99, 86, 8, 100, 94, 14, 54], ⟨36, true, (191863/1000000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (191863/1000000)⟩, ⟨379, true, (74547/500000)⟩, ⟨369, true, (168267/1000000)⟩, ⟨236, true, (196797/1000000)⟩, ⟨347, true, (47357/500000)⟩, ⟨389, true, (62069/500000)⟩, ⟨138, true, (34793/250000)⟩, ⟨589, true, (75491/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [85, 87, 78, 14, 10, 88, 60], ⟨146, true, (197307/1000000)⟩⟩, ⟨.polynomial 57, [82, 88, 79, 14, 10, 89, 61], ⟨156, true, (193939/1000000)⟩⟩, ⟨.polynomial 25, [92, 82, 14, 88, 91, 83, 65], ⟨147, true, (221487/1000000)⟩⟩, ⟨.polynomial 26, [92, 11, 14, 89, 17, 83, 66], ⟨479, true, (180059/1000000)⟩⟩, ⟨.polynomial 28, [109, 82, 99, 20, 107, 85, 71], ⟨256, true, (85793/500000)⟩⟩, ⟨.polynomial 58, [108, 51, 92, 24, 106, 83, 67], ⟨69, true, (47683/500000)⟩⟩, ⟨.polynomial 29, [97, 26, 82, 22, 95, 87, 60], ⟨257, true, (30591/200000)⟩⟩, ⟨.polynomial 30, [45, 53, 94, 92, 21, 85, 69], ⟨469, true, (57663/250000)⟩⟩]
def state11 : List Endpoint := [⟨469, true, (57663/250000)⟩, ⟨257, true, (30591/200000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (85793/500000)⟩, ⟨479, true, (180059/1000000)⟩, ⟨147, true, (221487/1000000)⟩, ⟨156, true, (193939/1000000)⟩, ⟨146, true, (197307/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [3, 54, 95, 89, 21, 86, 70], ⟨569, true, (99007/500000)⟩⟩, ⟨.polynomial 32, [26, 49, 99, 86, 25, 34, 63], ⟨278, true, (174033/1000000)⟩⟩, ⟨.polynomial 59, [10, 4, 12], ⟨39, true, (56937/125000)⟩⟩, ⟨.polynomial 60, [106, 39, 9], ⟨15, true, (209797/500000)⟩⟩, ⟨.polynomial 61, [107, 6, 3], ⟨59, true, (19319/50000)⟩⟩, ⟨.polynomial 36, [37, 102, 17], ⟨234, true, (185133/500000)⟩⟩, ⟨.polynomial 37, [38, 7, 94], ⟨235, true, (428507/1000000)⟩⟩, ⟨.polynomial 62, [18, 42, 93], ⟨123, true, (49189/125000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (49189/125000)⟩, ⟨235, true, (428507/1000000)⟩, ⟨234, true, (185133/500000)⟩, ⟨59, true, (19319/50000)⟩, ⟨15, true, (209797/500000)⟩, ⟨39, true, (56937/125000)⟩, ⟨278, true, (174033/1000000)⟩, ⟨569, true, (99007/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (49189/125000)⟩, ⟨235, true, (428507/1000000)⟩, ⟨234, true, (185133/500000)⟩, ⟨59, true, (19319/50000)⟩, ⟨15, true, (209797/500000)⟩, ⟨39, true, (56937/125000)⟩, ⟨278, true, (174033/1000000)⟩, ⟨569, true, (99007/500000)⟩, ⟨469, true, (57663/250000)⟩, ⟨257, true, (30591/200000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (85793/500000)⟩, ⟨479, true, (180059/1000000)⟩, ⟨147, true, (221487/1000000)⟩, ⟨156, true, (193939/1000000)⟩, ⟨146, true, (197307/1000000)⟩, ⟨36, true, (191863/1000000)⟩, ⟨379, true, (74547/500000)⟩, ⟨369, true, (168267/1000000)⟩, ⟨236, true, (196797/1000000)⟩, ⟨347, true, (47357/500000)⟩, ⟨138, true, (34793/250000)⟩, ⟨589, true, (75491/200000)⟩, ⟨356, true, (6351/15625)⟩, ⟨279, true, (357181/1000000)⟩, ⟨127, true, (68331/200000)⟩, ⟨137, true, (208029/1000000)⟩, ⟨37, true, (27207/125000)⟩, ⟨27, true, (56809/500000)⟩, ⟨237, true, (22819/125000)⟩, ⟨478, true, (127429/1000000)⟩, ⟨126, true, (20743/200000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (38291/200000)⟩, ⟨57, true, (257419/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨178, true, (56639/500000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 36, 37, 38, 40, 41, 43, 44, 45, 50, 55, 56, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 114, 116, 117, 119, 120, 121, 122, 123] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 38, [19, 75, 18], ⟨239, true, (28629/62500)⟩⟩, ⟨.polynomial 63, [78, 7, 31], ⟨248, true, (197231/500000)⟩⟩, ⟨.polynomial 39, [13, 77, 9], ⟨259, true, (2313/5000)⟩⟩, ⟨.polynomial 41, [73, 20, 36], ⟨359, true, (433549/1000000)⟩⟩, ⟨.polynomial 42, [17, 34, 40], ⟨148, true, (231097/500000)⟩⟩, ⟨.polynomial 64, [9], ⟨13, true, (209797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 76, 40, 33, 87, 43, 68], ⟨179, true, (114779/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [64, 75, 39, 23, 10, 3, 69], ⟨569, true, (202789/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (202789/1000000)⟩, ⟨179, true, (114779/1000000)⟩, ⟨13, true, (209797/500000)⟩, ⟨148, true, (231097/500000)⟩, ⟨359, true, (433549/1000000)⟩, ⟨259, true, (2313/5000)⟩, ⟨248, true, (197231/500000)⟩, ⟨239, true, (28629/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [64, 22, 40, 90, 99, 9, 8], ⟨236, true, (10139/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 23, 41, 91, 99, 88, 87], ⟨246, true, (126657/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 24, 42, 92, 38, 19, 35], ⟨267, true, (153657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 31, 88, 40, 100, 96, 94], ⟨57, true, (128949/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 32, 89, 41, 23, 35, 47], ⟨567, true, (11117/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [66, 83, 22, 42, 11, 85, 78], ⟨478, true, (16279/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 82, 45, 5, 38, 31, 7], ⟨679, true, (19291/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 33, 90, 6, 103, 9, 96], ⟨16, true, (16667/125000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (16667/125000)⟩, ⟨679, true, (19291/125000)⟩, ⟨478, true, (16279/125000)⟩, ⟨567, true, (11117/62500)⟩, ⟨57, true, (128949/500000)⟩, ⟨267, true, (153657/1000000)⟩, ⟨246, true, (126657/500000)⟩, ⟨236, true, (10139/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 31, 47, 6, 96, 88, 37], ⟨368, true, (13293/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 3, 23, 94, 14, 81, 39], ⟨579, true, (103007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [65, 26, 93, 8, 96, 94], ⟨126, true, (103729/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [65, 33, 0, 30, 96, 85, 32], ⟨467, true, (60021/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [62, 83, 46, 90, 111, 109, 108], ⟨27, true, (115879/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [63, 84, 47, 91, 93, 86, 16], ⟨478, true, (132173/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [63, 4, 39, 92, 90, 36, 82], ⟨167, true, (56493/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [63, 82, 35, 1, 25, 103, 22], ⟨237, true, (50339/250000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (50339/250000)⟩, ⟨167, true, (56493/500000)⟩, ⟨478, true, (132173/1000000)⟩, ⟨27, true, (115879/1000000)⟩, ⟨467, true, (60021/500000)⟩, ⟨126, true, (103729/1000000)⟩, ⟨579, true, (103007/500000)⟩, ⟨368, true, (13293/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨237, true, (50339/250000)⟩, ⟨167, true, (56493/500000)⟩, ⟨478, true, (132173/1000000)⟩, ⟨27, true, (115879/1000000)⟩, ⟨467, true, (60021/500000)⟩, ⟨126, true, (103729/1000000)⟩, ⟨579, true, (103007/500000)⟩, ⟨368, true, (13293/125000)⟩, ⟨16, true, (16667/125000)⟩, ⟨679, true, (19291/125000)⟩, ⟨567, true, (11117/62500)⟩, ⟨57, true, (128949/500000)⟩, ⟨267, true, (153657/1000000)⟩, ⟨246, true, (126657/500000)⟩, ⟨236, true, (10139/50000)⟩, ⟨569, true, (202789/1000000)⟩, ⟨13, true, (209797/500000)⟩, ⟨39, true, (56937/125000)⟩, ⟨278, true, (174033/1000000)⟩, ⟨469, true, (57663/250000)⟩, ⟨69, true, (47683/500000)⟩, ⟨256, true, (85793/500000)⟩, ⟨379, true, (74547/500000)⟩, ⟨369, true, (168267/1000000)⟩, ⟨347, true, (47357/500000)⟩, ⟨138, true, (34793/250000)⟩, ⟨356, true, (6351/15625)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 29, 30, 32, 34, 35, 41, 42, 44, 45, 47, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [29, 50, 6, 52, 76, 75, 17], ⟨37, true, (220619/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [30, 51, 7, 53, 63, 26, 29], ⟨137, true, (42871/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [31, 52, 8, 54, 28, 9, 25], ⟨367, true, (39053/250000)⟩⟩, ⟨.polynomial 46, [76, 23, 18], ⟨59, true, (78231/200000)⟩⟩, ⟨.polynomial 47, [4, 72, 28], ⟨234, true, (38907/100000)⟩⟩, ⟨.polynomial 1, [19, 10, 64], ⟨123, true, (399509/1000000)⟩⟩, ⟨.polynomial 2, [20, 72, 29], ⟨239, true, (464047/1000000)⟩⟩, ⟨.polynomial 65, [75, 25, 9], ⟨248, true, (199603/500000)⟩⟩]
def state16 : List Endpoint := [⟨248, true, (199603/500000)⟩, ⟨239, true, (464047/1000000)⟩, ⟨123, true, (399509/1000000)⟩, ⟨234, true, (38907/100000)⟩, ⟨59, true, (78231/200000)⟩, ⟨367, true, (39053/250000)⟩, ⟨137, true, (42871/200000)⟩, ⟨37, true, (220619/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [21, 74, 27], ⟨249, true, (288483/500000)⟩⟩, ⟨.polynomial 49, [30, 75, 24], ⟨259, true, (3739/8000)⟩⟩, ⟨.polynomial 50, [15, 22, 11], ⟨127, true, (92593/250000)⟩⟩, ⟨.polynomial 51, [23, 77, 20], ⟨279, true, (80197/200000)⟩⟩, ⟨.polynomial 52, [36, 9, 16], ⟨346, true, (46371/125000)⟩⟩, ⟨.polynomial 53, [74, 10, 23], ⟨356, true, (106771/250000)⟩⟩, ⟨.polynomial 4, [75, 36, 20], ⟨359, true, (112027/250000)⟩⟩, ⟨.polynomial 8, [9, 78, 86, 79, 60], ⟨138, true, (2863/20000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (2863/20000)⟩, ⟨359, true, (112027/250000)⟩, ⟨356, true, (106771/250000)⟩, ⟨346, true, (46371/125000)⟩, ⟨279, true, (80197/200000)⟩, ⟨127, true, (92593/250000)⟩, ⟨259, true, (3739/8000)⟩, ⟨249, true, (288483/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [87, 38, 9, 74, 58], ⟨389, true, (136721/1000000)⟩⟩, ⟨.polynomial 56, [82, 15, 81, 78, 50], ⟨347, true, (19121/200000)⟩⟩, ⟨.polynomial 14, [41, 98, 84, 94, 11, 91, 64], ⟨236, true, (206257/1000000)⟩⟩, ⟨.polynomial 15, [78, 15, 70, 95, 47, 92, 66], ⟨369, true, (171253/1000000)⟩⟩, ⟨.polynomial 66, [81, 12, 78, 90, 80, 88, 65], ⟨578, true, (9539/100000)⟩⟩, ⟨.polynomial 20, [79, 12, 71, 16, 4, 89, 60], ⟨379, true, (15539/100000)⟩⟩, ⟨.polynomial 21, [98, 88, 8, 99, 95, 15, 58], ⟨36, true, (199897/1000000)⟩⟩, ⟨.polynomial 22, [87, 89, 82, 14, 10, 90, 64], ⟨146, true, (200753/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (200753/1000000)⟩, ⟨36, true, (199897/1000000)⟩, ⟨379, true, (15539/100000)⟩, ⟨578, true, (9539/100000)⟩, ⟨369, true, (171253/1000000)⟩, ⟨236, true, (206257/1000000)⟩, ⟨347, true, (19121/200000)⟩, ⟨389, true, (136721/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [86, 90, 83, 14, 10, 91, 65], ⟨156, true, (50077/250000)⟩⟩, ⟨.polynomial 25, [94, 86, 14, 90, 93, 87, 69], ⟨147, true, (113099/500000)⟩⟩, ⟨.polynomial 26, [94, 11, 14, 91, 17, 87, 70], ⟨479, true, (96187/500000)⟩⟩, ⟨.polynomial 28, [107, 86, 100, 21, 105, 89, 75], ⟨256, true, (43891/250000)⟩⟩, ⟨.polynomial 58, [106, 56, 94, 44, 105, 87, 71], ⟨69, true, (97943/1000000)⟩⟩, ⟨.polynomial 29, [99, 27, 86, 23, 97, 91, 64], ⟨257, true, (39321/250000)⟩⟩, ⟨.polynomial 30, [43, 58, 96, 94, 21, 89, 73], ⟨469, true, (116157/500000)⟩⟩, ⟨.polynomial 31, [3, 59, 97, 93, 21, 90, 74], ⟨569, true, (40581/200000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (40581/200000)⟩, ⟨469, true, (116157/500000)⟩, ⟨257, true, (39321/250000)⟩, ⟨69, true, (97943/1000000)⟩, ⟨256, true, (43891/250000)⟩, ⟨479, true, (96187/500000)⟩, ⟨147, true, (113099/500000)⟩, ⟨156, true, (50077/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [27, 82, 23, 90, 25, 34, 66], ⟨278, true, (93249/500000)⟩⟩, ⟨.polynomial 33, [95, 83, 86, 91, 61, 12, 65], ⟨178, true, (7113/62500)⟩⟩, ⟨.polynomial 59, [11, 5, 14], ⟨39, true, (469093/1000000)⟩⟩, ⟨.polynomial 60, [108, 43, 10], ⟨15, true, (106661/250000)⟩⟩, ⟨.polynomial 61, [109, 7, 4], ⟨59, true, (49231/125000)⟩⟩, ⟨.polynomial 36, [37, 105, 19], ⟨234, true, (389961/1000000)⟩⟩, ⟨.polynomial 37, [38, 8, 99], ⟨235, true, (11291/25000)⟩⟩, ⟨.polynomial 62, [20, 44, 98], ⟨123, true, (201493/500000)⟩⟩]
def state20 : List Endpoint := [⟨123, true, (201493/500000)⟩, ⟨235, true, (11291/25000)⟩, ⟨234, true, (389961/1000000)⟩, ⟨59, true, (49231/125000)⟩, ⟨15, true, (106661/250000)⟩, ⟨39, true, (469093/1000000)⟩, ⟨178, true, (7113/62500)⟩, ⟨278, true, (93249/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨123, true, (201493/500000)⟩, ⟨235, true, (11291/25000)⟩, ⟨234, true, (389961/1000000)⟩, ⟨59, true, (49231/125000)⟩, ⟨15, true, (106661/250000)⟩, ⟨39, true, (469093/1000000)⟩, ⟨178, true, (7113/62500)⟩, ⟨278, true, (93249/500000)⟩, ⟨569, true, (40581/200000)⟩, ⟨469, true, (116157/500000)⟩, ⟨257, true, (39321/250000)⟩, ⟨69, true, (97943/1000000)⟩, ⟨256, true, (43891/250000)⟩, ⟨479, true, (96187/500000)⟩, ⟨147, true, (113099/500000)⟩, ⟨156, true, (50077/250000)⟩, ⟨146, true, (200753/1000000)⟩, ⟨36, true, (199897/1000000)⟩, ⟨379, true, (15539/100000)⟩, ⟨578, true, (9539/100000)⟩, ⟨369, true, (171253/1000000)⟩, ⟨236, true, (206257/1000000)⟩, ⟨347, true, (19121/200000)⟩, ⟨138, true, (2863/20000)⟩, ⟨356, true, (106771/250000)⟩, ⟨279, true, (80197/200000)⟩, ⟨137, true, (42871/200000)⟩, ⟨37, true, (220619/1000000)⟩, ⟨237, true, (50339/250000)⟩, ⟨478, true, (132173/1000000)⟩, ⟨27, true, (115879/1000000)⟩, ⟨126, true, (103729/1000000)⟩, ⟨579, true, (103007/500000)⟩, ⟨16, true, (16667/125000)⟩, ⟨57, true, (128949/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 28, 38, 39, 40, 42, 43, 45, 46, 48, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 38, [21, 73, 20], ⟨239, true, (47051/100000)⟩⟩, ⟨.polynomial 63, [76, 8, 30], ⟨248, true, (411671/1000000)⟩⟩, ⟨.polynomial 39, [14, 75, 10], ⟨259, true, (471469/1000000)⟩⟩, ⟨.polynomial 41, [71, 21, 35], ⟨359, true, (113601/250000)⟩⟩, ⟨.polynomial 42, [18, 33, 10], ⟨148, true, (472179/1000000)⟩⟩, ⟨.polynomial 43, [24, 37, 63], ⟨589, true, (98601/250000)⟩⟩, ⟨.polynomial 64, [10], ⟨13, true, (106661/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 75, 41, 34, 86, 43, 67], ⟨179, true, (5741/50000)⟩⟩]
def state21 : List Endpoint := [⟨179, true, (5741/50000)⟩, ⟨13, true, (106661/250000)⟩, ⟨589, true, (98601/250000)⟩, ⟨148, true, (472179/1000000)⟩, ⟨359, true, (113601/250000)⟩, ⟨259, true, (471469/1000000)⟩, ⟨248, true, (411671/1000000)⟩, ⟨239, true, (47051/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [64, 74, 41, 25, 11, 4, 68], ⟨569, true, (104203/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [64, 24, 42, 89, 98, 10, 9], ⟨236, true, (41827/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 25, 43, 90, 98, 87, 86], ⟨246, true, (253317/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [65, 2, 22, 91, 41, 21, 36], ⟨267, true, (81099/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [65, 34, 87, 40, 99, 95, 93], ⟨57, true, (258167/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 35, 88, 41, 25, 37, 48], ⟨567, true, (45351/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [66, 82, 24, 42, 12, 84, 77], ⟨478, true, (66179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 81, 46, 5, 40, 33, 7], ⟨679, true, (2019/12500)⟩⟩]
def state22 : List Endpoint := [⟨679, true, (2019/12500)⟩, ⟨478, true, (66179/500000)⟩, ⟨567, true, (45351/250000)⟩, ⟨57, true, (258167/1000000)⟩, ⟨267, true, (81099/500000)⟩, ⟨246, true, (253317/1000000)⟩, ⟨236, true, (41827/200000)⟩, ⟨569, true, (104203/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 36, 89, 6, 102, 9, 95], ⟨16, true, (134207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 33, 48, 6, 95, 87, 40], ⟨368, true, (107493/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 3, 25, 93, 15, 80, 12], ⟨579, true, (211371/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [64, 34, 50, 31, 94, 83, 33], ⟨467, true, (30421/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 81, 46, 88, 109, 107, 106], ⟨27, true, (58287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 82, 47, 89, 91, 84, 16], ⟨478, true, (8327/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [62, 3, 40, 90, 88, 37, 81], ⟨167, true, (14393/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [62, 81, 36, 1, 25, 101, 22], ⟨237, true, (207029/1000000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (207029/1000000)⟩, ⟨167, true, (14393/125000)⟩, ⟨478, true, (8327/62500)⟩, ⟨27, true, (58287/500000)⟩, ⟨467, true, (30421/250000)⟩, ⟨579, true, (211371/1000000)⟩, ⟨368, true, (107493/1000000)⟩, ⟨16, true, (134207/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [61, 82, 5, 43, 107, 106, 29], ⟨37, true, (223823/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [62, 83, 6, 44, 94, 48, 61], ⟨137, true, (108661/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 84, 7, 45, 50, 8, 46], ⟨367, true, (80261/500000)⟩⟩, ⟨.polynomial 45, [44, 10, 93], ⟨13, true, (13347/31250)⟩⟩, ⟨.polynomial 46, [108, 39, 19], ⟨59, true, (399349/1000000)⟩⟩, ⟨.polynomial 47, [5, 104, 51], ⟨234, true, (197817/500000)⟩⟩, ⟨.polynomial 1, [20, 61, 96], ⟨123, true, (50733/125000)⟩⟩, ⟨.polynomial 2, [21, 104, 51], ⟨239, true, (118347/250000)⟩⟩]
def state24 : List Endpoint := [⟨239, true, (118347/250000)⟩, ⟨123, true, (50733/125000)⟩, ⟨234, true, (197817/500000)⟩, ⟨59, true, (399349/1000000)⟩, ⟨13, true, (13347/31250)⟩, ⟨367, true, (80261/500000)⟩, ⟨137, true, (108661/500000)⟩, ⟨37, true, (223823/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨239, true, (118347/250000)⟩, ⟨123, true, (50733/125000)⟩, ⟨234, true, (197817/500000)⟩, ⟨59, true, (399349/1000000)⟩, ⟨13, true, (13347/31250)⟩, ⟨367, true, (80261/500000)⟩, ⟨137, true, (108661/500000)⟩, ⟨37, true, (223823/1000000)⟩, ⟨237, true, (207029/1000000)⟩, ⟨167, true, (14393/125000)⟩, ⟨478, true, (8327/62500)⟩, ⟨27, true, (58287/500000)⟩, ⟨467, true, (30421/250000)⟩, ⟨579, true, (211371/1000000)⟩, ⟨16, true, (134207/1000000)⟩, ⟨679, true, (2019/12500)⟩, ⟨567, true, (45351/250000)⟩, ⟨57, true, (258167/1000000)⟩, ⟨267, true, (81099/500000)⟩, ⟨246, true, (253317/1000000)⟩, ⟨236, true, (41827/200000)⟩, ⟨569, true, (104203/500000)⟩, ⟨278, true, (93249/500000)⟩, ⟨469, true, (116157/500000)⟩, ⟨256, true, (43891/250000)⟩, ⟨379, true, (15539/100000)⟩, ⟨347, true, (19121/200000)⟩, ⟨126, true, (103729/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 39, 41, 44, 50, 54, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [68, 22, 10], ⟨248, true, (41273/100000)⟩⟩, ⟨.polynomial 48, [20, 67, 24], ⟨249, true, (578631/1000000)⟩⟩, ⟨.polynomial 49, [26, 68, 23], ⟨259, true, (47697/100000)⟩⟩, ⟨.polynomial 50, [30, 21, 12], ⟨127, true, (381071/1000000)⟩⟩, ⟨.polynomial 51, [22, 70, 19], ⟨279, true, (208359/500000)⟩⟩, ⟨.polynomial 52, [31, 10, 17], ⟨346, true, (377811/1000000)⟩⟩, ⟨.polynomial 53, [67, 11, 22], ⟨356, true, (217463/500000)⟩⟩, ⟨.polynomial 4, [68, 32, 20], ⟨359, true, (459761/1000000)⟩⟩]
def state25 : List Endpoint := [⟨359, true, (459761/1000000)⟩, ⟨356, true, (217463/500000)⟩, ⟨346, true, (377811/1000000)⟩, ⟨279, true, (208359/500000)⟩, ⟨127, true, (381071/1000000)⟩, ⟨259, true, (47697/100000)⟩, ⟨249, true, (578631/1000000)⟩, ⟨248, true, (41273/100000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [9, 71, 79, 72, 54], ⟨138, true, (72023/500000)⟩⟩, ⟨.polynomial 55, [80, 34, 9, 67, 52], ⟨389, true, (140207/1000000)⟩⟩, ⟨.polynomial 56, [75, 16, 74, 71, 44], ⟨347, true, (96023/1000000)⟩⟩, ⟨.polynomial 15, [70, 14, 63, 87, 40, 84, 59], ⟨369, true, (21551/125000)⟩⟩, ⟨.polynomial 66, [73, 11, 70, 82, 72, 80, 58], ⟨578, true, (6081/62500)⟩⟩, ⟨.polynomial 20, [71, 11, 64, 15, 3, 81, 53], ⟨379, true, (157041/1000000)⟩⟩, ⟨.polynomial 21, [90, 80, 7, 91, 87, 14, 51], ⟨36, true, (202179/1000000)⟩⟩, ⟨.polynomial 22, [79, 81, 74, 13, 9, 82, 57], ⟨146, true, (201943/1000000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (201943/1000000)⟩, ⟨36, true, (202179/1000000)⟩, ⟨379, true, (157041/1000000)⟩, ⟨578, true, (6081/62500)⟩, ⟨369, true, (21551/125000)⟩, ⟨347, true, (96023/1000000)⟩, ⟨389, true, (140207/1000000)⟩, ⟨138, true, (72023/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 57, [78, 82, 75, 13, 9, 83, 58], ⟨156, true, (202621/1000000)⟩⟩, ⟨.polynomial 25, [86, 78, 13, 82, 85, 79, 62], ⟨147, true, (227953/1000000)⟩⟩, ⟨.polynomial 26, [86, 10, 13, 83, 16, 79, 63], ⟨479, true, (983/5000)⟩⟩, ⟨.polynomial 28, [99, 78, 92, 20, 97, 81, 68], ⟨256, true, (176459/1000000)⟩⟩, ⟨.polynomial 58, [98, 49, 86, 24, 97, 79, 64], ⟨69, true, (99001/1000000)⟩⟩, ⟨.polynomial 29, [91, 27, 78, 22, 89, 83, 57], ⟨257, true, (19823/125000)⟩⟩, ⟨.polynomial 30, [41, 51, 88, 86, 20, 81, 66], ⟨469, true, (232549/1000000)⟩⟩, ⟨.polynomial 67, [25, 74, 21, 81, 23, 33, 58], ⟨278, true, (189583/1000000)⟩⟩]
def state27 : List Endpoint := [⟨278, true, (189583/1000000)⟩, ⟨469, true, (232549/1000000)⟩, ⟨257, true, (19823/125000)⟩, ⟨69, true, (99001/1000000)⟩, ⟨256, true, (176459/1000000)⟩, ⟨479, true, (983/5000)⟩, ⟨147, true, (227953/1000000)⟩, ⟨156, true, (202621/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [9, 3, 12], ⟨39, true, (118397/250000)⟩⟩, ⟨.polynomial 60, [98, 39, 8], ⟨15, true, (107457/250000)⟩⟩, ⟨.polynomial 61, [99, 5, 47], ⟨59, true, (400407/1000000)⟩⟩, ⟨.polynomial 36, [35, 95, 16], ⟨234, true, (99013/250000)⟩⟩, ⟨.polynomial 37, [36, 6, 89], ⟨235, true, (458613/1000000)⟩⟩, ⟨.polynomial 38, [49, 95, 17], ⟨239, true, (474543/1000000)⟩⟩, ⟨.polynomial 39, [10, 96, 51], ⟨259, true, (95573/200000)⟩⟩, ⟨.polynomial 41, [92, 17, 44], ⟨359, true, (115353/250000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (115353/250000)⟩, ⟨259, true, (95573/200000)⟩, ⟨239, true, (474543/1000000)⟩, ⟨235, true, (458613/1000000)⟩, ⟨234, true, (99013/250000)⟩, ⟨59, true, (400407/1000000)⟩, ⟨15, true, (107457/250000)⟩, ⟨39, true, (118397/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [42, 13, 83], ⟨489, true, (26427/62500)⟩⟩, ⟨.polynomial 43, [20, 46, 84], ⟨589, true, (401667/1000000)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (107457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 96, 52, 42, 107, 64, 88], ⟨179, true, (114843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [85, 95, 50, 21, 9, 4, 89], ⟨569, true, (6601/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [85, 20, 51, 110, 119, 8, 38], ⟨236, true, (26429/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [86, 21, 52, 111, 119, 108, 107], ⟨246, true, (6333/25000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [86, 2, 18, 112, 50, 17, 34], ⟨267, true, (165169/1000000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (165169/1000000)⟩, ⟨246, true, (6333/25000)⟩, ⟨236, true, (26429/125000)⟩, ⟨569, true, (6601/31250)⟩, ⟨179, true, (114843/1000000)⟩, ⟨13, true, (107457/250000)⟩, ⟨589, true, (401667/1000000)⟩, ⟨489, true, (26427/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨267, true, (165169/1000000)⟩, ⟨246, true, (6333/25000)⟩, ⟨236, true, (26429/125000)⟩, ⟨569, true, (6601/31250)⟩, ⟨179, true, (114843/1000000)⟩, ⟨13, true, (107457/250000)⟩, ⟨589, true, (401667/1000000)⟩, ⟨489, true, (26427/62500)⟩, ⟨259, true, (95573/200000)⟩, ⟨239, true, (474543/1000000)⟩, ⟨234, true, (99013/250000)⟩, ⟨39, true, (118397/250000)⟩, ⟨278, true, (189583/1000000)⟩, ⟨469, true, (232549/1000000)⟩, ⟨69, true, (99001/1000000)⟩, ⟨256, true, (176459/1000000)⟩, ⟨479, true, (983/5000)⟩, ⟨147, true, (227953/1000000)⟩, ⟨156, true, (202621/1000000)⟩, ⟨146, true, (201943/1000000)⟩, ⟨379, true, (157041/1000000)⟩, ⟨578, true, (6081/62500)⟩, ⟨369, true, (21551/125000)⟩, ⟨347, true, (96023/1000000)⟩, ⟨138, true, (72023/500000)⟩, ⟨356, true, (217463/500000)⟩, ⟨279, true, (208359/500000)⟩, ⟨137, true, (108661/500000)⟩, ⟨237, true, (207029/1000000)⟩, ⟨478, true, (8327/62500)⟩, ⟨126, true, (103729/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 35, 46, 48, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [49, 23, 71, 28, 83, 79, 77], ⟨57, true, (32281/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [50, 24, 72, 29, 16, 26, 32], ⟨567, true, (91333/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [49, 64, 32, 4, 28, 22, 6], ⟨679, true, (41003/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 25, 72, 5, 85, 8, 78], ⟨16, true, (673/5000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 23, 34, 5, 78, 70, 28], ⟨368, true, (107753/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [48, 34, 17, 76, 13, 63, 11], ⟨579, true, (214187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [48, 19, 75, 7, 78, 76], ⟨126, true, (10373/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [48, 25, 0, 22, 78, 67, 24], ⟨467, true, (12221/100000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (12221/100000)⟩, ⟨126, true, (10373/100000)⟩, ⟨579, true, (214187/1000000)⟩, ⟨368, true, (107753/1000000)⟩, ⟨16, true, (673/5000)⟩, ⟨679, true, (41003/250000)⟩, ⟨567, true, (91333/500000)⟩, ⟨57, true, (32281/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 65, 35, 72, 93, 91, 90], ⟨27, true, (116901/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [45, 3, 29, 73, 75, 68, 16], ⟨478, true, (16717/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [46, 4, 30, 74, 72, 28, 65], ⟨167, true, (57931/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [46, 65, 27, 1, 21, 85, 20], ⟨237, true, (104463/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 66, 6, 33, 91, 90, 23], ⟨37, true, (56383/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 67, 7, 34, 78, 37, 45], ⟨137, true, (218033/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 68, 8, 35, 39, 9, 36], ⟨367, true, (32427/200000)⟩⟩, ⟨.polynomial 46, [91, 29, 18], ⟨59, true, (403233/1000000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (403233/1000000)⟩, ⟨367, true, (32427/200000)⟩, ⟨137, true, (218033/1000000)⟩, ⟨37, true, (56383/250000)⟩, ⟨237, true, (104463/500000)⟩, ⟨167, true, (57931/500000)⟩, ⟨478, true, (16717/125000)⟩, ⟨27, true, (116901/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [4, 87, 39], ⟨234, true, (397949/1000000)⟩⟩, ⟨.polynomial 1, [19, 10, 79], ⟨123, true, (204081/500000)⟩⟩, ⟨.polynomial 2, [20, 87, 40], ⟨239, true, (11921/25000)⟩⟩, ⟨.polynomial 65, [90, 31, 9], ⟨248, true, (416319/1000000)⟩⟩, ⟨.polynomial 48, [21, 89, 33], ⟨249, true, (578869/1000000)⟩⟩, ⟨.polynomial 49, [36, 90, 24], ⟨259, true, (480691/1000000)⟩⟩, ⟨.polynomial 50, [15, 22, 11], ⟨127, true, (384761/1000000)⟩⟩, ⟨.polynomial 51, [23, 92, 20], ⟨279, true, (422181/1000000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (422181/1000000)⟩, ⟨127, true, (384761/1000000)⟩, ⟨259, true, (480691/1000000)⟩, ⟨249, true, (578869/1000000)⟩, ⟨248, true, (416319/1000000)⟩, ⟨239, true, (11921/25000)⟩, ⟨123, true, (204081/500000)⟩, ⟨234, true, (397949/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [47, 9, 16], ⟨346, true, (23773/62500)⟩⟩, ⟨.polynomial 53, [89, 10, 23], ⟨356, true, (437801/1000000)⟩⟩, ⟨.polynomial 4, [90, 46, 20], ⟨359, true, (116057/250000)⟩⟩, ⟨.polynomial 8, [9, 93, 101, 94, 76], ⟨138, true, (144369/1000000)⟩⟩, ⟨.polynomial 55, [102, 48, 9, 89, 74], ⟨389, true, (28269/200000)⟩⟩, ⟨.polynomial 56, [97, 15, 96, 93, 66], ⟨347, true, (96123/1000000)⟩⟩, ⟨.polynomial 15, [92, 14, 85, 109, 62, 106, 81], ⟨369, true, (34591/200000)⟩⟩, ⟨.polynomial 66, [95, 11, 92, 104, 94, 102, 80], ⟨578, true, (48901/500000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (48901/500000)⟩, ⟨369, true, (34591/200000)⟩, ⟨347, true, (96123/1000000)⟩, ⟨389, true, (28269/200000)⟩, ⟨138, true, (144369/1000000)⟩, ⟨359, true, (116057/250000)⟩, ⟨356, true, (437801/1000000)⟩, ⟨346, true, (23773/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨578, true, (48901/500000)⟩, ⟨369, true, (34591/200000)⟩, ⟨347, true, (96123/1000000)⟩, ⟨389, true, (28269/200000)⟩, ⟨138, true, (144369/1000000)⟩, ⟨359, true, (116057/250000)⟩, ⟨356, true, (437801/1000000)⟩, ⟨346, true, (23773/62500)⟩, ⟨279, true, (422181/1000000)⟩, ⟨127, true, (384761/1000000)⟩, ⟨259, true, (480691/1000000)⟩, ⟨249, true, (578869/1000000)⟩, ⟨239, true, (11921/25000)⟩, ⟨123, true, (204081/500000)⟩, ⟨234, true, (397949/1000000)⟩, ⟨137, true, (218033/1000000)⟩, ⟨37, true, (56383/250000)⟩, ⟨237, true, (104463/500000)⟩, ⟨478, true, (16717/125000)⟩, ⟨27, true, (116901/1000000)⟩, ⟨126, true, (10373/100000)⟩, ⟨579, true, (214187/1000000)⟩, ⟨16, true, (673/5000)⟩, ⟨57, true, (32281/125000)⟩, ⟨246, true, (6333/25000)⟩, ⟨236, true, (26429/125000)⟩, ⟨569, true, (6601/31250)⟩, ⟨13, true, (107457/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 22, 23, 25, 26, 28, 31, 33, 34, 35, 37, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 20, [57, 11, 50, 14, 3, 67, 39], ⟨379, true, (157561/1000000)⟩⟩, ⟨.polynomial 21, [76, 66, 7, 77, 73, 13, 38], ⟨36, true, (203019/1000000)⟩⟩, ⟨.polynomial 22, [65, 67, 60, 13, 9, 68, 43], ⟨146, true, (10117/50000)⟩⟩, ⟨.polynomial 57, [64, 68, 61, 13, 9, 69, 44], ⟨156, true, (101747/500000)⟩⟩, ⟨.polynomial 25, [72, 64, 13, 68, 71, 65, 48], ⟨147, true, (114279/500000)⟩⟩, ⟨.polynomial 26, [72, 10, 13, 69, 16, 65, 49], ⟨479, true, (198077/1000000)⟩⟩, ⟨.polynomial 28, [85, 64, 78, 19, 83, 67, 54], ⟨256, true, (176783/1000000)⟩⟩, ⟨.polynomial 58, [84, 36, 72, 34, 83, 65, 50], ⟨69, true, (19877/200000)⟩⟩]
def state34 : List Endpoint := [⟨69, true, (19877/200000)⟩, ⟨256, true, (176783/1000000)⟩, ⟨479, true, (198077/1000000)⟩, ⟨147, true, (114279/500000)⟩, ⟨156, true, (101747/500000)⟩, ⟨146, true, (10117/50000)⟩, ⟨36, true, (203019/1000000)⟩, ⟨379, true, (157561/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 29, [77, 23, 64, 21, 75, 69, 44], ⟨257, true, (79489/500000)⟩⟩, ⟨.polynomial 30, [33, 38, 74, 72, 20, 67, 52], ⟨469, true, (29073/125000)⟩⟩, ⟨.polynomial 67, [24, 60, 21, 67, 22, 28, 45], ⟨278, true, (9537/50000)⟩⟩, ⟨.polynomial 59, [9, 3, 12], ⟨39, true, (475359/1000000)⟩⟩, ⟨.polynomial 60, [84, 34, 8], ⟨15, true, (215547/500000)⟩⟩, ⟨.polynomial 61, [85, 5, 39], ⟨59, true, (403617/1000000)⟩⟩, ⟨.polynomial 36, [31, 81, 16], ⟨234, true, (398049/1000000)⟩⟩, ⟨.polynomial 37, [32, 6, 75], ⟨235, true, (57613/125000)⟩⟩]
def state35 : List Endpoint := [⟨235, true, (57613/125000)⟩, ⟨234, true, (398049/1000000)⟩, ⟨59, true, (403617/1000000)⟩, ⟨15, true, (215547/500000)⟩, ⟨39, true, (475359/1000000)⟩, ⟨278, true, (9537/50000)⟩, ⟨469, true, (29073/125000)⟩, ⟨257, true, (79489/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [41, 81, 17], ⟨239, true, (477387/1000000)⟩⟩, ⟨.polynomial 39, [10, 82, 43], ⟨259, true, (96203/200000)⟩⟩, ⟨.polynomial 41, [78, 17, 39], ⟨359, true, (116187/250000)⟩⟩, ⟨.polynomial 68, [37, 13, 69], ⟨489, true, (424813/1000000)⟩⟩, ⟨.polynomial 43, [20, 41, 70], ⟨589, true, (404989/1000000)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (215547/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 82, 45, 38, 93, 51, 74], ⟨179, true, (2297/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [71, 81, 45, 21, 9, 4, 75], ⟨569, true, (26573/125000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (26573/125000)⟩, ⟨179, true, (2297/20000)⟩, ⟨13, true, (215547/500000)⟩, ⟨589, true, (404989/1000000)⟩, ⟨489, true, (424813/1000000)⟩, ⟨359, true, (116187/250000)⟩, ⟨259, true, (96203/200000)⟩, ⟨239, true, (477387/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 20, 46, 96, 105, 8, 37], ⟨236, true, (212441/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 21, 47, 97, 105, 94, 93], ⟨246, true, (253321/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [72, 2, 18, 98, 45, 17, 34], ⟨267, true, (83127/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 29, 94, 44, 106, 102, 100], ⟨57, true, (10331/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [73, 30, 95, 45, 21, 34, 56], ⟨567, true, (45781/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 87, 49, 4, 37, 28, 6], ⟨679, true, (164869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 31, 95, 5, 108, 8, 101], ⟨16, true, (134757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [71, 28, 51, 5, 101, 93, 35], ⟨368, true, (53923/500000)⟩⟩]
def state37 : List Endpoint := [⟨368, true, (53923/500000)⟩, ⟨16, true, (134757/1000000)⟩, ⟨679, true, (164869/1000000)⟩, ⟨567, true, (45781/250000)⟩, ⟨57, true, (10331/40000)⟩, ⟨267, true, (83127/500000)⟩, ⟨246, true, (253321/1000000)⟩, ⟨236, true, (212441/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [71, 50, 21, 99, 14, 86, 11], ⟨579, true, (215587/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [71, 29, 53, 26, 100, 89, 28], ⟨467, true, (24479/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 87, 49, 94, 115, 113, 112], ⟨27, true, (116979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [68, 2, 34, 95, 97, 90, 15], ⟨478, true, (133981/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [69, 3, 35, 96, 94, 32, 87], ⟨167, true, (2903/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [69, 87, 31, 1, 22, 107, 20], ⟨237, true, (52473/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [68, 88, 5, 38, 113, 112, 26], ⟨37, true, (113037/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [69, 89, 6, 39, 100, 43, 68], ⟨137, true, (109141/500000)⟩⟩]
def state38 : List Endpoint := [⟨137, true, (109141/500000)⟩, ⟨37, true, (113037/500000)⟩, ⟨237, true, (52473/250000)⟩, ⟨167, true, (2903/25000)⟩, ⟨478, true, (133981/1000000)⟩, ⟨27, true, (116979/1000000)⟩, ⟨467, true, (24479/200000)⟩, ⟨579, true, (215587/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨137, true, (109141/500000)⟩, ⟨37, true, (113037/500000)⟩, ⟨237, true, (52473/250000)⟩, ⟨167, true, (2903/25000)⟩, ⟨478, true, (133981/1000000)⟩, ⟨27, true, (116979/1000000)⟩, ⟨467, true, (24479/200000)⟩, ⟨579, true, (215587/1000000)⟩, ⟨368, true, (53923/500000)⟩, ⟨16, true, (134757/1000000)⟩, ⟨679, true, (164869/1000000)⟩, ⟨567, true, (45781/250000)⟩, ⟨57, true, (10331/40000)⟩, ⟨267, true, (83127/500000)⟩, ⟨246, true, (253321/1000000)⟩, ⟨236, true, (212441/1000000)⟩, ⟨569, true, (26573/125000)⟩, ⟨13, true, (215547/500000)⟩, ⟨278, true, (9537/50000)⟩, ⟨469, true, (29073/125000)⟩, ⟨69, true, (19877/200000)⟩, ⟨256, true, (176783/1000000)⟩, ⟨379, true, (157561/1000000)⟩, ⟨578, true, (48901/500000)⟩, ⟨369, true, (34591/200000)⟩, ⟨347, true, (96123/1000000)⟩, ⟨356, true, (437801/1000000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 29, 30, 32, 33, 39, 40, 41, 42, 46, 60, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [30, 50, 7, 23, 26, 8, 24], ⟨367, true, (6509/40000)⟩⟩, ⟨.polynomial 46, [73, 21, 17], ⟨59, true, (404969/1000000)⟩⟩, ⟨.polynomial 47, [4, 69, 27], ⟨234, true, (79803/200000)⟩⟩, ⟨.polynomial 1, [18, 30, 61], ⟨123, true, (409171/1000000)⟩⟩, ⟨.polynomial 2, [19, 69, 28], ⟨239, true, (119599/250000)⟩⟩, ⟨.polynomial 65, [72, 23, 9], ⟨248, true, (417721/1000000)⟩⟩, ⟨.polynomial 48, [20, 71, 25], ⟨249, true, (115781/200000)⟩⟩, ⟨.polynomial 49, [28, 72, 23], ⟨259, true, (482367/1000000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (482367/1000000)⟩, ⟨249, true, (115781/200000)⟩, ⟨248, true, (417721/1000000)⟩, ⟨239, true, (119599/250000)⟩, ⟨123, true, (409171/1000000)⟩, ⟨234, true, (79803/200000)⟩, ⟨59, true, (404969/1000000)⟩, ⟨367, true, (6509/40000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [35, 21, 11], ⟨127, true, (48263/125000)⟩⟩, ⟨.polynomial 51, [22, 74, 19], ⟨279, true, (424123/1000000)⟩⟩, ⟨.polynomial 52, [35, 9, 16], ⟨346, true, (381243/1000000)⟩⟩, ⟨.polynomial 53, [71, 10, 22], ⟨356, true, (438849/1000000)⟩⟩, ⟨.polynomial 4, [72, 34, 19], ⟨359, true, (116537/250000)⟩⟩, ⟨.polynomial 8, [9, 75, 83, 76, 58], ⟨138, true, (2258/15625)⟩⟩, ⟨.polynomial 55, [84, 36, 9, 71, 56], ⟨389, true, (8863/62500)⟩⟩, ⟨.polynomial 56, [79, 15, 78, 75, 49], ⟨347, true, (48079/500000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (48079/500000)⟩, ⟨389, true, (8863/62500)⟩, ⟨138, true, (2258/15625)⟩, ⟨359, true, (116537/250000)⟩, ⟨356, true, (438849/1000000)⟩, ⟨346, true, (381243/1000000)⟩, ⟨279, true, (424123/1000000)⟩, ⟨127, true, (48263/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 15, [74, 14, 67, 91, 45, 88, 63], ⟨369, true, (433/2500)⟩⟩, ⟨.polynomial 66, [77, 11, 74, 86, 76, 84, 62], ⟨578, true, (97999/1000000)⟩⟩, ⟨.polynomial 20, [75, 11, 68, 15, 3, 85, 57], ⟨379, true, (78891/500000)⟩⟩, ⟨.polynomial 21, [94, 84, 7, 95, 91, 14, 56], ⟨36, true, (101681/500000)⟩⟩, ⟨.polynomial 22, [83, 85, 78, 13, 9, 86, 61], ⟨146, true, (20247/100000)⟩⟩, ⟨.polynomial 57, [82, 86, 79, 13, 9, 87, 62], ⟨156, true, (50963/250000)⟩⟩, ⟨.polynomial 25, [90, 82, 13, 86, 89, 83, 66], ⟨147, true, (114389/500000)⟩⟩, ⟨.polynomial 26, [90, 10, 13, 87, 16, 83, 67], ⟨479, true, (198637/1000000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (198637/1000000)⟩, ⟨147, true, (114389/500000)⟩, ⟨156, true, (50963/250000)⟩, ⟨146, true, (20247/100000)⟩, ⟨36, true, (101681/500000)⟩, ⟨379, true, (78891/500000)⟩, ⟨578, true, (97999/1000000)⟩, ⟨369, true, (433/2500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 28, [103, 82, 96, 20, 101, 85, 72], ⟨256, true, (7077/40000)⟩⟩, ⟨.polynomial 58, [102, 54, 90, 42, 101, 83, 68], ⟨69, true, (24891/250000)⟩⟩, ⟨.polynomial 29, [95, 26, 82, 22, 93, 87, 62], ⟨257, true, (159137/1000000)⟩⟩, ⟨.polynomial 30, [41, 56, 92, 90, 20, 85, 70], ⟨469, true, (232589/1000000)⟩⟩, ⟨.polynomial 67, [25, 78, 21, 85, 23, 32, 63], ⟨278, true, (47817/250000)⟩⟩, ⟨.polynomial 59, [9, 3, 12], ⟨39, true, (238063/500000)⟩⟩, ⟨.polynomial 60, [102, 39, 8], ⟨15, true, (431609/1000000)⟩⟩, ⟨.polynomial 61, [103, 5, 47], ⟨59, true, (101287/250000)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (101287/250000)⟩, ⟨15, true, (431609/1000000)⟩, ⟨39, true, (238063/500000)⟩, ⟨278, true, (47817/250000)⟩, ⟨469, true, (232589/1000000)⟩, ⟨257, true, (159137/1000000)⟩, ⟨69, true, (24891/250000)⟩, ⟨256, true, (7077/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [34, 99, 16], ⟨234, true, (7981/20000)⟩⟩, ⟨.polynomial 37, [35, 6, 93], ⟨235, true, (462029/1000000)⟩⟩, ⟨.polynomial 38, [49, 99, 17], ⟨239, true, (478641/1000000)⟩⟩, ⟨.polynomial 39, [10, 100, 51], ⟨259, true, (482509/1000000)⟩⟩, ⟨.polynomial 41, [96, 17, 43], ⟨359, true, (466369/1000000)⟩⟩, ⟨.polynomial 68, [41, 13, 87], ⟨489, true, (212809/500000)⟩⟩, ⟨.polynomial 43, [20, 45, 88], ⟨589, true, (203293/500000)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (431609/1000000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (431609/1000000)⟩, ⟨589, true, (203293/500000)⟩, ⟨489, true, (212809/500000)⟩, ⟨359, true, (466369/1000000)⟩, ⟨259, true, (482509/1000000)⟩, ⟨239, true, (478641/1000000)⟩, ⟨235, true, (462029/1000000)⟩, ⟨234, true, (7981/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨13, true, (431609/1000000)⟩, ⟨589, true, (203293/500000)⟩, ⟨489, true, (212809/500000)⟩, ⟨359, true, (466369/1000000)⟩, ⟨259, true, (482509/1000000)⟩, ⟨239, true, (478641/1000000)⟩, ⟨235, true, (462029/1000000)⟩, ⟨234, true, (7981/20000)⟩, ⟨59, true, (101287/250000)⟩, ⟨39, true, (238063/500000)⟩, ⟨278, true, (47817/250000)⟩, ⟨469, true, (232589/1000000)⟩, ⟨257, true, (159137/1000000)⟩, ⟨69, true, (24891/250000)⟩, ⟨256, true, (7077/40000)⟩, ⟨479, true, (198637/1000000)⟩, ⟨147, true, (114389/500000)⟩, ⟨156, true, (50963/250000)⟩, ⟨146, true, (20247/100000)⟩, ⟨36, true, (101681/500000)⟩, ⟨379, true, (78891/500000)⟩, ⟨578, true, (97999/1000000)⟩, ⟨369, true, (433/2500)⟩, ⟨347, true, (48079/500000)⟩, ⟨138, true, (2258/15625)⟩, ⟨356, true, (438849/1000000)⟩, ⟨279, true, (424123/1000000)⟩, ⟨123, true, (409171/1000000)⟩, ⟨137, true, (109141/500000)⟩, ⟨37, true, (113037/500000)⟩, ⟨237, true, (52473/250000)⟩, ⟨478, true, (133981/1000000)⟩, ⟨27, true, (116979/1000000)⟩, ⟨16, true, (134757/1000000)⟩, ⟨57, true, (10331/40000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (11487798557/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 36, 40, 41, 42, 44, 45, 49, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 68, 34, 29, 79, 37, 60], ⟨179, true, (28713/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 67, 34, 20, 9, 4, 61], ⟨569, true, (213219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [57, 19, 35, 82, 91, 8, 29], ⟨236, true, (2129/10000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [58, 20, 36, 83, 91, 80, 79], ⟨246, true, (126661/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [58, 2, 17, 84, 36, 16, 30], ⟨267, true, (83309/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 28, 80, 35, 92, 88, 86], ⟨57, true, (258289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 29, 81, 36, 20, 31, 42], ⟨567, true, (36659/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 73, 42, 4, 33, 27, 6], ⟨679, true, (165179/1000000)⟩⟩]
def state44 : List Endpoint := [⟨679, true, (165179/1000000)⟩, ⟨567, true, (36659/200000)⟩, ⟨57, true, (258289/1000000)⟩, ⟨267, true, (83309/500000)⟩, ⟨246, true, (126661/500000)⟩, ⟨236, true, (2129/10000)⟩, ⟨569, true, (213219/1000000)⟩, ⟨179, true, (28713/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 30, 81, 5, 94, 8, 87], ⟨16, true, (6741/50000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [58, 31, 82, 6, 19, 74, 67], ⟨678, true, (115603/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 28, 45, 6, 88, 80, 34], ⟨368, true, (107887/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [58, 42, 21, 86, 15, 73, 12], ⟨579, true, (216259/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [58, 29, 47, 26, 87, 76, 28], ⟨467, true, (61233/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 74, 41, 81, 102, 100, 99], ⟨27, true, (58503/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [55, 2, 34, 82, 84, 77, 16], ⟨478, true, (419/3125)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [56, 3, 35, 83, 81, 32, 74], ⟨167, true, (29057/250000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (29057/250000)⟩, ⟨478, true, (419/3125)⟩, ⟨27, true, (58503/500000)⟩, ⟨467, true, (61233/500000)⟩, ⟨579, true, (216259/1000000)⟩, ⟨368, true, (107887/1000000)⟩, ⟨678, true, (115603/1000000)⟩, ⟨16, true, (6741/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [56, 74, 31, 1, 23, 94, 21], ⟨237, true, (21033/100000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [55, 75, 5, 38, 100, 99, 26], ⟨37, true, (226297/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [56, 76, 6, 39, 87, 42, 55], ⟨137, true, (27299/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 77, 7, 40, 44, 8, 41], ⟨367, true, (81477/500000)⟩⟩, ⟨.polynomial 46, [100, 33, 18], ⟨59, true, (405783/1000000)⟩⟩, ⟨.polynomial 47, [4, 96, 44], ⟨234, true, (6242/15625)⟩⟩, ⟨.polynomial 1, [19, 57, 88], ⟨123, true, (40963/100000)⟩⟩, ⟨.polynomial 2, [20, 96, 45], ⟨239, true, (4791/10000)⟩⟩]
def state46 : List Endpoint := [⟨239, true, (4791/10000)⟩, ⟨123, true, (40963/100000)⟩, ⟨234, true, (6242/15625)⟩, ⟨59, true, (405783/1000000)⟩, ⟨367, true, (81477/500000)⟩, ⟨137, true, (27299/125000)⟩, ⟨37, true, (226297/1000000)⟩, ⟨237, true, (21033/100000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨239, true, (4791/10000)⟩, ⟨123, true, (40963/100000)⟩, ⟨234, true, (6242/15625)⟩, ⟨59, true, (405783/1000000)⟩, ⟨367, true, (81477/500000)⟩, ⟨137, true, (27299/125000)⟩, ⟨37, true, (226297/1000000)⟩, ⟨237, true, (21033/100000)⟩, ⟨167, true, (29057/250000)⟩, ⟨478, true, (419/3125)⟩, ⟨27, true, (58503/500000)⟩, ⟨467, true, (61233/500000)⟩, ⟨579, true, (216259/1000000)⟩, ⟨678, true, (115603/1000000)⟩, ⟨16, true, (6741/50000)⟩, ⟨679, true, (165179/1000000)⟩, ⟨567, true, (36659/200000)⟩, ⟨57, true, (258289/1000000)⟩, ⟨267, true, (83309/500000)⟩, ⟨246, true, (126661/500000)⟩, ⟨236, true, (2129/10000)⟩, ⟨569, true, (213219/1000000)⟩, ⟨13, true, (431609/1000000)⟩, ⟨278, true, (47817/250000)⟩, ⟨469, true, (232589/1000000)⟩, ⟨256, true, (7077/40000)⟩, ⟨379, true, (78891/500000)⟩, ⟨347, true, (48079/500000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 34, 35, 38, 44, 47, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 113] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [68, 23, 9], ⟨248, true, (104587/250000)⟩⟩, ⟨.polynomial 48, [20, 67, 25], ⟨249, true, (578911/1000000)⟩⟩, ⟨.polynomial 49, [27, 68, 23], ⟨259, true, (60393/125000)⟩⟩, ⟨.polynomial 50, [31, 21, 11], ⟨127, true, (24161/62500)⟩⟩, ⟨.polynomial 51, [22, 70, 19], ⟨279, true, (424797/1000000)⟩⟩, ⟨.polynomial 52, [32, 9, 16], ⟨346, true, (190789/500000)⟩⟩, ⟨.polynomial 53, [67, 10, 22], ⟨356, true, (439249/1000000)⟩⟩, ⟨.polynomial 4, [68, 33, 19], ⟨359, true, (467041/1000000)⟩⟩]
def state47 : List Endpoint := [⟨359, true, (467041/1000000)⟩, ⟨356, true, (439249/1000000)⟩, ⟨346, true, (190789/500000)⟩, ⟨279, true, (424797/1000000)⟩, ⟨127, true, (24161/62500)⟩, ⟨259, true, (60393/125000)⟩, ⟨249, true, (578911/1000000)⟩, ⟨248, true, (104587/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 69, [19, 17, 21], ⟨468, true, (372149/1000000)⟩⟩, ⟨.polynomial 8, [10, 72, 80, 73, 55], ⟨138, true, (2259/15625)⟩⟩, ⟨.polynomial 55, [81, 36, 10, 68, 53], ⟨389, true, (28403/200000)⟩⟩, ⟨.polynomial 15, [70, 14, 63, 85, 41, 84, 59], ⟨369, true, (86657/500000)⟩⟩, ⟨.polynomial 66, [73, 11, 70, 82, 72, 80, 58], ⟨578, true, (12261/125000)⟩⟩, ⟨.polynomial 20, [71, 11, 64, 15, 2, 81, 53], ⟨379, true, (157879/1000000)⟩⟩, ⟨.polynomial 21, [88, 80, 7, 89, 87, 14, 52], ⟨36, true, (101753/500000)⟩⟩, ⟨.polynomial 22, [79, 81, 74, 13, 9, 82, 57], ⟨146, true, (202519/1000000)⟩⟩]
def state48 : List Endpoint := [⟨146, true, (202519/1000000)⟩, ⟨36, true, (101753/500000)⟩, ⟨379, true, (157879/1000000)⟩, ⟨578, true, (12261/125000)⟩, ⟨369, true, (86657/500000)⟩, ⟨389, true, (28403/200000)⟩, ⟨138, true, (2259/15625)⟩, ⟨468, true, (372149/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 57, [78, 82, 75, 13, 9, 83, 58], ⟨156, true, (102003/500000)⟩⟩, ⟨.polynomial 25, [86, 78, 13, 82, 85, 79, 62], ⟨147, true, (45771/200000)⟩⟩, ⟨.polynomial 26, [86, 10, 13, 83, 16, 79, 63], ⟨479, true, (198859/1000000)⟩⟩, ⟨.polynomial 28, [97, 78, 92, 20, 95, 81, 68], ⟨256, true, (17699/100000)⟩⟩, ⟨.polynomial 58, [96, 50, 86, 42, 95, 79, 64], ⟨69, true, (24909/250000)⟩⟩, ⟨.polynomial 29, [91, 26, 78, 22, 89, 83, 58], ⟨257, true, (159209/1000000)⟩⟩, ⟨.polynomial 30, [41, 52, 88, 86, 20, 81, 66], ⟨469, true, (23259/100000)⟩⟩, ⟨.polynomial 70, [52, 81, 14, 84, 79, 27, 55], ⟨347, true, (96211/1000000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (96211/1000000)⟩, ⟨469, true, (23259/100000)⟩, ⟨257, true, (159209/1000000)⟩, ⟨69, true, (24909/250000)⟩, ⟨256, true, (17699/100000)⟩, ⟨479, true, (198859/1000000)⟩, ⟨147, true, (45771/200000)⟩, ⟨156, true, (102003/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 67, [26, 75, 22, 82, 24, 33, 60], ⟨278, true, (95749/500000)⟩⟩, ⟨.polynomial 60, [98, 39, 8], ⟨15, true, (215913/500000)⟩⟩, ⟨.polynomial 61, [99, 5, 47], ⟨59, true, (81171/200000)⟩⟩, ⟨.polynomial 36, [34, 95, 3], ⟨234, true, (399541/1000000)⟩⟩, ⟨.polynomial 37, [35, 6, 89], ⟨235, true, (462539/1000000)⟩⟩, ⟨.polynomial 38, [49, 95, 17], ⟨239, true, (239607/500000)⟩⟩, ⟨.polynomial 71, [49, 96, 7], ⟨249, true, (18091/31250)⟩⟩, ⟨.polynomial 39, [11, 97, 52], ⟨259, true, (483209/1000000)⟩⟩]
def state50 : List Endpoint := [⟨259, true, (483209/1000000)⟩, ⟨249, true, (18091/31250)⟩, ⟨239, true, (239607/500000)⟩, ⟨235, true, (462539/1000000)⟩, ⟨234, true, (399541/1000000)⟩, ⟨59, true, (81171/200000)⟩, ⟨15, true, (215913/500000)⟩, ⟨278, true, (95749/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [93, 18, 44], ⟨359, true, (233569/500000)⟩⟩, ⟨.polynomial 68, [42, 14, 84], ⟨489, true, (425939/1000000)⟩⟩, ⟨.polynomial 43, [21, 46, 85], ⟨589, true, (407347/1000000)⟩⟩, ⟨.polynomial 64, [9], ⟨13, true, (215913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 97, 53, 42, 108, 66, 89], ⟨179, true, (114853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [86, 96, 51, 22, 10, 4, 90], ⟨569, true, (26689/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [86, 21, 52, 111, 117, 9, 39], ⟨236, true, (13319/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [86, 1, 18, 112, 49, 17, 34], ⟨267, true, (41687/250000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (41687/250000)⟩, ⟨236, true, (13319/62500)⟩, ⟨569, true, (26689/125000)⟩, ⟨179, true, (114853/1000000)⟩, ⟨13, true, (215913/500000)⟩, ⟨589, true, (407347/1000000)⟩, ⟨489, true, (425939/1000000)⟩, ⟨359, true, (233569/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨267, true, (41687/250000)⟩, ⟨236, true, (13319/62500)⟩, ⟨569, true, (26689/125000)⟩, ⟨179, true, (114853/1000000)⟩, ⟨13, true, (215913/500000)⟩, ⟨589, true, (407347/1000000)⟩, ⟨489, true, (425939/1000000)⟩, ⟨259, true, (483209/1000000)⟩, ⟨249, true, (18091/31250)⟩, ⟨239, true, (239607/500000)⟩, ⟨234, true, (399541/1000000)⟩, ⟨278, true, (95749/500000)⟩, ⟨347, true, (96211/1000000)⟩, ⟨69, true, (24909/250000)⟩, ⟨256, true, (17699/100000)⟩, ⟨479, true, (198859/1000000)⟩, ⟨147, true, (45771/200000)⟩, ⟨156, true, (102003/500000)⟩, ⟨146, true, (202519/1000000)⟩, ⟨379, true, (157879/1000000)⟩, ⟨578, true, (12261/125000)⟩, ⟨369, true, (86657/500000)⟩, ⟨138, true, (2259/15625)⟩, ⟨356, true, (439249/1000000)⟩, ⟨279, true, (424797/1000000)⟩, ⟨137, true, (27299/125000)⟩, ⟨237, true, (21033/100000)⟩, ⟨478, true, (419/3125)⟩, ⟨246, true, (126661/500000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (10714534653/40000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 33, 35, 45, 47, 49, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [47, 12, 68, 26, 14, 23, 30], ⟨567, true, (45841/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 60, 30, 2, 25, 20, 4], ⟨679, true, (165289/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [45, 23, 68, 3, 79, 6, 74], ⟨16, true, (134847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [46, 24, 69, 4, 14, 61, 54], ⟨678, true, (115671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [46, 22, 33, 32, 75, 67, 26], ⟨368, true, (53953/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [46, 32, 16, 73, 12, 60, 10], ⟨579, true, (216567/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [46, 23, 35, 20, 74, 63, 22], ⟨467, true, (61247/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 61, 32, 68, 86, 85, 84], ⟨27, true, (58509/500000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (58509/500000)⟩, ⟨467, true, (61247/500000)⟩, ⟨579, true, (216567/1000000)⟩, ⟨368, true, (53953/500000)⟩, ⟨678, true, (115671/1000000)⟩, ⟨16, true, (134847/1000000)⟩, ⟨679, true, (165289/1000000)⟩, ⟨567, true, (45841/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [43, 2, 27, 69, 71, 64, 14], ⟨478, true, (3353/25000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [44, 3, 28, 70, 68, 26, 61], ⟨167, true, (58137/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [44, 61, 25, 1, 20, 81, 19], ⟨237, true, (52633/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [43, 62, 5, 31, 73, 33, 42], ⟨137, true, (218441/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 63, 6, 32, 35, 7, 33], ⟨367, true, (20381/125000)⟩⟩, ⟨.polynomial 46, [86, 26, 15], ⟨59, true, (101537/250000)⟩⟩, ⟨.polynomial 47, [3, 82, 26], ⟨234, true, (399743/1000000)⟩⟩, ⟨.polynomial 1, [16, 44, 74], ⟨123, true, (204917/500000)⟩⟩]
def state53 : List Endpoint := [⟨123, true, (204917/500000)⟩, ⟨234, true, (399743/1000000)⟩, ⟨59, true, (101537/250000)⟩, ⟨367, true, (20381/125000)⟩, ⟨137, true, (218441/1000000)⟩, ⟨237, true, (52633/250000)⟩, ⟨167, true, (58137/500000)⟩, ⟨478, true, (3353/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [17, 82, 37], ⟨239, true, (239709/500000)⟩⟩, ⟨.polynomial 65, [85, 28, 8], ⟨248, true, (209309/500000)⟩⟩, ⟨.polynomial 49, [32, 84, 20], ⟨259, true, (241751/500000)⟩⟩, ⟨.polynomial 50, [48, 19, 9], ⟨127, true, (6043/15625)⟩⟩, ⟨.polynomial 51, [20, 86, 18], ⟨279, true, (425037/1000000)⟩⟩, ⟨.polynomial 52, [33, 8, 14], ⟨346, true, (381753/1000000)⟩⟩, ⟨.polynomial 53, [83, 9, 21], ⟨356, true, (109853/250000)⟩⟩, ⟨.polynomial 4, [84, 42, 17], ⟨359, true, (233723/500000)⟩⟩]
def state54 : List Endpoint := [⟨359, true, (233723/500000)⟩, ⟨356, true, (109853/250000)⟩, ⟨346, true, (381753/1000000)⟩, ⟨279, true, (425037/1000000)⟩, ⟨127, true, (6043/15625)⟩, ⟨259, true, (241751/500000)⟩, ⟨248, true, (209309/500000)⟩, ⟨239, true, (239709/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 69, [17, 15, 20], ⟨468, true, (74457/200000)⟩⟩, ⟨.polynomial 8, [9, 88, 96, 89, 72], ⟨138, true, (28921/200000)⟩⟩, ⟨.polynomial 55, [97, 45, 9, 84, 70], ⟨389, true, (142107/1000000)⟩⟩, ⟨.polynomial 15, [86, 13, 79, 101, 58, 100, 76], ⟨369, true, (86683/500000)⟩⟩, ⟨.polynomial 66, [89, 10, 86, 98, 88, 96, 75], ⟨578, true, (49063/500000)⟩⟩, ⟨.polynomial 20, [87, 37, 80, 14, 2, 97, 70], ⟨379, true, (19741/125000)⟩⟩, ⟨.polynomial 21, [104, 96, 7, 105, 103, 13, 69], ⟨36, true, (203569/1000000)⟩⟩, ⟨.polynomial 22, [95, 97, 90, 39, 9, 98, 74], ⟨146, true, (12659/62500)⟩⟩]
def state55 : List Endpoint := [⟨146, true, (12659/62500)⟩, ⟨36, true, (203569/1000000)⟩, ⟨379, true, (19741/125000)⟩, ⟨578, true, (49063/500000)⟩, ⟨369, true, (86683/500000)⟩, ⟨389, true, (142107/1000000)⟩, ⟨138, true, (28921/200000)⟩, ⟨468, true, (74457/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨146, true, (12659/62500)⟩, ⟨36, true, (203569/1000000)⟩, ⟨379, true, (19741/125000)⟩, ⟨578, true, (49063/500000)⟩, ⟨369, true, (86683/500000)⟩, ⟨138, true, (28921/200000)⟩, ⟨468, true, (74457/200000)⟩, ⟨359, true, (233723/500000)⟩, ⟨356, true, (109853/250000)⟩, ⟨279, true, (425037/1000000)⟩, ⟨127, true, (6043/15625)⟩, ⟨259, true, (241751/500000)⟩, ⟨239, true, (239709/500000)⟩, ⟨123, true, (204917/500000)⟩, ⟨234, true, (399743/1000000)⟩, ⟨367, true, (20381/125000)⟩, ⟨137, true, (218441/1000000)⟩, ⟨237, true, (52633/250000)⟩, ⟨478, true, (3353/25000)⟩, ⟨27, true, (58509/500000)⟩, ⟨579, true, (216567/1000000)⟩, ⟨16, true, (134847/1000000)⟩, ⟨236, true, (13319/62500)⟩, ⟨569, true, (26689/125000)⟩, ⟨179, true, (114853/1000000)⟩, ⟨13, true, (215913/500000)⟩, ⟨249, true, (18091/31250)⟩, ⟨246, true, (126661/500000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (341285197589/500000000000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 26, 29, 33, 34, 35, 36, 40, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 57, [59, 63, 56, 11, 8, 64, 41], ⟨156, true, (204073/1000000)⟩⟩, ⟨.polynomial 25, [67, 59, 11, 63, 66, 60, 45], ⟨147, true, (57221/250000)⟩⟩, ⟨.polynomial 26, [67, 9, 11, 64, 28, 60, 46], ⟨479, true, (49737/250000)⟩⟩, ⟨.polynomial 28, [78, 59, 73, 16, 76, 62, 51], ⟨256, true, (177019/1000000)⟩⟩, ⟨.polynomial 58, [77, 34, 67, 29, 76, 60, 47], ⟨69, true, (99667/1000000)⟩⟩, ⟨.polynomial 29, [72, 21, 59, 18, 70, 64, 41], ⟨257, true, (159241/1000000)⟩⟩, ⟨.polynomial 70, [35, 61, 12, 64, 59, 21, 38], ⟨347, true, (24061/250000)⟩⟩, ⟨.polynomial 67, [21, 56, 33, 62, 19, 25, 42], ⟨278, true, (191603/1000000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (191603/1000000)⟩, ⟨347, true, (24061/250000)⟩, ⟨257, true, (159241/1000000)⟩, ⟨69, true, (99667/1000000)⟩, ⟨256, true, (177019/1000000)⟩, ⟨479, true, (49737/250000)⟩, ⟨147, true, (57221/250000)⟩, ⟨156, true, (204073/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [78, 29, 7], ⟨15, true, (5399/12500)⟩⟩, ⟨.polynomial 61, [79, 4, 32], ⟨59, true, (406179/1000000)⟩⟩, ⟨.polynomial 36, [27, 75, 3], ⟨234, true, (12493/31250)⟩⟩, ⟨.polynomial 37, [28, 5, 69], ⟨235, true, (462773/1000000)⟩⟩, ⟨.polynomial 38, [34, 75, 16], ⟨239, true, (47947/100000)⟩⟩, ⟨.polynomial 39, [9, 76, 36], ⟨259, true, (483531/1000000)⟩⟩, ⟨.polynomial 41, [72, 16, 34], ⟨359, true, (93499/200000)⟩⟩, ⟨.polynomial 68, [33, 12, 64], ⟨489, true, (106517/250000)⟩⟩]
def state57 : List Endpoint := [⟨489, true, (106517/250000)⟩, ⟨359, true, (93499/200000)⟩, ⟨259, true, (483531/1000000)⟩, ⟨239, true, (47947/100000)⟩, ⟨235, true, (462773/1000000)⟩, ⟨234, true, (12493/31250)⟩, ⟨59, true, (406179/1000000)⟩, ⟨15, true, (5399/12500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 43, [19, 36, 65], ⟨589, true, (407693/1000000)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (5399/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [66, 74, 39, 19, 8, 3, 69], ⟨569, true, (106823/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [66, 18, 40, 89, 95, 7, 32], ⟨236, true, (53299/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [66, 1, 15, 90, 39, 14, 29], ⟨267, true, (166797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [66, 14, 86, 38, 17, 29, 50], ⟨567, true, (91697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 78, 50, 2, 31, 24, 46], ⟨679, true, (165331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [64, 27, 86, 3, 97, 5, 92], ⟨16, true, (134859/1000000)⟩⟩]
def state58 : List Endpoint := [⟨16, true, (134859/1000000)⟩, ⟨679, true, (165331/1000000)⟩, ⟨567, true, (91697/500000)⟩, ⟨267, true, (166797/1000000)⟩, ⟨236, true, (53299/250000)⟩, ⟨569, true, (106823/500000)⟩, ⟨13, true, (5399/12500)⟩, ⟨589, true, (407693/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [65, 28, 87, 4, 16, 79, 73], ⟨678, true, (57851/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 25, 53, 52, 93, 85, 30], ⟨368, true, (53957/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [65, 44, 18, 91, 12, 78, 9], ⟨579, true, (43341/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [65, 26, 55, 23, 92, 81, 25], ⟨467, true, (24501/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [62, 1, 30, 86, 88, 81, 12], ⟨478, true, (16767/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [62, 78, 26, 0, 18, 97, 16], ⟨237, true, (210623/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [61, 79, 3, 33, 89, 35, 60], ⟨137, true, (218463/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 80, 4, 34, 39, 5, 35], ⟨367, true, (163087/1000000)⟩⟩]
def state59 : List Endpoint := [⟨367, true, (163087/1000000)⟩, ⟨137, true, (218463/1000000)⟩, ⟨237, true, (210623/1000000)⟩, ⟨478, true, (16767/125000)⟩, ⟨467, true, (24501/200000)⟩, ⟨579, true, (43341/200000)⟩, ⟨368, true, (53957/500000)⟩, ⟨678, true, (57851/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨367, true, (163087/1000000)⟩, ⟨137, true, (218463/1000000)⟩, ⟨237, true, (210623/1000000)⟩, ⟨478, true, (16767/125000)⟩, ⟨467, true, (24501/200000)⟩, ⟨579, true, (43341/200000)⟩, ⟨678, true, (57851/500000)⟩, ⟨16, true, (134859/1000000)⟩, ⟨679, true, (165331/1000000)⟩, ⟨567, true, (91697/500000)⟩, ⟨267, true, (166797/1000000)⟩, ⟨236, true, (53299/250000)⟩, ⟨569, true, (106823/500000)⟩, ⟨13, true, (5399/12500)⟩, ⟨278, true, (191603/1000000)⟩, ⟨347, true, (24061/250000)⟩, ⟨69, true, (99667/1000000)⟩, ⟨256, true, (177019/1000000)⟩, ⟨379, true, (19741/125000)⟩, ⟨369, true, (86683/500000)⟩, ⟨249, true, (18091/31250)⟩, ⟨246, true, (126661/500000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨568, false, (8150874617/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (154711841/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 24, 25, 27, 28, 34, 36, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [61, 16, 12], ⟨59, true, (406313/1000000)⟩⟩, ⟨.polynomial 47, [3, 58, 16], ⟨234, true, (399867/1000000)⟩⟩, ⟨.polynomial 1, [13, 24, 50], ⟨123, true, (204963/500000)⟩⟩, ⟨.polynomial 2, [14, 58, 22], ⟨239, true, (239781/500000)⟩⟩, ⟨.polynomial 65, [61, 18, 7], ⟨248, true, (418739/1000000)⟩⟩, ⟨.polynomial 49, [22, 60, 17], ⟨259, true, (96733/200000)⟩⟩, ⟨.polynomial 51, [16, 61, 14], ⟨279, true, (53141/125000)⟩⟩, ⟨.polynomial 52, [22, 7, 11], ⟨346, true, (95459/250000)⟩⟩]
def state60 : List Endpoint := [⟨346, true, (95459/250000)⟩, ⟨279, true, (53141/125000)⟩, ⟨259, true, (96733/200000)⟩, ⟨248, true, (418739/1000000)⟩, ⟨239, true, (239781/500000)⟩, ⟨123, true, (204963/500000)⟩, ⟨234, true, (399867/1000000)⟩, ⟨59, true, (406313/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 53, [58, 8, 17], ⟨356, true, (439481/1000000)⟩⟩, ⟨.polynomial 4, [59, 27, 14], ⟨359, true, (467633/1000000)⟩⟩, ⟨.polynomial 69, [14, 13, 16], ⟨468, true, (372343/1000000)⟩⟩, ⟨.polynomial 8, [8, 63, 70, 64, 49], ⟨138, true, (72309/500000)⟩⟩, ⟨.polynomial 55, [71, 30, 8, 59, 47], ⟨389, true, (2843/20000)⟩⟩, ⟨.polynomial 15, [61, 12, 55, 75, 37, 74, 52], ⟨369, true, (173389/1000000)⟩⟩, ⟨.polynomial 66, [64, 9, 61, 72, 63, 71, 52], ⟨578, true, (98143/1000000)⟩⟩, ⟨.polynomial 20, [62, 35, 56, 13, 2, 72, 47], ⟨379, true, (157951/1000000)⟩⟩]
def state61 : List Endpoint := [⟨379, true, (157951/1000000)⟩, ⟨578, true, (98143/1000000)⟩, ⟨369, true, (173389/1000000)⟩, ⟨389, true, (2843/20000)⟩, ⟨138, true, (72309/500000)⟩, ⟨468, true, (372343/1000000)⟩, ⟨359, true, (467633/1000000)⟩, ⟨356, true, (439481/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 21, [78, 71, 7, 79, 77, 12, 47], ⟨36, true, (203597/1000000)⟩⟩, ⟨.polynomial 22, [70, 72, 65, 37, 9, 73, 51], ⟨146, true, (50639/250000)⟩⟩, ⟨.polynomial 57, [69, 73, 66, 12, 9, 74, 52], ⟨156, true, (204103/1000000)⟩⟩, ⟨.polynomial 26, [76, 9, 12, 73, 39, 69, 56], ⟨479, true, (99493/500000)⟩⟩, ⟨.polynomial 28, [86, 68, 81, 17, 84, 71, 60], ⟨256, true, (22129/125000)⟩⟩, ⟨.polynomial 58, [85, 45, 76, 34, 84, 69, 57], ⟨69, true, (623/6250)⟩⟩, ⟨.polynomial 29, [80, 23, 68, 19, 79, 73, 52], ⟨257, true, (31851/200000)⟩⟩, ⟨.polynomial 70, [46, 70, 12, 73, 68, 23, 49], ⟨347, true, (48129/500000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (48129/500000)⟩, ⟨257, true, (31851/200000)⟩, ⟨69, true, (623/6250)⟩, ⟨256, true, (22129/125000)⟩, ⟨479, true, (99493/500000)⟩, ⟨156, true, (204103/1000000)⟩, ⟨146, true, (50639/250000)⟩, ⟨36, true, (203597/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨347, true, (48129/500000)⟩, ⟨257, true, (31851/200000)⟩, ⟨69, true, (623/6250)⟩, ⟨256, true, (22129/125000)⟩, ⟨479, true, (99493/500000)⟩, ⟨156, true, (204103/1000000)⟩, ⟨146, true, (50639/250000)⟩, ⟨36, true, (203597/1000000)⟩, ⟨379, true, (157951/1000000)⟩, ⟨578, true, (98143/1000000)⟩, ⟨369, true, (173389/1000000)⟩, ⟨138, true, (72309/500000)⟩, ⟨356, true, (439481/1000000)⟩, ⟨239, true, (239781/500000)⟩, ⟨123, true, (204963/500000)⟩, ⟨234, true, (399867/1000000)⟩, ⟨237, true, (210623/1000000)⟩, ⟨478, true, (16767/125000)⟩, ⟨579, true, (43341/200000)⟩, ⟨16, true, (134859/1000000)⟩, ⟨236, true, (53299/250000)⟩, ⟨569, true, (106823/500000)⟩, ⟨249, true, (18091/31250)⟩, ⟨246, true, (126661/500000)⟩, ⟨126, true, (10373/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (167159/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 21, 22, 26, 27, 29, 31, 35, 36, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 89, 91] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 67, [15, 38, 22, 44, 13, 17, 30], ⟨278, true, (191651/1000000)⟩⟩, ⟨.polynomial 60, [56, 20, 6], ⟨15, true, (215981/500000)⟩⟩, ⟨.polynomial 61, [57, 4, 23], ⟨59, true, (203163/500000)⟩⟩, ⟨.polynomial 36, [19, 54, 3], ⟨234, true, (399881/1000000)⟩⟩, ⟨.polynomial 37, [20, 5, 50], ⟨235, true, (231439/500000)⟩⟩, ⟨.polynomial 38, [25, 54, 15], ⟨239, true, (95917/200000)⟩⟩, ⟨.polynomial 39, [9, 55, 27], ⟨259, true, (241839/500000)⟩⟩, ⟨.polynomial 41, [53, 15, 25], ⟨359, true, (58457/125000)⟩⟩]
def state63 : List Endpoint := [⟨359, true, (58457/125000)⟩, ⟨259, true, (241839/500000)⟩, ⟨239, true, (95917/200000)⟩, ⟨235, true, (231439/500000)⟩, ⟨234, true, (399881/1000000)⟩, ⟨59, true, (203163/500000)⟩, ⟨15, true, (215981/500000)⟩, ⟨278, true, (191651/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 68, [25, 12, 46], ⟨489, true, (213061/500000)⟩⟩, ⟨.polynomial 43, [18, 27, 47], ⟨589, true, (50981/125000)⟩⟩, ⟨.polynomial 64, [8], ⟨13, true, (215981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [48, 56, 30, 18, 8, 3, 51], ⟨569, true, (106853/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [48, 17, 31, 67, 70, 7, 26], ⟨236, true, (213237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [48, 13, 64, 29, 16, 25, 38], ⟨567, true, (91703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [48, 24, 63, 1, 71, 3, 68], ⟨16, true, (8429/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 21, 39, 38, 68, 63, 26], ⟨368, true, (53959/500000)⟩⟩]
def state64 : List Endpoint := [⟨368, true, (53959/500000)⟩, ⟨16, true, (8429/62500)⟩, ⟨567, true, (91703/500000)⟩, ⟨236, true, (213237/1000000)⟩, ⟨569, true, (106853/500000)⟩, ⟨13, true, (215981/500000)⟩, ⟨589, true, (50981/125000)⟩, ⟨489, true, (213061/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [48, 33, 15, 67, 9, 57, 6], ⟨579, true, (108383/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [46, 0, 25, 63, 65, 59, 8], ⟨478, true, (134143/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [46, 56, 22, 0, 14, 71, 12], ⟨237, true, (26333/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [46, 57, 2, 28, 66, 30, 45], ⟨137, true, (218473/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [47, 58, 3, 29, 32, 4, 30], ⟨367, true, (5097/31250)⟩⟩, ⟨.polynomial 46, [76, 23, 9], ⟨59, true, (203193/500000)⟩⟩, ⟨.polynomial 47, [3, 73, 22], ⟨234, true, (199961/500000)⟩⟩, ⟨.polynomial 1, [10, 47, 68], ⟨123, true, (409967/1000000)⟩⟩]
def state65 : List Endpoint := [⟨123, true, (409967/1000000)⟩, ⟨234, true, (199961/500000)⟩, ⟨59, true, (203193/500000)⟩, ⟨367, true, (5097/31250)⟩, ⟨137, true, (218473/1000000)⟩, ⟨237, true, (26333/125000)⟩, ⟨478, true, (134143/1000000)⟩, ⟨579, true, (108383/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨123, true, (409967/1000000)⟩, ⟨234, true, (199961/500000)⟩, ⟨59, true, (203193/500000)⟩, ⟨367, true, (5097/31250)⟩, ⟨137, true, (218473/1000000)⟩, ⟨237, true, (26333/125000)⟩, ⟨478, true, (134143/1000000)⟩, ⟨16, true, (8429/62500)⟩, ⟨567, true, (91703/500000)⟩, ⟨236, true, (213237/1000000)⟩, ⟨569, true, (106853/500000)⟩, ⟨256, true, (22129/125000)⟩, ⟨369, true, (173389/1000000)⟩, ⟨249, true, (18091/31250)⟩, ⟨139, true, (167159/1000000)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 27, 34, 46, 50, 54, 55, 58, 60, 62, 63, 67, 68, 69, 70, 71, 73, 74, 75, 76, 79, 80, 82] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 2, [9, 26, 12], ⟨239, true, (239813/500000)⟩⟩, ⟨.polynomial 49, [12, 27, 11], ⟨259, true, (241869/500000)⟩⟩, ⟨.polynomial 53, [26, 5, 10], ⟨356, true, (43951/100000)⟩⟩, ⟨.polynomial 15, [26, 5, 23, 34, 17, 33, 21], ⟨369, true, (173399/1000000)⟩⟩, ⟨.polynomial 57, [29, 30, 27, 2, 1, 31, 21], ⟨156, true, (204117/1000000)⟩⟩, ⟨.polynomial 29, [34, 9, 26, 5, 33, 30, 21], ⟨257, true, (79631/500000)⟩⟩, ⟨.polynomial 67, [7, 25, 19, 28, 5, 12, 21], ⟨278, true, (23959/125000)⟩⟩, ⟨.polynomial 37, [12, 1, 31], ⟨235, true, (231463/500000)⟩⟩]
def state66 : List Endpoint := [⟨235, true, (231463/500000)⟩, ⟨278, true, (23959/125000)⟩, ⟨257, true, (79631/500000)⟩, ⟨156, true, (204117/1000000)⟩, ⟨369, true, (173399/1000000)⟩, ⟨356, true, (43951/100000)⟩, ⟨259, true, (241869/500000)⟩, ⟨239, true, (239813/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 63, [36, 1, 14], ⟨248, true, (83763/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [27, 4, 16, 39, 41, 1, 9], ⟨236, true, (42651/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [27, 6, 36, 0, 3, 32, 29], ⟨678, true, (57861/500000)⟩⟩]
def state67 : List Endpoint := [⟨678, true, (57861/500000)⟩, ⟨236, true, (42651/200000)⟩, ⟨248, true, (83763/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-83763/200000),[])]
def factor1 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-57861/500000),[])]
def factor2 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨248, true, (83763/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((83763/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (57861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((57861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((120267/200000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((281391/500000),(156699/200000)), ((83293/250000),(110777/200000)), ((101431/125000),1), ((31/251),(390939/1000000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

def cutGroup0 : List Cut := [⟨0,3,true,(120267/200000)⟩, ⟨1,9,true,(83293/250000)⟩, ⟨1,11,false,(390939/1000000)⟩, ⟨2,8,true,(281391/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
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
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmpmmpppm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmpppmm
