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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmpppmm

/-! The scalar contradiction of the HA/RE route BoundsRpmpmmpppmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmpppmmh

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

def splitBox : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((328507/500000),(220/251)), ((74187017/100400000),(220/251)), ((328507/500000),(220/251)), ((733371/1000000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((281391/500000),(156699/200000)), ((83293/250000),(110777/200000)), ((101431/125000),1), ((31/251),(390939/1000000)), ((31/251),(365079/1000000)), ((175409/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-151385691/781250000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-365564617/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-29832500511/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((4642877508719/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-416657693/1600000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7231919685999/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-164951343183/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-462420638529/3137500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-271553671989/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-894967637396661/12600200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (8507342571/12600200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (34093457/62750000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (21605027/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (23730057393/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (2575304582477/12550000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (97100463/787512500)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (12252743981184907/25200400000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (1999599148437/10040000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (64603043781347/125500000000000)⟩, ⟨249, true, (27846439527577/50200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (24662218653/200000000000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (224968935939/500000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨59, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (151385691/781250000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (3005209037/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (8507342571/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((8507342571/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (5380890389/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((5380890389/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (34093457/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((34093457/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (5336938929/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((5336938929/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25534387033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25534387033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((33131449/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51361471943/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51361471943/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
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
    floor_seed hs (5,7,9) false (23730057393/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 9 true
              [(1,[8, 13]), (-1,[8]), (-1,[4, 13]), (-1,[9, 12]), (1,[4, 9]), (1,[12])] ((-23730057393/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (133989408341/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-133989408341/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (2575304582477/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-2575304582477/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (97100463/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-97100463/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-332739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (12252743981184907/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-12252743981184907/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (184990304405401/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-184990304405401/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (1999599148437/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1999599148437/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (64603043781347/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-64603043781347/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (27846439527577/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-27846439527577/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (739939847/1008016000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-739939847/1008016000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11639528057/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11639528057/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,6) true (24662218653/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-24662218653/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (224968935939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-224968935939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (10105197671/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-10105197671/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (233371/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-233371/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (151385691/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-151385691/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (175651326449/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-175651326449/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (328507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-328507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (26497467593619/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-26497467593619/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5437679/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5437679/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (3144361/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-3144361/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (3005209037/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-3005209037/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5966112967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5966112967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5027797527/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5027797527/25200400000))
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (-1,[34, 247]), (1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (-1,[56, 124]), (1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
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
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(-1,[134]), (-1,[136]), (1,[346]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(-1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (1,[379, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C78

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    signed_clause hs C78.terms (by simpa [C78.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 78, 41], ⟨49, true, (391203/1000000)⟩⟩, ⟨.polynomial 1, [75, 67, 51], ⟨123, true, (309311/1000000)⟩⟩, ⟨.polynomial 2, [76, 63, 51], ⟨239, true, (309311/1000000)⟩⟩, ⟨.polynomial 3, [65, 64, 33], ⟨289, true, (385163/1000000)⟩⟩, ⟨.polynomial 4, [56, 51, 40], ⟨359, true, (6093/20000)⟩⟩, ⟨.polynomial 5, [44, 42, 37], ⟨158, true, (226989/500000)⟩⟩, ⟨.polynomial 6, [77, 67, 76, 70, 20], ⟨126, true, (52231/500000)⟩⟩, ⟨.polynomial 7, [5, 63, 80, 65, 28], ⟨138, true, (73719/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (73719/500000)⟩, ⟨126, true, (52231/500000)⟩, ⟨158, true, (226989/500000)⟩, ⟨359, true, (6093/20000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨239, true, (309311/1000000)⟩, ⟨123, true, (309311/1000000)⟩, ⟨49, true, (391203/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [105, 65, 98, 77, 29], ⟨47, true, (102491/1000000)⟩⟩, ⟨.polynomial 9, [80, 59, 2, 67, 14], ⟨123, true, (337509/1000000)⟩⟩, ⟨.polynomial 9, [81, 60, 3, 68, 29], ⟨146, true, (220089/1000000)⟩⟩, ⟨.polynomial 10, [78, 61, 4, 65, 30], ⟨156, true, (176527/1000000)⟩⟩, ⟨.polynomial 11, [83, 50, 76, 58, 25], ⟨149, true, (100147/1000000)⟩⟩, ⟨.polynomial 12, [71, 46, 63, 0, 18], ⟨139, true, (1809/10000)⟩⟩, ⟨.polynomial 13, [8, 47, 52, 48, 15], ⟨189, true, (121907/1000000)⟩⟩, ⟨.polynomial 14, [101, 44, 91, 63, 37], ⟨389, true, (58661/500000)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (58661/500000)⟩, ⟨189, true, (121907/1000000)⟩, ⟨139, true, (1809/10000)⟩, ⟨149, true, (100147/1000000)⟩, ⟨156, true, (176527/1000000)⟩, ⟨146, true, (220089/1000000)⟩, ⟨123, true, (337509/1000000)⟩, ⟨47, true, (102491/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [64, 15, 45, 106, 0, 7, 41], ⟨379, true, (129477/1000000)⟩⟩, ⟨.polynomial 16, [7, 99, 67, 113, 10, 106, 41], ⟨236, true, (89119/500000)⟩⟩, ⟨.polynomial 17, [68, 99, 51, 107, 4, 100, 42], ⟨369, true, (31477/200000)⟩⟩, ⟨.polynomial 18, [108, 88, 71, 116, 106, 91, 40], ⟨57, true, (174937/1000000)⟩⟩, ⟨.polynomial 19, [72, 88, 3, 92, 15, 89, 41], ⟨579, true, (78669/500000)⟩⟩, ⟨.polynomial 20, [53, 96, 69, 92, 13, 90, 36], ⟨137, true, (81763/500000)⟩⟩, ⟨.polynomial 21, [107, 15, 67, 117, 104, 93, 35], ⟨46, true, (1541/12500)⟩⟩, ⟨.polynomial 22, [112, 84, 76, 114, 105, 20, 49], ⟨259, true, (60349/200000)⟩⟩]
def state2 : List Endpoint := [⟨259, true, (60349/200000)⟩, ⟨46, true, (1541/12500)⟩, ⟨137, true, (81763/500000)⟩, ⟨579, true, (78669/500000)⟩, ⟨57, true, (174937/1000000)⟩, ⟨369, true, (31477/200000)⟩, ⟨236, true, (89119/500000)⟩, ⟨379, true, (129477/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [53, 82, 9, 81, 55, 80, 33], ⟨178, true, (109213/1000000)⟩⟩, ⟨.polynomial 24, [122, 77, 94, 114, 118, 84, 45], ⟨47, true, (24287/200000)⟩⟩, ⟨.polynomial 25, [55, 115, 102, 78, 103, 77, 33], ⟨78, true, (21397/125000)⟩⟩, ⟨.polynomial 26, [98, 79, 92, 86, 96, 81, 47], ⟨147, true, (21757/100000)⟩⟩, ⟨.polynomial 26, [99, 80, 93, 87, 97, 82, 32], ⟨235, true, (301529/1000000)⟩⟩, ⟨.polynomial 27, [98, 24, 89, 88, 97, 81, 49], ⟨479, true, (151899/1000000)⟩⟩, ⟨.polynomial 28, [126, 80, 112, 20, 124, 84, 57], ⟨256, true, (166827/1000000)⟩⟩, ⟨.polynomial 29, [103, 9, 75, 21, 100, 85, 41], ⟨257, true, (17499/125000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (17499/125000)⟩, ⟨256, true, (166827/1000000)⟩, ⟨479, true, (151899/1000000)⟩, ⟨235, true, (301529/1000000)⟩, ⟨147, true, (21757/100000)⟩, ⟨78, true, (21397/125000)⟩, ⟨47, true, (24287/200000)⟩, ⟨178, true, (109213/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨257, true, (17499/125000)⟩, ⟨256, true, (166827/1000000)⟩, ⟨479, true, (151899/1000000)⟩, ⟨235, true, (301529/1000000)⟩, ⟨147, true, (21757/100000)⟩, ⟨78, true, (21397/125000)⟩, ⟨47, true, (24287/200000)⟩, ⟨178, true, (109213/1000000)⟩, ⟨259, true, (60349/200000)⟩, ⟨46, true, (1541/12500)⟩, ⟨137, true, (81763/500000)⟩, ⟨579, true, (78669/500000)⟩, ⟨57, true, (174937/1000000)⟩, ⟨369, true, (31477/200000)⟩, ⟨236, true, (89119/500000)⟩, ⟨389, true, (58661/500000)⟩, ⟨139, true, (1809/10000)⟩, ⟨149, true, (100147/1000000)⟩, ⟨156, true, (176527/1000000)⟩, ⟨146, true, (220089/1000000)⟩, ⟨123, true, (337509/1000000)⟩, ⟨138, true, (73719/500000)⟩, ⟨126, true, (52231/500000)⟩, ⟨289, true, (385163/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨148, false, (189/251)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (332739/1000000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (12252743981184907/25200400000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨249, true, (27846439527577/50200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (10105197671/100000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (233371/500000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (151385691/781250000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨27, true, (3005209037/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 28, 32, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 59, 60, 61, 65, 67, 69, 70, 71, 72, 74, 75, 76, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 100, 101, 102, 103, 104, 105, 107, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [75, 16, 70, 67, 73, 59, 40], ⟨469, true, (240961/1000000)⟩⟩, ⟨.polynomial 31, [2, 17, 71, 64, 9, 60, 41], ⟨569, true, (90413/500000)⟩⟩, ⟨.polynomial 32, [60, 19, 49, 69, 17, 6, 28], ⟨379, true, (27459/200000)⟩⟩, ⟨.polynomial 33, [99, 51, 86, 73, 97, 2, 40], ⟨69, true, (96259/1000000)⟩⟩, ⟨.polynomial 34, [83, 11, 80, 62, 24, 57, 35], ⟨278, true, (148461/1000000)⟩⟩, ⟨.polynomial 35, [72, 52, 22, 63, 21, 58, 35], ⟨178, true, (116801/1000000)⟩⟩, ⟨.polynomial 36, [9, 53, 67, 29, 6, 21, 30], ⟨237, true, (1858/15625)⟩⟩, ⟨.polynomial 37, [13, 12, 60], ⟨48, true, (385611/1000000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (385611/1000000)⟩, ⟨237, true, (1858/15625)⟩, ⟨178, true, (116801/1000000)⟩, ⟨278, true, (148461/1000000)⟩, ⟨69, true, (96259/1000000)⟩, ⟨379, true, (27459/200000)⟩, ⟨569, true, (90413/500000)⟩, ⟨469, true, (240961/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [1, 82, 74], ⟨234, true, (19057/62500)⟩⟩, ⟨.polynomial 39, [23, 79, 22], ⟨239, true, (428623/1000000)⟩⟩, ⟨.polynomial 40, [11, 80, 8], ⟨259, true, (440653/1000000)⟩⟩, ⟨.polynomial 41, [33, 82, 60], ⟨127, true, (145231/500000)⟩⟩, ⟨.polynomial 42, [79, 71, 39], ⟨346, true, (199817/500000)⟩⟩, ⟨.polynomial 43, [74, 10, 24], ⟨359, true, (387633/1000000)⟩⟩, ⟨.polynomial 44, [18, 67, 8], ⟨148, true, (427371/1000000)⟩⟩, ⟨.polynomial 45, [65, 26, 62], ⟨589, true, (171669/500000)⟩⟩]
def state5 : List Endpoint := [⟨589, true, (171669/500000)⟩, ⟨148, true, (427371/1000000)⟩, ⟨359, true, (387633/1000000)⟩, ⟨346, true, (199817/500000)⟩, ⟨127, true, (145231/500000)⟩, ⟨259, true, (440653/1000000)⟩, ⟨239, true, (428623/1000000)⟩, ⟨234, true, (19057/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [6, 48], ⟨237, true, (4753/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [63, 78, 29, 103, 9, 82, 72], ⟨478, true, (124047/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [63, 77, 99, 105, 102, 86, 75], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 37, 100, 101, 115, 96, 95], ⟨246, true, (133051/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [64, 38, 101, 102, 112, 20, 8], ⟨267, true, (25943/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [63, 87, 95, 4, 116, 109, 105], ⟨57, true, (257463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [64, 88, 96, 5, 23, 84, 3], ⟨567, true, (33343/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [65, 89, 97, 6, 95, 39, 40], ⟨179, true, (112677/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (112677/1000000)⟩, ⟨567, true, (33343/200000)⟩, ⟨57, true, (257463/1000000)⟩, ⟨267, true, (25943/200000)⟩, ⟨246, true, (133051/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨478, true, (124047/1000000)⟩, ⟨237, true, (4753/31250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [64, 83, 46, 38, 13, 10, 75], ⟨569, true, (94311/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 84, 47, 39, 94, 22, 1], ⟨679, true, (14001/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 45, 48, 6, 104, 91, 47], ⟨368, true, (109527/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [63, 9, 22, 101, 16, 81, 11], ⟨579, true, (193617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 27, 98, 8, 122, 111, 108], ⟨16, true, (26531/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [64, 28, 99, 9, 105, 101], ⟨126, true, (27693/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 32, 27, 96, 89, 49, 78], ⟨167, true, (4581/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [60, 83, 41, 92, 99, 98], ⟨347, true, (50621/500000)⟩⟩]
def state7 : List Endpoint := [⟨347, true, (50621/500000)⟩, ⟨167, true, (4581/40000)⟩, ⟨126, true, (27693/250000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (193617/1000000)⟩, ⟨368, true, (109527/1000000)⟩, ⟨679, true, (14001/100000)⟩, ⟨569, true, (94311/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨347, true, (50621/500000)⟩, ⟨167, true, (4581/40000)⟩, ⟨126, true, (27693/250000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (193617/1000000)⟩, ⟨368, true, (109527/1000000)⟩, ⟨679, true, (14001/100000)⟩, ⟨569, true, (94311/500000)⟩, ⟨567, true, (33343/200000)⟩, ⟨57, true, (257463/1000000)⟩, ⟨267, true, (25943/200000)⟩, ⟨246, true, (133051/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨148, true, (427371/1000000)⟩, ⟨346, true, (199817/500000)⟩, ⟨239, true, (428623/1000000)⟩, ⟨234, true, (19057/62500)⟩, ⟨178, true, (116801/1000000)⟩, ⟨69, true, (96259/1000000)⟩, ⟨379, true, (27459/200000)⟩, ⟨469, true, (240961/1000000)⟩, ⟨256, true, (166827/1000000)⟩, ⟨479, true, (151899/1000000)⟩, ⟨147, true, (21757/100000)⟩, ⟨46, true, (1541/12500)⟩, ⟨137, true, (81763/500000)⟩, ⟨369, true, (31477/200000)⟩, ⟨236, true, (89119/500000)⟩, ⟨139, true, (1809/10000)⟩, ⟨146, true, (220089/1000000)⟩, ⟨138, true, (73719/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨349, true, (12252743981184907/25200400000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (175651326449/1000000000000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨28, true, (3144361/31375000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 17, 19, 22, 23, 26, 28, 29, 31, 33, 34, 36, 41, 42, 45, 46, 48, 51, 53, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 102, 104, 106, 108, 109, 110, 112, 114, 116, 117, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 55, 25, 63, 66, 57, 13], ⟨478, true, (64239/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [33, 53, 23, 0, 88, 84, 83], ⟨27, true, (14407/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [34, 54, 24, 1, 18, 76, 17], ⟨237, true, (184951/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [35, 55, 25, 2, 70, 33, 31], ⟨137, true, (29247/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [36, 56, 26, 3, 18, 9, 30], ⟨367, true, (158011/1000000)⟩⟩, ⟨.polynomial 47, [84, 8, 66], ⟨13, true, (200653/500000)⟩⟩, ⟨.polynomial 48, [30, 9, 35], ⟨14, true, (59503/125000)⟩⟩, ⟨.polynomial 49, [83, 25, 14], ⟨59, true, (377881/1000000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (377881/1000000)⟩, ⟨14, true, (59503/125000)⟩, ⟨13, true, (200653/500000)⟩, ⟨367, true, (158011/1000000)⟩, ⟨137, true, (29247/125000)⟩, ⟨237, true, (184951/1000000)⟩, ⟨27, true, (14407/125000)⟩, ⟨478, true, (64239/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [5, 79, 8], ⟨234, true, (379193/1000000)⟩⟩, ⟨.polynomial 1, [36, 11, 70], ⟨123, true, (38201/100000)⟩⟩, ⟨.polynomial 51, [21, 79, 30], ⟨249, true, (600063/1000000)⟩⟩, ⟨.polynomial 52, [32, 80, 18], ⟨259, true, (448449/1000000)⟩⟩, ⟨.polynomial 53, [14, 22, 13], ⟨127, true, (88753/250000)⟩⟩, ⟨.polynomial 54, [23, 82, 19], ⟨279, true, (14509/40000)⟩⟩, ⟨.polynomial 55, [77, 9, 22], ⟨356, true, (208863/500000)⟩⟩, ⟨.polynomial 4, [78, 34, 19], ⟨359, true, (52989/125000)⟩⟩]
def state9 : List Endpoint := [⟨359, true, (52989/125000)⟩, ⟨356, true, (208863/500000)⟩, ⟨279, true, (14509/40000)⟩, ⟨127, true, (88753/250000)⟩, ⟨259, true, (448449/1000000)⟩, ⟨249, true, (600063/1000000)⟩, ⟨123, true, (38201/100000)⟩, ⟨234, true, (379193/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [39, 15, 33], ⟨148, true, (462849/1000000)⟩⟩, ⟨.polynomial 57, [97, 13, 11, 80, 52], ⟨37, true, (217967/1000000)⟩⟩, ⟨.polynomial 7, [8, 84, 92, 85, 65], ⟨138, true, (157683/1000000)⟩⟩, ⟨.polynomial 58, [93, 84, 34, 85, 66], ⟨389, true, (12891/100000)⟩⟩, ⟨.polynomial 59, [88, 16, 87, 83, 55], ⟨347, true, (111169/1000000)⟩⟩, ⟨.polynomial 9, [93, 82, 23, 88, 66], ⟨146, true, (3549/15625)⟩⟩, ⟨.polynomial 60, [89, 76, 50, 81, 57], ⟨149, true, (10369/100000)⟩⟩, ⟨.polynomial 12, [90, 76, 84, 0, 56], ⟨139, true, (90833/500000)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (90833/500000)⟩, ⟨149, true, (10369/100000)⟩, ⟨146, true, (3549/15625)⟩, ⟨347, true, (111169/1000000)⟩, ⟨389, true, (12891/100000)⟩, ⟨138, true, (157683/1000000)⟩, ⟨37, true, (217967/1000000)⟩, ⟨148, true, (462849/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [50, 110, 93, 104, 39, 100, 72], ⟨236, true, (198143/1000000)⟩⟩, ⟨.polynomial 17, [86, 17, 78, 105, 1, 101, 74], ⟨369, true, (171427/1000000)⟩⟩, ⟨.polynomial 62, [99, 29, 85, 110, 98, 102, 65], ⟨46, true, (127889/1000000)⟩⟩, ⟨.polynomial 63, [87, 16, 79, 18, 7, 98, 68], ⟨379, true, (156153/1000000)⟩⟩, ⟨.polynomial 22, [108, 97, 13, 110, 104, 43, 66], ⟨36, true, (3034/15625)⟩⟩, ⟨.polynomial 64, [93, 98, 90, 17, 14, 99, 72], ⟨156, true, (12289/62500)⟩⟩, ⟨.polynomial 26, [102, 93, 17, 98, 101, 94, 76], ⟨147, true, (230037/1000000)⟩⟩, ⟨.polynomial 27, [102, 15, 17, 99, 20, 94, 77], ⟨479, true, (185963/1000000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (185963/1000000)⟩, ⟨147, true, (230037/1000000)⟩, ⟨156, true, (12289/62500)⟩, ⟨36, true, (3034/15625)⟩, ⟨379, true, (156153/1000000)⟩, ⟨46, true, (127889/1000000)⟩, ⟨369, true, (171427/1000000)⟩, ⟨236, true, (198143/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [118, 93, 108, 22, 116, 96, 82], ⟨256, true, (86549/500000)⟩⟩, ⟨.polynomial 29, [106, 29, 91, 23, 104, 97, 70], ⟨257, true, (159563/1000000)⟩⟩, ⟨.polynomial 30, [45, 10, 103, 101, 23, 95, 79], ⟨469, true, (52331/200000)⟩⟩, ⟨.polynomial 31, [2, 11, 104, 99, 23, 96, 80], ⟨569, true, (101709/500000)⟩⟩, ⟨.polynomial 65, [19, 99, 17, 94, 102, 91, 73], ⟨578, true, (3771/40000)⟩⟩, ⟨.polynomial 33, [124, 90, 30, 106, 122, 2, 79], ⟨69, true, (1243/12500)⟩⟩, ⟨.polynomial 34, [29, 55, 110, 98, 28, 37, 75], ⟨278, true, (184413/1000000)⟩⟩, ⟨.polynomial 35, [106, 91, 16, 99, 15, 38, 75], ⟨178, true, (62623/500000)⟩⟩]
def state12 : List Endpoint := [⟨178, true, (62623/500000)⟩, ⟨278, true, (184413/1000000)⟩, ⟨69, true, (1243/12500)⟩, ⟨578, true, (3771/40000)⟩, ⟨569, true, (101709/500000)⟩, ⟨469, true, (52331/200000)⟩, ⟨257, true, (159563/1000000)⟩, ⟨256, true, (86549/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨178, true, (62623/500000)⟩, ⟨278, true, (184413/1000000)⟩, ⟨69, true, (1243/12500)⟩, ⟨578, true, (3771/40000)⟩, ⟨569, true, (101709/500000)⟩, ⟨469, true, (52331/200000)⟩, ⟨257, true, (159563/1000000)⟩, ⟨256, true, (86549/500000)⟩, ⟨479, true, (185963/1000000)⟩, ⟨147, true, (230037/1000000)⟩, ⟨156, true, (12289/62500)⟩, ⟨36, true, (3034/15625)⟩, ⟨379, true, (156153/1000000)⟩, ⟨46, true, (127889/1000000)⟩, ⟨369, true, (171427/1000000)⟩, ⟨236, true, (198143/1000000)⟩, ⟨139, true, (90833/500000)⟩, ⟨146, true, (3549/15625)⟩, ⟨347, true, (111169/1000000)⟩, ⟨138, true, (157683/1000000)⟩, ⟨37, true, (217967/1000000)⟩, ⟨356, true, (208863/500000)⟩, ⟨279, true, (14509/40000)⟩, ⟨127, true, (88753/250000)⟩, ⟨137, true, (29247/125000)⟩, ⟨237, true, (184951/1000000)⟩, ⟨27, true, (14407/125000)⟩, ⟨478, true, (64239/500000)⟩, ⟨126, true, (27693/250000)⟩, ⟨16, true, (26531/200000)⟩, ⟨579, true, (193617/1000000)⟩, ⟨57, true, (257463/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨346, true, (199817/500000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 25, 26, 27, 36, 37, 38, 39, 42, 43, 44, 49, 52, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 124, 125, 126, 127, 128] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [13, 29, 17], ⟨14, true, (1524/3125)⟩⟩, ⟨.polynomial 67, [79, 30, 11], ⟨15, true, (422279/1000000)⟩⟩, ⟨.polynomial 68, [80, 4, 6], ⟨59, true, (197929/500000)⟩⟩, ⟨.polynomial 38, [28, 76, 21], ⟨234, true, (1216/3125)⟩⟩, ⟨.polynomial 69, [29, 10, 70], ⟨235, true, (218757/500000)⟩⟩, ⟨.polynomial 70, [20, 33, 69], ⟨123, true, (80383/200000)⟩⟩, ⟨.polynomial 39, [21, 77, 20], ⟨239, true, (46257/100000)⟩⟩, ⟨.polynomial 71, [80, 8, 34], ⟨248, true, (405891/1000000)⟩⟩]
def state13 : List Endpoint := [⟨248, true, (405891/1000000)⟩, ⟨239, true, (46257/100000)⟩, ⟨123, true, (80383/200000)⟩, ⟨235, true, (218757/500000)⟩, ⟨234, true, (1216/3125)⟩, ⟨59, true, (197929/500000)⟩, ⟨15, true, (422279/1000000)⟩, ⟨14, true, (1524/3125)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [15, 79, 12], ⟨259, true, (117379/250000)⟩⟩, ⟨.polynomial 43, [75, 21, 39], ⟨359, true, (44277/100000)⟩⟩, ⟨.polynomial 44, [19, 37, 10], ⟨148, true, (483761/1000000)⟩⟩, ⟨.polynomial 45, [14, 41, 66], ⟨589, true, (95223/250000)⟩⟩, ⟨.polynomial 72, [10], ⟨13, true, (422279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 79, 44, 33, 90, 29, 70], ⟨179, true, (29761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [67, 78, 43, 25, 11, 4, 71], ⟨569, true, (102989/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [67, 25, 44, 93, 103, 10, 9], ⟨236, true, (8231/40000)⟩⟩]
def state14 : List Endpoint := [⟨236, true, (8231/40000)⟩, ⟨569, true, (102989/500000)⟩, ⟨179, true, (29761/250000)⟩, ⟨13, true, (422279/1000000)⟩, ⟨589, true, (95223/250000)⟩, ⟨148, true, (483761/1000000)⟩, ⟨359, true, (44277/100000)⟩, ⟨259, true, (117379/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 26, 45, 94, 103, 91, 90], ⟨246, true, (33319/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [69, 27, 46, 95, 43, 23, 40], ⟨267, true, (31589/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [68, 36, 91, 43, 104, 99, 97], ⟨57, true, (64483/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 37, 92, 44, 26, 40, 51], ⟨567, true, (22581/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [69, 86, 26, 45, 12, 88, 80], ⟨478, true, (32911/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 85, 49, 5, 43, 33, 7], ⟨679, true, (159609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 39, 50, 5, 98, 90, 41], ⟨368, true, (11267/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [67, 2, 24, 96, 14, 82, 11], ⟨579, true, (52167/250000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (52167/250000)⟩, ⟨368, true, (11267/100000)⟩, ⟨679, true, (159609/1000000)⟩, ⟨478, true, (32911/250000)⟩, ⟨567, true, (22581/125000)⟩, ⟨57, true, (64483/250000)⟩, ⟨267, true, (31589/200000)⟩, ⟨246, true, (33319/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [67, 29, 95, 7, 109, 23, 101], ⟨16, true, (134877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [68, 30, 96, 8, 99, 97], ⟨126, true, (27707/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [66, 35, 50, 44, 114, 113, 111], ⟨27, true, (121433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 35, 39, 45, 91, 44, 83], ⟨167, true, (118839/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 86, 52, 94, 96, 88, 17], ⟨478, true, (134461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [64, 84, 37, 0, 25, 105, 22], ⟨237, true, (206031/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [65, 85, 38, 1, 99, 49, 46], ⟨137, true, (120627/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [66, 86, 39, 2, 64, 8, 45], ⟨367, true, (163291/1000000)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (163291/1000000)⟩, ⟨137, true, (120627/500000)⟩, ⟨237, true, (206031/1000000)⟩, ⟨478, true, (134461/1000000)⟩, ⟨167, true, (118839/1000000)⟩, ⟨27, true, (121433/1000000)⟩, ⟨126, true, (27707/250000)⟩, ⟨16, true, (134877/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨367, true, (163291/1000000)⟩, ⟨137, true, (120627/500000)⟩, ⟨237, true, (206031/1000000)⟩, ⟨478, true, (134461/1000000)⟩, ⟨167, true, (118839/1000000)⟩, ⟨27, true, (121433/1000000)⟩, ⟨126, true, (27707/250000)⟩, ⟨16, true, (134877/1000000)⟩, ⟨579, true, (52167/250000)⟩, ⟨679, true, (159609/1000000)⟩, ⟨567, true, (22581/125000)⟩, ⟨57, true, (64483/250000)⟩, ⟨267, true, (31589/200000)⟩, ⟨246, true, (33319/125000)⟩, ⟨236, true, (8231/40000)⟩, ⟨569, true, (102989/500000)⟩, ⟨13, true, (422279/1000000)⟩, ⟨178, true, (62623/500000)⟩, ⟨69, true, (1243/12500)⟩, ⟨469, true, (52331/200000)⟩, ⟨256, true, (86549/500000)⟩, ⟨147, true, (230037/1000000)⟩, ⟨379, true, (156153/1000000)⟩, ⟨46, true, (127889/1000000)⟩, ⟨369, true, (171427/1000000)⟩, ⟨139, true, (90833/500000)⟩, ⟨146, true, (3549/15625)⟩, ⟨347, true, (111169/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 32, 34, 37, 39, 41, 44, 45, 46, 48, 49, 50, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [23, 7, 26], ⟨14, true, (244951/500000)⟩⟩, ⟨.polynomial 49, [74, 19, 16], ⟨59, true, (199209/500000)⟩⟩, ⟨.polynomial 50, [4, 70, 29], ⟨234, true, (2051/5000)⟩⟩, ⟨.polynomial 1, [17, 9, 62], ⟨123, true, (409603/1000000)⟩⟩, ⟨.polynomial 2, [18, 70, 28], ⟨239, true, (235101/500000)⟩⟩, ⟨.polynomial 51, [18, 71, 24], ⟨249, true, (621207/1000000)⟩⟩, ⟨.polynomial 52, [26, 72, 21], ⟨259, true, (118019/250000)⟩⟩, ⟨.polynomial 53, [13, 19, 11], ⟨127, true, (96903/250000)⟩⟩]
def state17 : List Endpoint := [⟨127, true, (96903/250000)⟩, ⟨259, true, (118019/250000)⟩, ⟨249, true, (621207/1000000)⟩, ⟨239, true, (235101/500000)⟩, ⟨123, true, (409603/1000000)⟩, ⟨234, true, (2051/5000)⟩, ⟨59, true, (199209/500000)⟩, ⟨14, true, (244951/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [20, 74, 17], ⟨279, true, (205277/500000)⟩⟩, ⟨.polynomial 55, [70, 9, 19], ⟨356, true, (436939/1000000)⟩⟩, ⟨.polynomial 4, [71, 32, 18], ⟨359, true, (457821/1000000)⟩⟩, ⟨.polynomial 56, [32, 14, 28], ⟨148, true, (30609/62500)⟩⟩, ⟨.polynomial 57, [88, 13, 28, 73, 45], ⟨37, true, (14103/62500)⟩⟩, ⟨.polynomial 7, [9, 76, 84, 77, 58], ⟨138, true, (161571/1000000)⟩⟩, ⟨.polynomial 73, [85, 36, 9, 72, 56], ⟨389, true, (139667/1000000)⟩⟩, ⟨.polynomial 59, [80, 16, 79, 76, 48], ⟨347, true, (22439/200000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (22439/200000)⟩, ⟨389, true, (139667/1000000)⟩, ⟨138, true, (161571/1000000)⟩, ⟨37, true, (14103/62500)⟩, ⟨148, true, (30609/62500)⟩, ⟨359, true, (457821/1000000)⟩, ⟨356, true, (436939/1000000)⟩, ⟨279, true, (205277/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [85, 75, 22, 80, 59], ⟨146, true, (113599/500000)⟩⟩, ⟨.polynomial 60, [81, 69, 42, 74, 50], ⟨149, true, (51899/500000)⟩⟩, ⟨.polynomial 12, [82, 69, 77, 0, 49], ⟨139, true, (181689/1000000)⟩⟩, ⟨.polynomial 61, [43, 100, 85, 95, 14, 92, 65], ⟨236, true, (208031/1000000)⟩⟩, ⟨.polynomial 17, [79, 18, 71, 96, 1, 93, 67], ⟨369, true, (43581/250000)⟩⟩, ⟨.polynomial 62, [91, 28, 78, 100, 90, 94, 58], ⟨46, true, (16049/125000)⟩⟩, ⟨.polynomial 63, [80, 16, 72, 19, 7, 90, 61], ⟨379, true, (165017/1000000)⟩⟩, ⟨.polynomial 22, [99, 89, 13, 101, 96, 18, 59], ⟨36, true, (8083/40000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (8083/40000)⟩, ⟨379, true, (165017/1000000)⟩, ⟨46, true, (16049/125000)⟩, ⟨369, true, (43581/250000)⟩, ⟨236, true, (208031/1000000)⟩, ⟨139, true, (181689/1000000)⟩, ⟨149, true, (51899/500000)⟩, ⟨146, true, (113599/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [86, 90, 83, 17, 14, 91, 65], ⟨156, true, (101153/500000)⟩⟩, ⟨.polynomial 26, [94, 86, 17, 90, 93, 87, 69], ⟨147, true, (29423/125000)⟩⟩, ⟨.polynomial 27, [94, 15, 17, 91, 20, 87, 70], ⟨479, true, (6269/31250)⟩⟩, ⟨.polynomial 28, [108, 86, 100, 23, 106, 89, 75], ⟨256, true, (88493/500000)⟩⟩, ⟨.polynomial 29, [98, 29, 84, 24, 96, 90, 63], ⟨257, true, (6561/40000)⟩⟩, ⟨.polynomial 30, [42, 10, 95, 93, 23, 88, 72], ⟨469, true, (264767/1000000)⟩⟩, ⟨.polynomial 31, [2, 11, 96, 92, 23, 89, 73], ⟨569, true, (12989/62500)⟩⟩, ⟨.polynomial 65, [19, 92, 17, 87, 94, 84, 66], ⟨578, true, (97541/1000000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (97541/1000000)⟩, ⟨569, true, (12989/62500)⟩, ⟨469, true, (264767/1000000)⟩, ⟨257, true, (6561/40000)⟩, ⟨256, true, (88493/500000)⟩, ⟨479, true, (6269/31250)⟩, ⟨147, true, (29423/125000)⟩, ⟨156, true, (101153/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [114, 83, 31, 98, 112, 2, 72], ⟨69, true, (101243/1000000)⟩⟩, ⟨.polynomial 34, [30, 50, 102, 91, 29, 36, 68], ⟨278, true, (99669/500000)⟩⟩, ⟨.polynomial 35, [98, 84, 16, 92, 15, 37, 68], ⟨178, true, (126603/1000000)⟩⟩, ⟨.polynomial 74, [11, 2, 14], ⟨39, true, (238821/500000)⟩⟩, ⟨.polynomial 66, [14, 43, 19], ⟨14, true, (490467/1000000)⟩⟩, ⟨.polynomial 68, [110, 4, 6], ⟨59, true, (402067/1000000)⟩⟩, ⟨.polynomial 38, [40, 106, 22], ⟨234, true, (205613/500000)⟩⟩, ⟨.polynomial 69, [41, 10, 100], ⟨235, true, (28941/62500)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (28941/62500)⟩, ⟨234, true, (205613/500000)⟩, ⟨59, true, (402067/1000000)⟩, ⟨14, true, (490467/1000000)⟩, ⟨39, true, (238821/500000)⟩, ⟨178, true, (126603/1000000)⟩, ⟨278, true, (99669/500000)⟩, ⟨69, true, (101243/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨235, true, (28941/62500)⟩, ⟨234, true, (205613/500000)⟩, ⟨59, true, (402067/1000000)⟩, ⟨14, true, (490467/1000000)⟩, ⟨39, true, (238821/500000)⟩, ⟨178, true, (126603/1000000)⟩, ⟨278, true, (99669/500000)⟩, ⟨69, true, (101243/1000000)⟩, ⟨578, true, (97541/1000000)⟩, ⟨569, true, (12989/62500)⟩, ⟨469, true, (264767/1000000)⟩, ⟨257, true, (6561/40000)⟩, ⟨256, true, (88493/500000)⟩, ⟨479, true, (6269/31250)⟩, ⟨147, true, (29423/125000)⟩, ⟨156, true, (101153/500000)⟩, ⟨36, true, (8083/40000)⟩, ⟨379, true, (165017/1000000)⟩, ⟨369, true, (43581/250000)⟩, ⟨236, true, (208031/1000000)⟩, ⟨139, true, (181689/1000000)⟩, ⟨146, true, (113599/500000)⟩, ⟨347, true, (22439/200000)⟩, ⟨138, true, (161571/1000000)⟩, ⟨37, true, (14103/62500)⟩, ⟨356, true, (436939/1000000)⟩, ⟨279, true, (205277/500000)⟩, ⟨137, true, (120627/500000)⟩, ⟨237, true, (206031/1000000)⟩, ⟨478, true, (134461/1000000)⟩, ⟨27, true, (121433/1000000)⟩, ⟨126, true, (27707/250000)⟩, ⟨16, true, (134877/1000000)⟩, ⟨579, true, (52167/250000)⟩, ⟨57, true, (64483/250000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 30, 31, 41, 42, 43, 45, 46, 47, 48, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [19, 31, 66], ⟨123, true, (411859/1000000)⟩⟩, ⟨.polynomial 39, [20, 74, 19], ⟨239, true, (95071/200000)⟩⟩, ⟨.polynomial 40, [14, 75, 11], ⟨259, true, (47781/100000)⟩⟩, ⟨.polynomial 43, [71, 20, 36], ⟨359, true, (93337/200000)⟩⟩, ⟨.polynomial 44, [18, 33, 9], ⟨148, true, (7757/15625)⟩⟩, ⟨.polynomial 45, [13, 38, 62], ⟨589, true, (399209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 74, 40, 30, 85, 26, 65], ⟨179, true, (119099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [62, 73, 39, 23, 9, 3, 66], ⟨569, true, (106459/500000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (106459/500000)⟩, ⟨179, true, (119099/1000000)⟩, ⟨589, true, (399209/1000000)⟩, ⟨148, true, (7757/15625)⟩, ⟨359, true, (93337/200000)⟩, ⟨259, true, (47781/100000)⟩, ⟨239, true, (95071/200000)⟩, ⟨123, true, (411859/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [62, 23, 40, 88, 98, 8, 7], ⟨236, true, (53389/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [63, 24, 41, 89, 98, 86, 85], ⟨246, true, (266679/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [63, 2, 17, 90, 40, 21, 36], ⟨267, true, (168707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [63, 33, 86, 39, 99, 94, 92], ⟨57, true, (258233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [64, 34, 87, 40, 24, 37, 47], ⟨567, true, (46019/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 79, 44, 4, 39, 30, 6], ⟨679, true, (167879/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 35, 45, 4, 92, 84, 37], ⟨368, true, (113863/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [61, 44, 21, 90, 12, 76, 9], ⟨579, true, (107273/500000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (107273/500000)⟩, ⟨368, true, (113863/1000000)⟩, ⟨679, true, (167879/1000000)⟩, ⟨567, true, (46019/250000)⟩, ⟨57, true, (258233/1000000)⟩, ⟨267, true, (168707/1000000)⟩, ⟨246, true, (266679/1000000)⟩, ⟨236, true, (53389/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 26, 89, 6, 103, 19, 95], ⟨16, true, (135173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [62, 27, 90, 7, 93, 91], ⟨126, true, (110843/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [60, 32, 45, 40, 108, 107, 105], ⟨27, true, (122317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 32, 36, 41, 85, 40, 77], ⟨167, true, (120319/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 80, 47, 88, 90, 82, 15], ⟨478, true, (135807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [58, 78, 34, 0, 105, 103, 25], ⟨37, true, (57159/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [59, 79, 35, 1, 23, 100, 20], ⟨237, true, (212309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [60, 80, 36, 2, 94, 46, 43], ⟨137, true, (60973/250000)⟩⟩]
def state24 : List Endpoint := [⟨137, true, (60973/250000)⟩, ⟨237, true, (212309/1000000)⟩, ⟨37, true, (57159/250000)⟩, ⟨478, true, (135807/1000000)⟩, ⟨167, true, (120319/1000000)⟩, ⟨27, true, (122317/1000000)⟩, ⟨126, true, (110843/1000000)⟩, ⟨16, true, (135173/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 81, 8, 32, 49, 9, 42], ⟨367, true, (83549/500000)⟩⟩, ⟨.polynomial 47, [41, 8, 91], ⟨13, true, (53781/125000)⟩⟩, ⟨.polynomial 49, [106, 33, 18], ⟨59, true, (407161/1000000)⟩⟩, ⟨.polynomial 50, [4, 102, 49], ⟨234, true, (13047/31250)⟩⟩, ⟨.polynomial 1, [19, 10, 94], ⟨123, true, (417399/1000000)⟩⟩, ⟨.polynomial 2, [20, 102, 47], ⟨239, true, (6011/12500)⟩⟩, ⟨.polynomial 75, [105, 36, 9], ⟨248, true, (85629/200000)⟩⟩, ⟨.polynomial 51, [21, 104, 41], ⟨249, true, (312223/500000)⟩⟩]
def state25 : List Endpoint := [⟨249, true, (312223/500000)⟩, ⟨248, true, (85629/200000)⟩, ⟨239, true, (6011/12500)⟩, ⟨123, true, (417399/1000000)⟩, ⟨234, true, (13047/31250)⟩, ⟨59, true, (407161/1000000)⟩, ⟨13, true, (53781/125000)⟩, ⟨367, true, (83549/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨249, true, (312223/500000)⟩, ⟨248, true, (85629/200000)⟩, ⟨239, true, (6011/12500)⟩, ⟨123, true, (417399/1000000)⟩, ⟨234, true, (13047/31250)⟩, ⟨59, true, (407161/1000000)⟩, ⟨13, true, (53781/125000)⟩, ⟨367, true, (83549/500000)⟩, ⟨137, true, (60973/250000)⟩, ⟨237, true, (212309/1000000)⟩, ⟨37, true, (57159/250000)⟩, ⟨478, true, (135807/1000000)⟩, ⟨167, true, (120319/1000000)⟩, ⟨27, true, (122317/1000000)⟩, ⟨126, true, (110843/1000000)⟩, ⟨16, true, (135173/1000000)⟩, ⟨579, true, (107273/500000)⟩, ⟨679, true, (167879/1000000)⟩, ⟨567, true, (46019/250000)⟩, ⟨57, true, (258233/1000000)⟩, ⟨267, true, (168707/1000000)⟩, ⟨246, true, (266679/1000000)⟩, ⟨236, true, (53389/250000)⟩, ⟨569, true, (106459/500000)⟩, ⟨178, true, (126603/1000000)⟩, ⟨256, true, (88493/500000)⟩, ⟨379, true, (165017/1000000)⟩, ⟨139, true, (181689/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨146, false, (21605027/50200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 37, 44, 49, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 52, [25, 66, 23], ⟨259, true, (60363/125000)⟩⟩, ⟨.polynomial 53, [15, 21, 13], ⟨127, true, (399869/1000000)⟩⟩, ⟨.polynomial 54, [22, 68, 19], ⟨279, true, (214793/500000)⟩⟩, ⟨.polynomial 55, [64, 10, 21], ⟨356, true, (222087/500000)⟩⟩, ⟨.polynomial 4, [65, 30, 20], ⟨359, true, (472563/1000000)⟩⟩, ⟨.polynomial 7, [8, 68, 76, 69, 50], ⟨138, true, (162669/1000000)⟩⟩, ⟨.polynomial 73, [77, 32, 8, 64, 48], ⟨389, true, (5761/40000)⟩⟩, ⟨.polynomial 59, [72, 15, 71, 68, 40], ⟨347, true, (112567/1000000)⟩⟩]
def state26 : List Endpoint := [⟨347, true, (112567/1000000)⟩, ⟨389, true, (5761/40000)⟩, ⟨138, true, (162669/1000000)⟩, ⟨359, true, (472563/1000000)⟩, ⟨356, true, (222087/500000)⟩, ⟨279, true, (214793/500000)⟩, ⟨127, true, (399869/1000000)⟩, ⟨259, true, (60363/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 9, [77, 67, 22, 72, 51], ⟨146, true, (45443/200000)⟩⟩, ⟨.polynomial 60, [73, 61, 36, 66, 42], ⟨149, true, (51901/500000)⟩⟩, ⟨.polynomial 12, [74, 61, 69, 0, 41], ⟨139, true, (18169/100000)⟩⟩, ⟨.polynomial 17, [70, 16, 62, 87, 0, 84, 58], ⟨369, true, (43889/250000)⟩⟩, ⟨.polynomial 62, [82, 27, 69, 91, 81, 85, 49], ⟨46, true, (128459/1000000)⟩⟩, ⟨.polynomial 76, [74, 14, 71, 83, 73, 81, 58], ⟨578, true, (24867/250000)⟩⟩, ⟨.polynomial 63, [72, 14, 64, 18, 7, 82, 53], ⟨379, true, (167117/1000000)⟩⟩, ⟨.polynomial 22, [91, 81, 11, 93, 88, 17, 51], ⟨36, true, (40887/200000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (40887/200000)⟩, ⟨379, true, (167117/1000000)⟩, ⟨578, true, (24867/250000)⟩, ⟨46, true, (128459/1000000)⟩, ⟨369, true, (43889/250000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨146, true, (45443/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 64, [78, 82, 75, 15, 12, 83, 57], ⟨156, true, (40937/200000)⟩⟩, ⟨.polynomial 26, [86, 78, 15, 82, 85, 79, 61], ⟨147, true, (47479/200000)⟩⟩, ⟨.polynomial 27, [86, 13, 15, 83, 18, 79, 62], ⟨479, true, (4119/20000)⟩⟩, ⟨.polynomial 28, [100, 78, 92, 22, 98, 81, 67], ⟨256, true, (35617/200000)⟩⟩, ⟨.polynomial 77, [99, 9, 86, 26, 98, 79, 63], ⟨69, true, (25373/250000)⟩⟩, ⟨.polynomial 29, [91, 29, 77, 24, 89, 83, 56], ⟨257, true, (5169/31250)⟩⟩, ⟨.polynomial 30, [43, 11, 88, 86, 22, 81, 65], ⟨469, true, (265259/1000000)⟩⟩, ⟨.polynomial 34, [27, 47, 92, 81, 26, 34, 58], ⟨278, true, (40573/200000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (40573/200000)⟩, ⟨469, true, (265259/1000000)⟩, ⟨257, true, (5169/31250)⟩, ⟨69, true, (25373/250000)⟩, ⟨256, true, (35617/200000)⟩, ⟨479, true, (4119/20000)⟩, ⟨147, true, (47479/200000)⟩, ⟨156, true, (40937/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 35, [88, 74, 14, 82, 13, 35, 58], ⟨178, true, (63453/500000)⟩⟩, ⟨.polynomial 74, [9, 4, 13], ⟨39, true, (481483/1000000)⟩⟩, ⟨.polynomial 66, [13, 41, 17], ⟨14, true, (490847/1000000)⟩⟩, ⟨.polynomial 67, [100, 42, 10], ⟨15, true, (216429/500000)⟩⟩, ⟨.polynomial 68, [101, 7, 51], ⟨59, true, (40741/100000)⟩⟩, ⟨.polynomial 38, [38, 97, 21], ⟨234, true, (104469/250000)⟩⟩, ⟨.polynomial 69, [39, 8, 91], ⟨235, true, (470717/1000000)⟩⟩, ⟨.polynomial 39, [53, 97, 19], ⟨239, true, (7533/15625)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (7533/15625)⟩, ⟨235, true, (470717/1000000)⟩, ⟨234, true, (104469/250000)⟩, ⟨59, true, (40741/100000)⟩, ⟨15, true, (216429/500000)⟩, ⟨14, true, (490847/1000000)⟩, ⟨39, true, (481483/1000000)⟩, ⟨178, true, (63453/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [12, 98, 55], ⟨259, true, (484003/1000000)⟩⟩, ⟨.polynomial 43, [94, 18, 49], ⟨359, true, (474663/1000000)⟩⟩, ⟨.polynomial 44, [16, 45, 9], ⟨148, true, (125027/250000)⟩⟩, ⟨.polynomial 45, [21, 51, 85], ⟨589, true, (203507/500000)⟩⟩, ⟨.polynomial 78, [6], ⟨123, true, (104469/250000)⟩⟩, ⟨.polynomial 72, [9], ⟨13, true, (216429/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 99, 57, 48, 110, 27, 90], ⟨179, true, (119129/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [87, 98, 54, 23, 10, 5, 91], ⟨569, true, (13467/62500)⟩⟩]
def state30 : List Endpoint := [⟨569, true, (13467/62500)⟩, ⟨179, true, (119129/1000000)⟩, ⟨13, true, (216429/500000)⟩, ⟨123, true, (104469/250000)⟩, ⟨589, true, (203507/500000)⟩, ⟨148, true, (125027/250000)⟩, ⟨359, true, (474663/1000000)⟩, ⟨259, true, (484003/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨569, true, (13467/62500)⟩, ⟨179, true, (119129/1000000)⟩, ⟨13, true, (216429/500000)⟩, ⟨123, true, (104469/250000)⟩, ⟨589, true, (203507/500000)⟩, ⟨148, true, (125027/250000)⟩, ⟨259, true, (484003/1000000)⟩, ⟨239, true, (7533/15625)⟩, ⟨235, true, (470717/1000000)⟩, ⟨234, true, (104469/250000)⟩, ⟨14, true, (490847/1000000)⟩, ⟨39, true, (481483/1000000)⟩, ⟨178, true, (63453/500000)⟩, ⟨278, true, (40573/200000)⟩, ⟨469, true, (265259/1000000)⟩, ⟨257, true, (5169/31250)⟩, ⟨69, true, (25373/250000)⟩, ⟨256, true, (35617/200000)⟩, ⟨479, true, (4119/20000)⟩, ⟨147, true, (47479/200000)⟩, ⟨156, true, (40937/200000)⟩, ⟨379, true, (167117/1000000)⟩, ⟨578, true, (24867/250000)⟩, ⟨369, true, (43889/250000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨146, true, (45443/200000)⟩, ⟨347, true, (112567/1000000)⟩, ⟨138, true, (162669/1000000)⟩, ⟨356, true, (222087/500000)⟩, ⟨279, true, (214793/500000)⟩, ⟨137, true, (60973/250000)⟩, ⟨237, true, (212309/1000000)⟩, ⟨478, true, (135807/1000000)⟩, ⟨27, true, (122317/1000000)⟩, ⟨126, true, (110843/1000000)⟩, ⟨16, true, (135173/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 34, 36, 37, 48, 49, 51, 53, 54, 55, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [55, 20, 36, 81, 91, 8, 3], ⟨236, true, (216139/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 21, 37, 82, 91, 79, 78], ⟨246, true, (66683/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [56, 2, 18, 83, 36, 17, 32], ⟨267, true, (172241/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [56, 30, 79, 35, 92, 87, 85], ⟨57, true, (258323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [57, 31, 80, 36, 21, 33, 41], ⟨567, true, (46327/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 72, 40, 4, 35, 26, 6], ⟨679, true, (34187/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 32, 41, 4, 85, 77, 34], ⟨368, true, (114201/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [54, 40, 20, 83, 13, 69, 11], ⟨579, true, (43541/200000)⟩⟩]
def state31 : List Endpoint := [⟨579, true, (43541/200000)⟩, ⟨368, true, (114201/1000000)⟩, ⟨679, true, (34187/200000)⟩, ⟨567, true, (46327/250000)⟩, ⟨57, true, (258323/1000000)⟩, ⟨267, true, (172241/1000000)⟩, ⟨246, true, (66683/250000)⟩, ⟨236, true, (216139/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [54, 22, 82, 6, 96, 18, 88], ⟨16, true, (135213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [55, 23, 83, 7, 86, 84], ⟨126, true, (2217/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 29, 41, 37, 101, 100, 98], ⟨27, true, (61319/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 29, 32, 38, 78, 37, 70], ⟨167, true, (12067/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 73, 43, 81, 83, 75, 17], ⟨478, true, (34049/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [52, 71, 31, 0, 98, 96, 24], ⟨37, true, (11481/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [53, 72, 32, 1, 23, 93, 21], ⟨237, true, (214779/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [54, 73, 33, 2, 87, 43, 39], ⟨137, true, (244633/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (244633/1000000)⟩, ⟨237, true, (214779/1000000)⟩, ⟨37, true, (11481/50000)⟩, ⟨478, true, (34049/250000)⟩, ⟨167, true, (12067/100000)⟩, ⟨27, true, (61319/500000)⟩, ⟨126, true, (2217/20000)⟩, ⟨16, true, (135213/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 74, 8, 38, 45, 9, 39], ⟨367, true, (168691/1000000)⟩⟩, ⟨.polynomial 49, [98, 33, 17], ⟨59, true, (102491/250000)⟩⟩, ⟨.polynomial 50, [3, 94, 45], ⟨234, true, (210173/500000)⟩⟩, ⟨.polynomial 1, [18, 9, 86], ⟨123, true, (419989/1000000)⟩⟩, ⟨.polynomial 2, [19, 94, 43], ⟨239, true, (96939/200000)⟩⟩, ⟨.polynomial 75, [97, 34, 8], ⟨248, true, (432061/1000000)⟩⟩, ⟨.polynomial 51, [20, 96, 36], ⟨249, true, (624991/1000000)⟩⟩, ⟨.polynomial 52, [40, 97, 23], ⟨259, true, (486557/1000000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (486557/1000000)⟩, ⟨249, true, (624991/1000000)⟩, ⟨248, true, (432061/1000000)⟩, ⟨239, true, (96939/200000)⟩, ⟨123, true, (419989/1000000)⟩, ⟨234, true, (210173/500000)⟩, ⟨59, true, (102491/250000)⟩, ⟨367, true, (168691/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨259, true, (486557/1000000)⟩, ⟨249, true, (624991/1000000)⟩, ⟨248, true, (432061/1000000)⟩, ⟨239, true, (96939/200000)⟩, ⟨123, true, (419989/1000000)⟩, ⟨234, true, (210173/500000)⟩, ⟨59, true, (102491/250000)⟩, ⟨367, true, (168691/1000000)⟩, ⟨137, true, (244633/1000000)⟩, ⟨237, true, (214779/1000000)⟩, ⟨37, true, (11481/50000)⟩, ⟨478, true, (34049/250000)⟩, ⟨167, true, (12067/100000)⟩, ⟨27, true, (61319/500000)⟩, ⟨126, true, (2217/20000)⟩, ⟨16, true, (135213/1000000)⟩, ⟨579, true, (43541/200000)⟩, ⟨679, true, (34187/200000)⟩, ⟨567, true, (46327/250000)⟩, ⟨57, true, (258323/1000000)⟩, ⟨267, true, (172241/1000000)⟩, ⟨246, true, (66683/250000)⟩, ⟨236, true, (216139/1000000)⟩, ⟨569, true, (13467/62500)⟩, ⟨13, true, (216429/500000)⟩, ⟨178, true, (63453/500000)⟩, ⟨379, true, (167117/1000000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 36, 45, 48, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 53, [14, 20, 12], ⟨127, true, (403761/1000000)⟩⟩, ⟨.polynomial 54, [21, 67, 18], ⟨279, true, (27261/62500)⟩⟩, ⟨.polynomial 55, [63, 9, 20], ⟨356, true, (446999/1000000)⟩⟩, ⟨.polynomial 4, [64, 29, 19], ⟨359, true, (238911/500000)⟩⟩, ⟨.polynomial 7, [8, 67, 75, 68, 49], ⟨138, true, (81517/500000)⟩⟩, ⟨.polynomial 73, [76, 31, 8, 63, 47], ⟨389, true, (2271/15625)⟩⟩, ⟨.polynomial 59, [71, 14, 70, 67, 39], ⟨347, true, (112671/1000000)⟩⟩, ⟨.polynomial 9, [76, 66, 21, 71, 50], ⟨146, true, (227223/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, true, (227223/1000000)⟩, ⟨347, true, (112671/1000000)⟩, ⟨389, true, (2271/15625)⟩, ⟨138, true, (81517/500000)⟩, ⟨359, true, (238911/500000)⟩, ⟨356, true, (446999/1000000)⟩, ⟨279, true, (27261/62500)⟩, ⟨127, true, (403761/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 17, [67, 14, 59, 84, 35, 81, 55], ⟨369, true, (175951/1000000)⟩⟩, ⟨.polynomial 62, [79, 24, 66, 88, 78, 82, 46], ⟨46, true, (32117/250000)⟩⟩, ⟨.polynomial 76, [71, 12, 68, 80, 70, 78, 55], ⟨578, true, (5001/50000)⟩⟩, ⟨.polynomial 63, [69, 12, 61, 16, 5, 79, 50], ⟨379, true, (8389/50000)⟩⟩, ⟨.polynomial 22, [88, 78, 9, 90, 85, 15, 48], ⟨36, true, (3208/15625)⟩⟩, ⟨.polynomial 64, [75, 79, 72, 13, 10, 80, 54], ⟨156, true, (102771/500000)⟩⟩, ⟨.polynomial 26, [83, 75, 13, 79, 82, 76, 58], ⟨147, true, (238033/1000000)⟩⟩, ⟨.polynomial 27, [83, 11, 13, 80, 16, 76, 59], ⟨479, true, (51937/250000)⟩⟩]
def state35 : List Endpoint := [⟨479, true, (51937/250000)⟩, ⟨147, true, (238033/1000000)⟩, ⟨156, true, (102771/500000)⟩, ⟨36, true, (3208/15625)⟩, ⟨379, true, (8389/50000)⟩, ⟨578, true, (5001/50000)⟩, ⟨46, true, (32117/250000)⟩, ⟨369, true, (175951/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 28, [97, 75, 89, 20, 95, 78, 64], ⟨256, true, (3569/20000)⟩⟩, ⟨.polynomial 77, [96, 44, 83, 41, 95, 76, 60], ⟨69, true, (5093/50000)⟩⟩, ⟨.polynomial 29, [88, 26, 74, 22, 86, 80, 53], ⟨257, true, (165839/1000000)⟩⟩, ⟨.polynomial 30, [40, 46, 85, 83, 20, 78, 62], ⟨469, true, (265351/1000000)⟩⟩, ⟨.polynomial 34, [25, 45, 89, 78, 24, 31, 55], ⟨278, true, (25501/125000)⟩⟩, ⟨.polynomial 35, [85, 71, 49, 79, 48, 32, 55], ⟨178, true, (126993/1000000)⟩⟩, ⟨.polynomial 74, [9, 4, 13], ⟨39, true, (483123/1000000)⟩⟩, ⟨.polynomial 66, [13, 38, 15], ⟨14, true, (61363/125000)⟩⟩]
def state36 : List Endpoint := [⟨14, true, (61363/125000)⟩, ⟨39, true, (483123/1000000)⟩, ⟨178, true, (126993/1000000)⟩, ⟨278, true, (25501/125000)⟩, ⟨469, true, (265351/1000000)⟩, ⟨257, true, (165839/1000000)⟩, ⟨69, true, (5093/50000)⟩, ⟨256, true, (3569/20000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 67, [97, 39, 10], ⟨15, true, (86751/200000)⟩⟩, ⟨.polynomial 68, [98, 7, 48], ⟨59, true, (102583/250000)⟩⟩, ⟨.polynomial 38, [35, 94, 19], ⟨234, true, (8409/20000)⟩⟩, ⟨.polynomial 69, [36, 8, 88], ⟨235, true, (236809/500000)⟩⟩, ⟨.polynomial 39, [50, 94, 19], ⟨239, true, (48509/100000)⟩⟩, ⟨.polynomial 40, [12, 95, 52], ⟨259, true, (243461/500000)⟩⟩, ⟨.polynomial 43, [91, 18, 46], ⟨359, true, (95697/200000)⟩⟩, ⟨.polynomial 44, [16, 42, 9], ⟨148, true, (250611/500000)⟩⟩]
def state37 : List Endpoint := [⟨148, true, (250611/500000)⟩, ⟨359, true, (95697/200000)⟩, ⟨259, true, (243461/500000)⟩, ⟨239, true, (48509/100000)⟩, ⟨235, true, (236809/500000)⟩, ⟨234, true, (8409/20000)⟩, ⟨59, true, (102583/250000)⟩, ⟨15, true, (86751/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [21, 48, 82], ⟨589, true, (16429/40000)⟩⟩, ⟨.polynomial 78, [6], ⟨123, true, (8409/20000)⟩⟩, ⟨.polynomial 72, [9], ⟨13, true, (86751/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [84, 96, 54, 45, 107, 62, 87], ⟨179, true, (59569/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [84, 95, 51, 23, 10, 5, 88], ⟨569, true, (21669/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [84, 23, 52, 110, 120, 9, 3], ⟨236, true, (217119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [85, 24, 53, 111, 120, 108, 107], ⟨246, true, (266751/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [85, 2, 21, 112, 52, 20, 37], ⟨267, true, (86743/500000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (86743/500000)⟩, ⟨246, true, (266751/1000000)⟩, ⟨236, true, (217119/1000000)⟩, ⟨569, true, (21669/100000)⟩, ⟨179, true, (59569/500000)⟩, ⟨13, true, (86751/200000)⟩, ⟨123, true, (8409/20000)⟩, ⟨589, true, (16429/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨267, true, (86743/500000)⟩, ⟨246, true, (266751/1000000)⟩, ⟨236, true, (217119/1000000)⟩, ⟨569, true, (21669/100000)⟩, ⟨179, true, (59569/500000)⟩, ⟨13, true, (86751/200000)⟩, ⟨589, true, (16429/40000)⟩, ⟨148, true, (250611/500000)⟩, ⟨259, true, (243461/500000)⟩, ⟨239, true, (48509/100000)⟩, ⟨234, true, (8409/20000)⟩, ⟨14, true, (61363/125000)⟩, ⟨39, true, (483123/1000000)⟩, ⟨178, true, (126993/1000000)⟩, ⟨278, true, (25501/125000)⟩, ⟨469, true, (265351/1000000)⟩, ⟨69, true, (5093/50000)⟩, ⟨256, true, (3569/20000)⟩, ⟨479, true, (51937/250000)⟩, ⟨147, true, (238033/1000000)⟩, ⟨379, true, (8389/50000)⟩, ⟨578, true, (5001/50000)⟩, ⟨369, true, (175951/1000000)⟩, ⟨146, true, (227223/1000000)⟩, ⟨347, true, (112671/1000000)⟩, ⟨138, true, (81517/500000)⟩, ⟨356, true, (446999/1000000)⟩, ⟨279, true, (27261/62500)⟩, ⟨137, true, (244633/1000000)⟩, ⟨237, true, (214779/1000000)⟩, ⟨478, true, (34049/250000)⟩, ⟨126, true, (2217/20000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51361471943/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 31, 32, 33, 35, 37, 38, 48, 49, 51, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [50, 24, 73, 29, 86, 81, 79], ⟨57, true, (129179/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [51, 25, 74, 30, 18, 27, 35], ⟨567, true, (7431/40000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 66, 33, 4, 29, 22, 6], ⟨679, true, (85991/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 26, 34, 4, 79, 71, 28], ⟨368, true, (57157/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [48, 34, 18, 77, 12, 63, 10], ⟨579, true, (219061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 20, 76, 6, 90, 16, 82], ⟨16, true, (135219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [49, 21, 77, 7, 80, 78], ⟨126, true, (27713/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [47, 26, 35, 31, 95, 94, 92], ⟨27, true, (15341/125000)⟩⟩]
def state39 : List Endpoint := [⟨27, true, (15341/125000)⟩, ⟨126, true, (27713/250000)⟩, ⟨16, true, (135219/1000000)⟩, ⟨579, true, (219061/1000000)⟩, ⟨368, true, (57157/500000)⟩, ⟨679, true, (85991/500000)⟩, ⟨567, true, (7431/40000)⟩, ⟨57, true, (129179/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 26, 28, 32, 72, 31, 64], ⟨167, true, (120781/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 67, 37, 75, 77, 69, 16], ⟨478, true, (68157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [46, 65, 28, 0, 92, 90, 22], ⟨37, true, (115007/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [47, 66, 29, 1, 21, 87, 20], ⟨237, true, (21579/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [48, 67, 30, 2, 81, 37, 44], ⟨137, true, (244879/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [48, 68, 8, 34, 39, 9, 35], ⟨367, true, (169269/1000000)⟩⟩, ⟨.polynomial 49, [92, 30, 17], ⟨59, true, (8231/20000)⟩⟩, ⟨.polynomial 50, [3, 88, 39], ⟨234, true, (421461/1000000)⟩⟩]
def state40 : List Endpoint := [⟨234, true, (421461/1000000)⟩, ⟨59, true, (8231/20000)⟩, ⟨367, true, (169269/1000000)⟩, ⟨137, true, (244879/1000000)⟩, ⟨237, true, (21579/100000)⟩, ⟨37, true, (115007/500000)⟩, ⟨478, true, (68157/500000)⟩, ⟨167, true, (120781/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 1, [18, 9, 80], ⟨123, true, (420971/1000000)⟩⟩, ⟨.polynomial 2, [19, 88, 39], ⟨239, true, (48607/100000)⟩⟩, ⟨.polynomial 75, [91, 32, 8], ⟨248, true, (216661/500000)⟩⟩, ⟨.polynomial 51, [20, 90, 34], ⟨249, true, (312551/500000)⟩⟩, ⟨.polynomial 52, [37, 91, 23], ⟨259, true, (24407/50000)⟩⟩, ⟨.polynomial 53, [14, 21, 12], ⟨127, true, (405119/1000000)⟩⟩, ⟨.polynomial 54, [22, 93, 19], ⟨279, true, (109617/250000)⟩⟩, ⟨.polynomial 55, [89, 9, 21], ⟨356, true, (112011/250000)⟩⟩]
def state41 : List Endpoint := [⟨356, true, (112011/250000)⟩, ⟨279, true, (109617/250000)⟩, ⟨127, true, (405119/1000000)⟩, ⟨259, true, (24407/50000)⟩, ⟨249, true, (312551/500000)⟩, ⟨248, true, (216661/500000)⟩, ⟨239, true, (48607/100000)⟩, ⟨123, true, (420971/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [90, 44, 19], ⟨359, true, (479841/1000000)⟩⟩, ⟨.polynomial 7, [8, 93, 101, 94, 75], ⟨138, true, (163173/1000000)⟩⟩, ⟨.polynomial 73, [102, 46, 8, 89, 73], ⟨389, true, (72899/500000)⟩⟩, ⟨.polynomial 59, [97, 14, 96, 93, 65], ⟨347, true, (56353/500000)⟩⟩, ⟨.polynomial 9, [102, 92, 21, 97, 76], ⟨146, true, (9089/40000)⟩⟩, ⟨.polynomial 17, [93, 14, 85, 110, 61, 107, 81], ⟨369, true, (88087/500000)⟩⟩, ⟨.polynomial 62, [105, 24, 92, 114, 104, 108, 72], ⟨46, true, (12847/100000)⟩⟩, ⟨.polynomial 76, [97, 12, 94, 106, 96, 104, 81], ⟨578, true, (50099/500000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (50099/500000)⟩, ⟨46, true, (12847/100000)⟩, ⟨369, true, (88087/500000)⟩, ⟨146, true, (9089/40000)⟩, ⟨347, true, (56353/500000)⟩, ⟨389, true, (72899/500000)⟩, ⟨138, true, (163173/1000000)⟩, ⟨359, true, (479841/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨578, true, (50099/500000)⟩, ⟨46, true, (12847/100000)⟩, ⟨369, true, (88087/500000)⟩, ⟨146, true, (9089/40000)⟩, ⟨347, true, (56353/500000)⟩, ⟨389, true, (72899/500000)⟩, ⟨138, true, (163173/1000000)⟩, ⟨359, true, (479841/1000000)⟩, ⟨356, true, (112011/250000)⟩, ⟨279, true, (109617/250000)⟩, ⟨127, true, (405119/1000000)⟩, ⟨259, true, (24407/50000)⟩, ⟨249, true, (312551/500000)⟩, ⟨239, true, (48607/100000)⟩, ⟨123, true, (420971/1000000)⟩, ⟨234, true, (421461/1000000)⟩, ⟨137, true, (244879/1000000)⟩, ⟨237, true, (21579/100000)⟩, ⟨37, true, (115007/500000)⟩, ⟨478, true, (68157/500000)⟩, ⟨27, true, (15341/125000)⟩, ⟨126, true, (27713/250000)⟩, ⟨16, true, (135219/1000000)⟩, ⟨579, true, (219061/1000000)⟩, ⟨57, true, (129179/500000)⟩, ⟨246, true, (266751/1000000)⟩, ⟨236, true, (217119/1000000)⟩, ⟨569, true, (21669/100000)⟩, ⟨13, true, (86751/200000)⟩, ⟨178, true, (126993/1000000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨34, true, (26497467593619/50200000000000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 31, 33, 34, 35, 37, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [59, 12, 52, 15, 5, 69, 41], ⟨379, true, (168017/1000000)⟩⟩, ⟨.polynomial 22, [78, 68, 9, 80, 75, 14, 40], ⟨36, true, (3213/15625)⟩⟩, ⟨.polynomial 64, [65, 69, 62, 13, 10, 70, 45], ⟨156, true, (3217/15625)⟩⟩, ⟨.polynomial 26, [73, 65, 13, 69, 72, 66, 49], ⟨147, true, (14891/62500)⟩⟩, ⟨.polynomial 27, [73, 11, 13, 70, 16, 66, 50], ⟨479, true, (208387/1000000)⟩⟩, ⟨.polynomial 28, [87, 65, 79, 19, 85, 68, 55], ⟨256, true, (44647/250000)⟩⟩, ⟨.polynomial 77, [86, 36, 73, 34, 85, 66, 51], ⟨69, true, (50993/500000)⟩⟩, ⟨.polynomial 29, [78, 23, 65, 21, 76, 70, 45], ⟨257, true, (33199/200000)⟩⟩]
def state43 : List Endpoint := [⟨257, true, (33199/200000)⟩, ⟨69, true, (50993/500000)⟩, ⟨256, true, (44647/250000)⟩, ⟨479, true, (208387/1000000)⟩, ⟨147, true, (14891/62500)⟩, ⟨156, true, (3217/15625)⟩, ⟨36, true, (3213/15625)⟩, ⟨379, true, (168017/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 30, [33, 38, 75, 73, 20, 68, 53], ⟨469, true, (265371/1000000)⟩⟩, ⟨.polynomial 34, [24, 38, 79, 68, 23, 28, 47], ⟨278, true, (204421/1000000)⟩⟩, ⟨.polynomial 35, [75, 62, 41, 69, 40, 29, 47], ⟨178, true, (127019/1000000)⟩⟩, ⟨.polynomial 74, [9, 4, 13], ⟨39, true, (30237/62500)⟩⟩, ⟨.polynomial 66, [13, 34, 15], ⟨14, true, (245457/500000)⟩⟩, ⟨.polynomial 67, [87, 35, 10], ⟨15, true, (434107/1000000)⟩⟩, ⟨.polynomial 68, [88, 7, 41], ⟨59, true, (102919/250000)⟩⟩, ⟨.polynomial 38, [32, 84, 19], ⟨234, true, (52687/125000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (52687/125000)⟩, ⟨59, true, (102919/250000)⟩, ⟨15, true, (434107/1000000)⟩, ⟨14, true, (245457/500000)⟩, ⟨39, true, (30237/62500)⟩, ⟨178, true, (127019/1000000)⟩, ⟨278, true, (204421/1000000)⟩, ⟨469, true, (265371/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 69, [33, 8, 78], ⟨235, true, (94957/200000)⟩⟩, ⟨.polynomial 39, [43, 84, 19], ⟨239, true, (486293/1000000)⟩⟩, ⟨.polynomial 40, [12, 85, 45], ⟨259, true, (244139/500000)⟩⟩, ⟨.polynomial 43, [81, 18, 42], ⟨359, true, (240039/500000)⟩⟩, ⟨.polynomial 44, [16, 39, 9], ⟨148, true, (501589/1000000)⟩⟩, ⟨.polynomial 45, [21, 44, 73], ⟨589, true, (412259/1000000)⟩⟩, ⟨.polynomial 78, [6], ⟨123, true, (52687/125000)⟩⟩, ⟨.polynomial 72, [9], ⟨13, true, (434107/1000000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (434107/1000000)⟩, ⟨123, true, (52687/125000)⟩, ⟨589, true, (412259/1000000)⟩, ⟨148, true, (501589/1000000)⟩, ⟨359, true, (240039/500000)⟩, ⟨259, true, (244139/500000)⟩, ⟨239, true, (486293/1000000)⟩, ⟨235, true, (94957/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 86, 48, 42, 97, 54, 78], ⟨179, true, (59571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 85, 47, 23, 10, 5, 79], ⟨569, true, (217209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [75, 23, 48, 100, 110, 9, 3], ⟨236, true, (217509/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 24, 49, 101, 110, 98, 97], ⟨246, true, (266759/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [76, 2, 21, 102, 48, 20, 37], ⟨267, true, (34781/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [76, 33, 98, 46, 111, 106, 104], ⟨57, true, (258373/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [77, 34, 99, 47, 24, 38, 62], ⟨567, true, (46487/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 91, 52, 4, 40, 30, 6], ⟨679, true, (172347/1000000)⟩⟩]
def state46 : List Endpoint := [⟨679, true, (172347/1000000)⟩, ⟨567, true, (46487/250000)⟩, ⟨57, true, (258373/1000000)⟩, ⟨267, true, (34781/200000)⟩, ⟨246, true, (266759/1000000)⟩, ⟨236, true, (217509/1000000)⟩, ⟨569, true, (217209/1000000)⟩, ⟨179, true, (59571/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 35, 53, 4, 104, 96, 38], ⟨368, true, (28589/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [74, 52, 23, 102, 14, 89, 11], ⟨579, true, (219627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [74, 25, 101, 6, 115, 21, 107], ⟨16, true, (6761/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [75, 26, 102, 7, 105, 103], ⟨126, true, (110853/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [74, 32, 52, 40, 120, 119, 117], ⟨27, true, (122757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [74, 32, 36, 41, 97, 40, 90], ⟨167, true, (120821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [74, 93, 54, 100, 102, 95, 17], ⟨478, true, (136353/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,3, false⟩, [73, 91, 34, 0, 117, 115, 27], ⟨37, true, (23017/100000)⟩⟩]
def state47 : List Endpoint := [⟨37, true, (23017/100000)⟩, ⟨478, true, (136353/1000000)⟩, ⟨167, true, (120821/1000000)⟩, ⟨27, true, (122757/1000000)⟩, ⟨126, true, (110853/1000000)⟩, ⟨16, true, (6761/50000)⟩, ⟨579, true, (219627/1000000)⟩, ⟨368, true, (28589/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨37, true, (23017/100000)⟩, ⟨478, true, (136353/1000000)⟩, ⟨167, true, (120821/1000000)⟩, ⟨27, true, (122757/1000000)⟩, ⟨126, true, (110853/1000000)⟩, ⟨16, true, (6761/50000)⟩, ⟨579, true, (219627/1000000)⟩, ⟨368, true, (28589/250000)⟩, ⟨679, true, (172347/1000000)⟩, ⟨567, true, (46487/250000)⟩, ⟨57, true, (258373/1000000)⟩, ⟨267, true, (34781/200000)⟩, ⟨246, true, (266759/1000000)⟩, ⟨236, true, (217509/1000000)⟩, ⟨569, true, (217209/1000000)⟩, ⟨13, true, (434107/1000000)⟩, ⟨123, true, (52687/125000)⟩, ⟨239, true, (486293/1000000)⟩, ⟨234, true, (52687/125000)⟩, ⟨178, true, (127019/1000000)⟩, ⟨278, true, (204421/1000000)⟩, ⟨469, true, (265371/1000000)⟩, ⟨69, true, (50993/500000)⟩, ⟨256, true, (44647/250000)⟩, ⟨479, true, (208387/1000000)⟩, ⟨379, true, (168017/1000000)⟩, ⟨578, true, (50099/500000)⟩, ⟨369, true, (88087/500000)⟩, ⟨347, true, (56353/500000)⟩, ⟨138, true, (163173/1000000)⟩, ⟨356, true, (112011/250000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 22, 24, 29, 30, 31, 33, 34, 35, 39, 40, 42, 44, 46, 48, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 117, 119, 120, 121, 122, 123, 124] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [35, 53, 24, 1, 18, 73, 17], ⟨237, true, (43239/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [36, 54, 25, 2, 67, 30, 32], ⟨137, true, (61243/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [36, 55, 8, 28, 32, 9, 29], ⟨367, true, (42373/250000)⟩⟩, ⟨.polynomial 49, [78, 25, 17], ⟨59, true, (82439/200000)⟩⟩, ⟨.polynomial 50, [3, 74, 32], ⟨234, true, (421901/1000000)⟩⟩, ⟨.polynomial 2, [18, 73, 32], ⟨239, true, (486683/1000000)⟩⟩, ⟨.polynomial 75, [76, 26, 7], ⟨248, true, (216887/500000)⟩⟩, ⟨.polynomial 51, [19, 75, 28], ⟨249, true, (62513/100000)⟩⟩]
def state48 : List Endpoint := [⟨249, true, (62513/100000)⟩, ⟨248, true, (216887/500000)⟩, ⟨239, true, (486683/1000000)⟩, ⟨234, true, (421901/1000000)⟩, ⟨59, true, (82439/200000)⟩, ⟨367, true, (42373/250000)⟩, ⟨137, true, (61243/250000)⟩, ⟨237, true, (43239/200000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [31, 76, 22], ⟨259, true, (488797/1000000)⟩⟩, ⟨.polynomial 53, [13, 20, 11], ⟨127, true, (405579/1000000)⟩⟩, ⟨.polynomial 54, [21, 78, 18], ⟨279, true, (109813/250000)⟩⟩, ⟨.polynomial 55, [74, 8, 20], ⟨356, true, (11211/25000)⟩⟩, ⟨.polynomial 4, [75, 37, 18], ⟨359, true, (120161/250000)⟩⟩, ⟨.polynomial 7, [29, 78, 86, 79, 61], ⟨138, true, (163247/1000000)⟩⟩, ⟨.polynomial 73, [87, 39, 8, 74, 59], ⟨389, true, (36497/250000)⟩⟩, ⟨.polynomial 59, [82, 13, 81, 78, 52], ⟨347, true, (112719/1000000)⟩⟩]
def state49 : List Endpoint := [⟨347, true, (112719/1000000)⟩, ⟨389, true, (36497/250000)⟩, ⟨138, true, (163247/1000000)⟩, ⟨359, true, (120161/250000)⟩, ⟨356, true, (11211/25000)⟩, ⟨279, true, (109813/250000)⟩, ⟨127, true, (405579/1000000)⟩, ⟨259, true, (488797/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 9, [87, 77, 20, 82, 62], ⟨146, true, (113613/500000)⟩⟩, ⟨.polynomial 17, [78, 13, 71, 93, 48, 92, 67], ⟨369, true, (35253/200000)⟩⟩, ⟨.polynomial 76, [81, 11, 78, 90, 80, 88, 66], ⟨578, true, (50131/500000)⟩⟩, ⟨.polynomial 63, [79, 11, 72, 14, 4, 89, 61], ⟨379, true, (168109/1000000)⟩⟩, ⟨.polynomial 22, [96, 88, 8, 97, 95, 14, 60], ⟨36, true, (41153/200000)⟩⟩, ⟨.polynomial 64, [85, 89, 82, 12, 9, 90, 65], ⟨156, true, (103013/500000)⟩⟩, ⟨.polynomial 26, [93, 85, 12, 89, 92, 86, 69], ⟨147, true, (238331/1000000)⟩⟩, ⟨.polynomial 27, [93, 10, 12, 90, 15, 86, 70], ⟨479, true, (104309/500000)⟩⟩]
def state50 : List Endpoint := [⟨479, true, (104309/500000)⟩, ⟨147, true, (238331/1000000)⟩, ⟨156, true, (103013/500000)⟩, ⟨36, true, (41153/200000)⟩, ⟨379, true, (168109/1000000)⟩, ⟨578, true, (50131/500000)⟩, ⟨369, true, (35253/200000)⟩, ⟨146, true, (113613/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 28, [104, 85, 99, 40, 102, 88, 75], ⟨256, true, (89331/500000)⟩⟩, ⟨.polynomial 77, [103, 56, 93, 40, 102, 86, 71], ⟨69, true, (25509/250000)⟩⟩, ⟨.polynomial 29, [98, 24, 85, 42, 96, 90, 65], ⟨257, true, (166071/1000000)⟩⟩, ⟨.polynomial 30, [39, 58, 95, 93, 19, 88, 73], ⟨469, true, (132689/500000)⟩⟩, ⟨.polynomial 34, [23, 47, 99, 88, 44, 29, 67], ⟨278, true, (204597/1000000)⟩⟩, ⟨.polynomial 35, [95, 82, 61, 89, 60, 30, 67], ⟨178, true, (31757/250000)⟩⟩, ⟨.polynomial 67, [105, 35, 8], ⟨15, true, (217123/500000)⟩⟩, ⟨.polynomial 68, [106, 5, 45], ⟨59, true, (82449/200000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (82449/200000)⟩, ⟨15, true, (217123/500000)⟩, ⟨178, true, (31757/250000)⟩, ⟨278, true, (204597/1000000)⟩, ⟨469, true, (132689/500000)⟩, ⟨257, true, (166071/1000000)⟩, ⟨69, true, (25509/250000)⟩, ⟨256, true, (89331/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨59, true, (82449/200000)⟩, ⟨15, true, (217123/500000)⟩, ⟨178, true, (31757/250000)⟩, ⟨278, true, (204597/1000000)⟩, ⟨469, true, (132689/500000)⟩, ⟨257, true, (166071/1000000)⟩, ⟨69, true, (25509/250000)⟩, ⟨256, true, (89331/500000)⟩, ⟨479, true, (104309/500000)⟩, ⟨147, true, (238331/1000000)⟩, ⟨156, true, (103013/500000)⟩, ⟨36, true, (41153/200000)⟩, ⟨379, true, (168109/1000000)⟩, ⟨578, true, (50131/500000)⟩, ⟨369, true, (35253/200000)⟩, ⟨146, true, (113613/500000)⟩, ⟨347, true, (112719/1000000)⟩, ⟨138, true, (163247/1000000)⟩, ⟨356, true, (11211/25000)⟩, ⟨279, true, (109813/250000)⟩, ⟨137, true, (61243/250000)⟩, ⟨237, true, (43239/200000)⟩, ⟨37, true, (23017/100000)⟩, ⟨478, true, (136353/1000000)⟩, ⟨27, true, (122757/1000000)⟩, ⟨126, true, (110853/1000000)⟩, ⟨16, true, (6761/50000)⟩, ⟨579, true, (219627/1000000)⟩, ⟨57, true, (258373/1000000)⟩, ⟨236, true, (217509/1000000)⟩, ⟨569, true, (217209/1000000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 30, 31, 32, 33, 35, 36, 37, 38, 42, 45, 46, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 38, [21, 70, 16], ⟨234, true, (210957/500000)⟩⟩, ⟨.polynomial 69, [22, 6, 64], ⟨235, true, (237633/500000)⟩⟩, ⟨.polynomial 39, [31, 70, 16], ⟨239, true, (243387/500000)⟩⟩, ⟨.polynomial 40, [10, 71, 33], ⟨259, true, (488871/1000000)⟩⟩, ⟨.polynomial 43, [67, 16, 31], ⟨359, true, (15023/31250)⟩⟩, ⟨.polynomial 44, [14, 28, 7], ⟨148, true, (31357/62500)⟩⟩, ⟨.polynomial 45, [19, 33, 59], ⟨589, true, (412889/1000000)⟩⟩, ⟨.polynomial 78, [6], ⟨123, true, (210957/500000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (210957/500000)⟩, ⟨589, true, (412889/1000000)⟩, ⟨148, true, (31357/62500)⟩, ⟨359, true, (15023/31250)⟩, ⟨259, true, (488871/1000000)⟩, ⟨239, true, (243387/500000)⟩, ⟨235, true, (237633/500000)⟩, ⟨234, true, (210957/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 72, [9], ⟨13, true, (217123/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 72, 37, 31, 83, 40, 64], ⟨179, true, (14893/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [61, 71, 36, 21, 10, 5, 65], ⟨569, true, (8697/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [61, 21, 37, 86, 93, 9, 3], ⟨236, true, (217667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [62, 22, 38, 87, 93, 84, 83], ⟨246, true, (133381/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [62, 2, 19, 88, 37, 18, 32], ⟨267, true, (174051/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [62, 30, 84, 35, 21, 32, 47], ⟨567, true, (186017/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 76, 40, 3, 34, 27, 5], ⟨679, true, (6899/40000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (6899/40000)⟩, ⟨567, true, (186017/1000000)⟩, ⟨267, true, (174051/1000000)⟩, ⟨246, true, (133381/500000)⟩, ⟨236, true, (217667/1000000)⟩, ⟨569, true, (8697/40000)⟩, ⟨179, true, (14893/125000)⟩, ⟨13, true, (217123/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 31, 41, 3, 89, 81, 33], ⟨368, true, (114379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [59, 40, 20, 87, 13, 74, 10], ⟨579, true, (109931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [59, 22, 86, 5, 89, 87], ⟨126, true, (55427/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 28, 39, 35, 101, 100, 98], ⟨27, true, (122769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 28, 32, 36, 81, 35, 74], ⟨167, true, (30209/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 77, 41, 84, 86, 79, 15], ⟨478, true, (68183/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [57, 75, 30, 0, 21, 95, 19], ⟨237, true, (54089/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [58, 76, 31, 1, 89, 40, 54], ⟨137, true, (122511/500000)⟩⟩]
def state54 : List Endpoint := [⟨137, true, (122511/500000)⟩, ⟨237, true, (54089/250000)⟩, ⟨478, true, (68183/500000)⟩, ⟨167, true, (30209/250000)⟩, ⟨27, true, (122769/1000000)⟩, ⟨126, true, (55427/500000)⟩, ⟨579, true, (109931/500000)⟩, ⟨368, true, (114379/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 77, 6, 37, 42, 7, 38], ⟨367, true, (169583/1000000)⟩⟩, ⟨.polynomial 49, [100, 31, 14], ⟨59, true, (412461/1000000)⟩⟩, ⟨.polynomial 50, [3, 96, 42], ⟨234, true, (16883/40000)⟩⟩, ⟨.polynomial 2, [15, 95, 41], ⟨239, true, (121733/250000)⟩⟩, ⟨.polynomial 75, [98, 31, 6], ⟨248, true, (433963/1000000)⟩⟩, ⟨.polynomial 51, [16, 97, 33], ⟨249, true, (31257/50000)⟩⟩, ⟨.polynomial 52, [37, 98, 19], ⟨259, true, (489087/1000000)⟩⟩, ⟨.polynomial 53, [12, 17, 10], ⟨127, true, (405741/1000000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (405741/1000000)⟩, ⟨259, true, (489087/1000000)⟩, ⟨249, true, (31257/50000)⟩, ⟨248, true, (433963/1000000)⟩, ⟨239, true, (121733/250000)⟩, ⟨234, true, (16883/40000)⟩, ⟨59, true, (412461/1000000)⟩, ⟨367, true, (169583/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨127, true, (405741/1000000)⟩, ⟨259, true, (489087/1000000)⟩, ⟨249, true, (31257/50000)⟩, ⟨248, true, (433963/1000000)⟩, ⟨239, true, (121733/250000)⟩, ⟨234, true, (16883/40000)⟩, ⟨59, true, (412461/1000000)⟩, ⟨367, true, (169583/1000000)⟩, ⟨137, true, (122511/500000)⟩, ⟨237, true, (54089/250000)⟩, ⟨478, true, (68183/500000)⟩, ⟨27, true, (122769/1000000)⟩, ⟨126, true, (55427/500000)⟩, ⟨579, true, (109931/500000)⟩, ⟨679, true, (6899/40000)⟩, ⟨567, true, (186017/1000000)⟩, ⟨267, true, (174051/1000000)⟩, ⟨246, true, (133381/500000)⟩, ⟨236, true, (217667/1000000)⟩, ⟨569, true, (8697/40000)⟩, ⟨179, true, (14893/125000)⟩, ⟨13, true, (217123/500000)⟩, ⟨123, true, (210957/500000)⟩, ⟨178, true, (31757/250000)⟩, ⟨379, true, (168109/1000000)⟩, ⟨16, true, (6761/50000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 34, 44, 58, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 54, [16, 61, 14], ⟨279, true, (219763/500000)⟩⟩, ⟨.polynomial 55, [57, 8, 16], ⟨356, true, (2243/5000)⟩⟩, ⟨.polynomial 4, [58, 26, 15], ⟨359, true, (480971/1000000)⟩⟩, ⟨.polynomial 7, [25, 61, 69, 62, 45], ⟨138, true, (32661/200000)⟩⟩, ⟨.polynomial 73, [70, 28, 8, 57, 43], ⟨389, true, (9129/62500)⟩⟩, ⟨.polynomial 59, [65, 13, 64, 61, 37], ⟨347, true, (56363/500000)⟩⟩, ⟨.polynomial 9, [70, 60, 18, 65, 46], ⟨146, true, (227227/1000000)⟩⟩, ⟨.polynomial 17, [61, 13, 54, 75, 33, 74, 51], ⟨369, true, (176303/1000000)⟩⟩]
def state56 : List Endpoint := [⟨369, true, (176303/1000000)⟩, ⟨146, true, (227227/1000000)⟩, ⟨347, true, (56363/500000)⟩, ⟨389, true, (9129/62500)⟩, ⟨138, true, (32661/200000)⟩, ⟨359, true, (480971/1000000)⟩, ⟨356, true, (2243/5000)⟩, ⟨279, true, (219763/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 76, [64, 11, 61, 73, 63, 71, 50], ⟨578, true, (1567/15625)⟩⟩, ⟨.polynomial 63, [62, 11, 55, 14, 4, 72, 45], ⟨379, true, (84073/500000)⟩⟩, ⟨.polynomial 22, [78, 71, 8, 79, 77, 14, 45], ⟨36, true, (205819/1000000)⟩⟩, ⟨.polynomial 64, [68, 72, 65, 12, 9, 73, 49], ⟨156, true, (41217/200000)⟩⟩, ⟨.polynomial 26, [76, 68, 12, 72, 75, 69, 53], ⟨147, true, (119179/500000)⟩⟩, ⟨.polynomial 27, [76, 10, 12, 73, 15, 69, 54], ⟨479, true, (41741/200000)⟩⟩, ⟨.polynomial 28, [86, 68, 81, 36, 84, 71, 59], ⟨256, true, (178721/1000000)⟩⟩, ⟨.polynomial 77, [85, 41, 76, 36, 84, 69, 55], ⟨69, true, (20411/200000)⟩⟩]
def state57 : List Endpoint := [⟨69, true, (20411/200000)⟩, ⟨256, true, (178721/1000000)⟩, ⟨479, true, (41741/200000)⟩, ⟨147, true, (119179/500000)⟩, ⟨156, true, (41217/200000)⟩, ⟨36, true, (205819/1000000)⟩, ⟨379, true, (84073/500000)⟩, ⟨578, true, (1567/15625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 29, [81, 24, 68, 38, 79, 73, 50], ⟨257, true, (83063/500000)⟩⟩, ⟨.polynomial 30, [34, 43, 78, 76, 19, 71, 57], ⟨469, true, (13269/50000)⟩⟩, ⟨.polynomial 34, [23, 41, 82, 71, 40, 28, 52], ⟨278, true, (102349/500000)⟩⟩, ⟨.polynomial 35, [78, 65, 46, 72, 45, 29, 52], ⟨178, true, (127031/1000000)⟩⟩, ⟨.polynomial 67, [87, 45, 8], ⟨15, true, (86861/200000)⟩⟩, ⟨.polynomial 68, [88, 5, 40], ⟨59, true, (1289/3125)⟩⟩, ⟨.polynomial 38, [31, 85, 16], ⟨234, true, (211041/500000)⟩⟩, ⟨.polynomial 69, [32, 6, 79], ⟨235, true, (237741/500000)⟩⟩]
def state58 : List Endpoint := [⟨235, true, (237741/500000)⟩, ⟨234, true, (211041/500000)⟩, ⟨59, true, (1289/3125)⟩, ⟨15, true, (86861/200000)⟩, ⟨178, true, (127031/1000000)⟩, ⟨278, true, (102349/500000)⟩, ⟨469, true, (13269/50000)⟩, ⟨257, true, (83063/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [42, 85, 16], ⟨239, true, (48697/100000)⟩⟩, ⟨.polynomial 40, [10, 86, 44], ⟨259, true, (244573/500000)⟩⟩, ⟨.polynomial 43, [82, 16, 39], ⟨359, true, (30063/62500)⟩⟩, ⟨.polynomial 44, [14, 37, 7], ⟨148, true, (100351/200000)⟩⟩, ⟨.polynomial 45, [19, 41, 74], ⟨589, true, (8263/20000)⟩⟩, ⟨.polynomial 78, [6], ⟨123, true, (211041/500000)⟩⟩, ⟨.polynomial 72, [9], ⟨13, true, (86861/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [76, 85, 56, 20, 9, 4, 79], ⟨569, true, (108757/500000)⟩⟩]
def state59 : List Endpoint := [⟨569, true, (108757/500000)⟩, ⟨13, true, (86861/200000)⟩, ⟨123, true, (211041/500000)⟩, ⟨589, true, (8263/20000)⟩, ⟨148, true, (100351/200000)⟩, ⟨359, true, (30063/62500)⟩, ⟨259, true, (244573/500000)⟩, ⟨239, true, (48697/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [76, 20, 57, 99, 106, 8, 2], ⟨236, true, (43547/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [77, 21, 58, 100, 106, 98, 97], ⟨246, true, (266763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [77, 2, 18, 101, 45, 17, 33], ⟨267, true, (174107/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [77, 29, 98, 44, 20, 33, 63], ⟨567, true, (3721/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 90, 48, 3, 35, 26, 56], ⟨679, true, (172519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 30, 49, 3, 103, 95, 33], ⟨368, true, (114397/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [74, 48, 19, 101, 12, 88, 9], ⟨579, true, (219963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [73, 26, 47, 33, 113, 112, 110], ⟨27, true, (4911/40000)⟩⟩]
def state60 : List Endpoint := [⟨27, true, (4911/40000)⟩, ⟨579, true, (219963/1000000)⟩, ⟨368, true, (114397/1000000)⟩, ⟨679, true, (172519/1000000)⟩, ⟨567, true, (3721/20000)⟩, ⟨267, true, (174107/1000000)⟩, ⟨246, true, (266763/1000000)⟩, ⟨236, true, (43547/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨27, true, (4911/40000)⟩, ⟨579, true, (219963/1000000)⟩, ⟨368, true, (114397/1000000)⟩, ⟨679, true, (172519/1000000)⟩, ⟨567, true, (3721/20000)⟩, ⟨267, true, (174107/1000000)⟩, ⟨246, true, (266763/1000000)⟩, ⟨236, true, (43547/200000)⟩, ⟨569, true, (108757/500000)⟩, ⟨13, true, (86861/200000)⟩, ⟨123, true, (211041/500000)⟩, ⟨148, true, (100351/200000)⟩, ⟨239, true, (48697/100000)⟩, ⟨234, true, (211041/500000)⟩, ⟨178, true, (127031/1000000)⟩, ⟨278, true, (102349/500000)⟩, ⟨469, true, (13269/50000)⟩, ⟨69, true, (20411/200000)⟩, ⟨256, true, (178721/1000000)⟩, ⟨479, true, (41741/200000)⟩, ⟨379, true, (84073/500000)⟩, ⟨578, true, (1567/15625)⟩, ⟨369, true, (176303/1000000)⟩, ⟨146, true, (227227/1000000)⟩, ⟨347, true, (56363/500000)⟩, ⟨138, true, (32661/200000)⟩, ⟨356, true, (2243/5000)⟩, ⟨137, true, (122511/500000)⟩, ⟨126, true, (55427/500000)⟩, ⟨16, true, (6761/50000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (328507/500000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 17, 20, 21, 22, 24, 25, 26, 30, 31, 32, 33, 34, 36, 38, 48, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 19, 20, 24, 58, 23, 51], ⟨167, true, (120843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 54, 28, 61, 63, 56, 12], ⟨478, true, (13637/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [36, 52, 21, 0, 15, 72, 14], ⟨237, true, (10821/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [37, 53, 22, 1, 66, 28, 33], ⟨137, true, (245061/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [37, 54, 5, 25, 30, 6, 26], ⟨367, true, (84813/500000)⟩⟩, ⟨.polynomial 49, [76, 22, 13], ⟨59, true, (412569/1000000)⟩⟩, ⟨.polynomial 50, [3, 73, 30], ⟨234, true, (211073/500000)⟩⟩, ⟨.polynomial 2, [14, 72, 29], ⟨239, true, (243519/500000)⟩⟩]
def state61 : List Endpoint := [⟨239, true, (243519/500000)⟩, ⟨234, true, (211073/500000)⟩, ⟨59, true, (412569/1000000)⟩, ⟨367, true, (84813/500000)⟩, ⟨137, true, (245061/1000000)⟩, ⟨237, true, (10821/50000)⟩, ⟨478, true, (13637/100000)⟩, ⟨167, true, (120843/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 75, [75, 23, 6], ⟨248, true, (108517/250000)⟩⟩, ⟨.polynomial 51, [15, 74, 25], ⟨249, true, (625143/1000000)⟩⟩, ⟨.polynomial 52, [28, 75, 18], ⟨259, true, (97847/200000)⟩⟩, ⟨.polynomial 53, [39, 16, 10], ⟨127, true, (101451/250000)⟩⟩, ⟨.polynomial 54, [17, 77, 15], ⟨279, true, (219813/500000)⟩⟩, ⟨.polynomial 55, [73, 8, 17], ⟨356, true, (112169/250000)⟩⟩, ⟨.polynomial 4, [74, 34, 15], ⟨359, true, (481109/1000000)⟩⟩, ⟨.polynomial 7, [25, 77, 85, 78, 61], ⟨138, true, (163329/1000000)⟩⟩]
def state62 : List Endpoint := [⟨138, true, (163329/1000000)⟩, ⟨359, true, (481109/1000000)⟩, ⟨356, true, (112169/250000)⟩, ⟨279, true, (219813/500000)⟩, ⟨127, true, (101451/250000)⟩, ⟨259, true, (97847/200000)⟩, ⟨249, true, (625143/1000000)⟩, ⟨248, true, (108517/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 73, [86, 36, 8, 73, 59], ⟨389, true, (9131/62500)⟩⟩, ⟨.polynomial 59, [81, 13, 80, 77, 53], ⟨347, true, (112731/1000000)⟩⟩, ⟨.polynomial 17, [76, 12, 69, 90, 48, 89, 66], ⟨369, true, (88159/500000)⟩⟩, ⟨.polynomial 76, [79, 10, 76, 88, 78, 86, 65], ⟨578, true, (100303/1000000)⟩⟩, ⟨.polynomial 63, [77, 10, 70, 13, 3, 87, 60], ⟨379, true, (168161/1000000)⟩⟩, ⟨.polynomial 22, [93, 86, 7, 94, 92, 13, 60], ⟨36, true, (205843/1000000)⟩⟩, ⟨.polynomial 64, [83, 87, 80, 11, 8, 88, 64], ⟨156, true, (103057/500000)⟩⟩, ⟨.polynomial 26, [91, 83, 11, 87, 90, 84, 68], ⟨147, true, (7449/31250)⟩⟩]
def state63 : List Endpoint := [⟨147, true, (7449/31250)⟩, ⟨156, true, (103057/500000)⟩, ⟨36, true, (205843/1000000)⟩, ⟨379, true, (168161/1000000)⟩, ⟨578, true, (100303/1000000)⟩, ⟨369, true, (88159/500000)⟩, ⟨347, true, (112731/1000000)⟩, ⟨389, true, (9131/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨147, true, (7449/31250)⟩, ⟨156, true, (103057/500000)⟩, ⟨36, true, (205843/1000000)⟩, ⟨379, true, (168161/1000000)⟩, ⟨578, true, (100303/1000000)⟩, ⟨369, true, (88159/500000)⟩, ⟨347, true, (112731/1000000)⟩, ⟨138, true, (163329/1000000)⟩, ⟨359, true, (481109/1000000)⟩, ⟨356, true, (112169/250000)⟩, ⟨279, true, (219813/500000)⟩, ⟨249, true, (625143/1000000)⟩, ⟨234, true, (211073/500000)⟩, ⟨137, true, (245061/1000000)⟩, ⟨237, true, (10821/50000)⟩, ⟨478, true, (13637/100000)⟩, ⟨27, true, (4911/40000)⟩, ⟨579, true, (219963/1000000)⟩, ⟨236, true, (43547/200000)⟩, ⟨569, true, (108757/500000)⟩, ⟨13, true, (86861/200000)⟩, ⟨123, true, (211041/500000)⟩, ⟨178, true, (127031/1000000)⟩, ⟨146, true, (227227/1000000)⟩, ⟨126, true, (55427/500000)⟩, ⟨16, true, (6761/50000)⟩, ⟨139, true, (18169/100000)⟩, ⟨149, true, (51901/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨489, false, (5380890389/7875125000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25534387033/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (133989408341/500000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (5437679/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (5966112967/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 17, 20, 21, 22, 24, 25, 31, 32, 33, 34, 38, 47, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 27, [60, 8, 10, 57, 11, 53, 39], ⟨479, true, (104369/500000)⟩⟩, ⟨.polynomial 28, [68, 53, 65, 22, 67, 55, 44], ⟨256, true, (35749/200000)⟩⟩, ⟨.polynomial 77, [68, 28, 60, 22, 67, 54, 40], ⟨69, true, (6379/62500)⟩⟩, ⟨.polynomial 29, [65, 16, 53, 24, 63, 57, 37], ⟨257, true, (20769/125000)⟩⟩, ⟨.polynomial 34, [16, 26, 65, 55, 25, 19, 38], ⟨278, true, (102369/500000)⟩⟩, ⟨.polynomial 35, [61, 49, 32, 56, 31, 20, 38], ⟨178, true, (15879/125000)⟩⟩, ⟨.polynomial 68, [70, 3, 25], ⟨59, true, (206289/500000)⟩⟩, ⟨.polynomial 38, [21, 67, 13], ⟨234, true, (422151/1000000)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (422151/1000000)⟩, ⟨59, true, (206289/500000)⟩, ⟨178, true, (15879/125000)⟩, ⟨278, true, (102369/500000)⟩, ⟨257, true, (20769/125000)⟩, ⟨69, true, (6379/62500)⟩, ⟨256, true, (35749/200000)⟩, ⟨479, true, (104369/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 39, [26, 66, 13], ⟨239, true, (487053/1000000)⟩⟩, ⟨.polynomial 40, [7, 67, 28], ⟨259, true, (489259/1000000)⟩⟩, ⟨.polynomial 43, [63, 13, 27], ⟨359, true, (120281/250000)⟩⟩, ⟨.polynomial 44, [11, 26, 5], ⟨148, true, (50177/100000)⟩⟩, ⟨.polynomial 45, [16, 29, 56], ⟨589, true, (206633/500000)⟩⟩, ⟨.polynomial 78, [5], ⟨123, true, (422151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [57, 66, 39, 16, 7, 3, 60], ⟨569, true, (217551/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 16, 40, 79, 83, 77, 76], ⟨246, true, (66691/250000)⟩⟩]
def state65 : List Endpoint := [⟨246, true, (66691/250000)⟩, ⟨569, true, (217551/1000000)⟩, ⟨123, true, (422151/1000000)⟩, ⟨589, true, (206633/500000)⟩, ⟨148, true, (50177/100000)⟩, ⟨359, true, (120281/250000)⟩, ⟨259, true, (489259/1000000)⟩, ⟨239, true, (487053/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [57, 1, 13, 80, 32, 12, 26], ⟨267, true, (17413/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [57, 23, 77, 31, 15, 26, 45], ⟨567, true, (93033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 41, 42, 2, 81, 73, 25], ⟨368, true, (28601/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [54, 34, 14, 79, 9, 67, 6], ⟨579, true, (44001/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 19, 23, 26, 72, 43, 65], ⟨167, true, (24169/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 68, 34, 74, 76, 70, 9], ⟨478, true, (34093/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [52, 66, 21, 0, 14, 85, 13], ⟨237, true, (216447/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 67, 22, 1, 79, 30, 49], ⟨137, true, (245077/1000000)⟩⟩]
def state66 : List Endpoint := [⟨137, true, (245077/1000000)⟩, ⟨237, true, (216447/1000000)⟩, ⟨478, true, (34093/250000)⟩, ⟨167, true, (24169/200000)⟩, ⟨579, true, (44001/200000)⟩, ⟨368, true, (28601/250000)⟩, ⟨567, true, (93033/500000)⟩, ⟨267, true, (17413/100000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨137, true, (245077/1000000)⟩, ⟨237, true, (216447/1000000)⟩, ⟨478, true, (34093/250000)⟩, ⟨167, true, (24169/200000)⟩, ⟨579, true, (44001/200000)⟩, ⟨368, true, (28601/250000)⟩, ⟨567, true, (93033/500000)⟩, ⟨267, true, (17413/100000)⟩, ⟨569, true, (217551/1000000)⟩, ⟨123, true, (422151/1000000)⟩, ⟨178, true, (15879/125000)⟩, ⟨256, true, (35749/200000)⟩, ⟨578, true, (100303/1000000)⟩, ⟨369, true, (88159/500000)⟩, ⟨347, true, (112731/1000000)⟩, ⟨356, true, (112169/250000)⟩, ⟨126, true, (55427/500000)⟩, ⟨16, true, (6761/50000)⟩, ⟨589, false, (8507342571/12600200000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (328507/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (184990304405401/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (5437679/50200000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (739939847/1008016000)⟩, ⟨245, true, (11639528057/63001000000)⟩, ⟨56, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 18, 22, 28, 29, 30, 33, 48, 49, 53, 55, 56, 58, 61, 62, 63, 66, 68, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 93] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [18, 26, 4, 12, 15, 5, 13], ⟨367, true, (33929/200000)⟩⟩, ⟨.polynomial 50, [2, 39, 15], ⟨234, true, (211089/500000)⟩⟩, ⟨.polynomial 52, [13, 38, 10], ⟨259, true, (30581/62500)⟩⟩, ⟨.polynomial 53, [19, 10, 6], ⟨127, true, (405829/1000000)⟩⟩, ⟨.polynomial 55, [35, 3, 10], ⟨356, true, (448711/1000000)⟩⟩, ⟨.polynomial 59, [40, 5, 39, 36, 25], ⟨347, true, (56367/500000)⟩⟩, ⟨.polynomial 64, [38, 42, 36, 3, 1, 43, 28], ⟨156, true, (206127/1000000)⟩⟩, ⟨.polynomial 26, [46, 38, 3, 42, 45, 39, 31], ⟨147, true, (59593/250000)⟩⟩]
def state67 : List Endpoint := [⟨147, true, (59593/250000)⟩, ⟨156, true, (206127/1000000)⟩, ⟨347, true, (56367/500000)⟩, ⟨356, true, (448711/1000000)⟩, ⟨127, true, (405829/1000000)⟩, ⟨259, true, (30581/62500)⟩, ⟨234, true, (211089/500000)⟩, ⟨367, true, (33929/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 29, [48, 8, 36, 17, 46, 40, 29], ⟨257, true, (83081/500000)⟩⟩, ⟨.polynomial 34, [7, 19, 48, 38, 18, 11, 30], ⟨278, true, (40951/200000)⟩⟩, ⟨.polynomial 38, [11, 48, 4], ⟨234, true, (422181/1000000)⟩⟩, ⟨.polynomial 69, [12, 2, 42], ⟨235, true, (475609/1000000)⟩⟩, ⟨.polynomial 71, [50, 2, 14], ⟨248, true, (434127/1000000)⟩⟩, ⟨.polynomial 44, [5, 15, 23], ⟨148, true, (31361/62500)⟩⟩, ⟨.polynomial 78, [3], ⟨123, true, (422181/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [40, 8, 32, 56, 57, 3, 0], ⟨236, true, (8711/40000)⟩⟩]
def state68 : List Endpoint := [⟨236, true, (8711/40000)⟩, ⟨123, true, (422181/1000000)⟩, ⟨148, true, (31361/62500)⟩, ⟨248, true, (434127/1000000)⟩, ⟨235, true, (475609/1000000)⟩, ⟨234, true, (422181/1000000)⟩, ⟨278, true, (40951/200000)⟩, ⟨257, true, (83081/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨236, true, (8711/40000)⟩, ⟨148, true, (31361/62500)⟩, ⟨248, true, (434127/1000000)⟩, ⟨278, true, (40951/200000)⟩, ⟨178, true, (15879/125000)⟩, ⟨126, true, (55427/500000)⟩, ⟨459, false, (5336938929/25200400000)⟩, ⟨123, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 2, 3, 6, 26, 32, 35, 39, 42, 43, 45, 46, 49, 52, 54] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,8, true⟩, [7, 11, 5, 0, 3, 10, 4], ⟨678, true, (14997/125000)⟩⟩]
def state69 : List Endpoint := [⟨678, true, (14997/125000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-434127/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-31361/62500),[])]
def factor2 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-14997/125000),[])]
def factor3 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[5]),(-1,[3])]
def factor5 : Polynomial := [(1,[13]), ((-22207098271/25200400000),[])]
def factor6 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation7
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation7
def factor7 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-15879/125000),[])]
def factor12 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨248, true, (434127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((434127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (31361/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((31361/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (14997/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((14997/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.radial_depth.2
    have hu := hb (⟨459, false, (5336938929/25200400000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (4,5,9)) ≤ (((5336938929/25200400000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,9,1)) at hl
    rw [← signed_areaVars_index (5,9,1) true hs (by decide) (by decide +kernel)] at hl
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he hu hl ⊢
    nlinarith only [he,hu,hl]
  · have he := p.contact_order
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation7.terms (by simpa [CoordinateRelation7.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (15879/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((15879/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(189893/500000)), ((369457/500000),(220/251)), ((74187017/100400000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((581121/1000000),(156699/200000)), ((351511/1000000),(110777/200000)), ((881807/1000000),1), ((31/251),(364127/1000000)), ((31/251),(365079/1000000)), ((881807/1000000),1)]

def box0 : Box := [((31/251),(266629/1000000)), ((31/251),(380603/1000000)), ((369457/500000),(220/251)), ((74187017/100400000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((569933/1000000),(156699/200000)), ((340323/1000000),(110777/200000)), ((101431/125000),1), ((31/251),(374719/1000000)), ((31/251),(365079/1000000)), ((44061/50000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(76239/200000)⟩, ⟨1,11,false,(374719/1000000)⟩, ⟨2,9,true,(340323/1000000)⟩, ⟨3,8,true,(569933/1000000)⟩, ⟨4,5,true,(369457/500000)⟩, ⟨5,13,true,(44061/50000)⟩, ⟨6,4,true,(369457/500000)⟩, ⟨7,2,true,(369457/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,10,true,(881807/1000000)⟩, ⟨9,13,true,(881807/1000000)⟩, ⟨2,9,true,(351511/1000000)⟩, ⟨3,8,true,(581121/1000000)⟩, ⟨10,1,false,(189893/500000)⟩, ⟨11,11,false,(368533/1000000)⟩, ⟨12,11,false,(364127/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_bounds p hbox hs hstate69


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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-217664209257/1000000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-104049649/787512500))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-126310860657/500000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-1851720539661/25100000000000))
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
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((1851981507889/25100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-70567051709/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-11586914940433/50200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-102875989133/3921875000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-91354142311/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-414639/1000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-6216341137533/251000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5231376006449/25100000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3725243128163/25100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-163702227771/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1238520876889/50200000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((9136793956697/251000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6074571034077129/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (42499659733/63001000000)⟩, ⟨158, false, (25215755083/31500500000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (131770739/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (25677557433/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨236, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (21605027/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (61181701971211/125500000000000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (5231376006449/25100000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (74767/200000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (111570010618697/251000000000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨127, true, (70567051709/250000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨249, true, (280003683737491/502000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (15779680301/125000000000)⟩, ⟨236, true, (4005309693/25000000000)⟩, ⟨235, true, (44891/125000)⟩, ⟨89, true, (1979975759/3906250000)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨37, true, (217664209257/1000000000000)⟩, ⟨36, true, (190351229849/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨34, true, (29027645939769/50200000000000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨27, true, (786976199/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (42499659733/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((42499659733/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25215755083/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25215755083/31500500000))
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
    cap_seed hs (4,8,9) false (42499659733/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42499659733/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (131770739/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((131770739/251000000))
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
    cap_seed hs (3,4,9) true (25215755083/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25215755083/31500500000))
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
    cap_seed hs (2,5,1) true (25677557433/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((25677557433/31500500000))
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
    cap_seed hs (2,3,6) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((20936853/50200000))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,3,4) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (61181701971211/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-61181701971211/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (36055384489/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-36055384489/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (5231376006449/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5231376006449/25100000000000))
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (74767/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-74767/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (414639/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-414639/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (369457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-369457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (42454858383219/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-42454858383219/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (185467508950449/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-185467508950449/251000000000000))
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
    floor_seed hs (2,8,9) true (111570010618697/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-111570010618697/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (70567051709/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-70567051709/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (36284533687099/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-36284533687099/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (280003683737491/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-280003683737491/502000000000000))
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
    floor_seed hs (2,4,1) true (18620929959/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-18620929959/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5822942567/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5822942567/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (15779680301/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-15779680301/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (4005309693/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-4005309693/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (44891/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-44891/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (1979975759/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-1979975759/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (4090082557/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-4090082557/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (94457/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-94457/200000))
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
    floor_seed hs (0,3,9) true (30590242952423/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-30590242952423/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (217664209257/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-217664209257/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (190351229849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-190351229849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (369457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-369457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (29027645939769/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-29027645939769/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (786976199/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-786976199/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (6284744917/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-6284744917/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5027797527/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5027797527/25200400000))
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
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (-1,[34, 247]), (1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (-1,[478, 136]), (1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (1,[679, 135]), (-1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 3 5 1 7
def clause : Clause := [[(-1,[135, 789]), (-1,[157, 389]), (1,[137, 589]), (-1,[357, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (-1,[247]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(-1,[35, 137]), (-1,[13, 357]), (1,[37, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    signed_clause hs C70.terms (by simpa [C70.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 79, 43], ⟨49, true, (394421/1000000)⟩⟩, ⟨.polynomial 1, [75, 70, 58], ⟨234, true, (312237/1000000)⟩⟩, ⟨.polynomial 2, [77, 68, 53], ⟨123, true, (86553/250000)⟩⟩, ⟨.polynomial 3, [78, 66, 52], ⟨239, true, (86553/250000)⟩⟩, ⟨.polynomial 4, [95, 86, 93, 89, 34], ⟨46, true, (52267/500000)⟩⟩, ⟨.polynomial 5, [76, 68, 75, 69, 18], ⟨126, true, (52561/500000)⟩⟩, ⟨.polynomial 6, [96, 62, 93, 66, 37], ⟨358, true, (51281/500000)⟩⟩, ⟨.polynomial 7, [4, 63, 80, 66, 28], ⟨138, true, (76453/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (76453/500000)⟩, ⟨358, true, (51281/500000)⟩, ⟨126, true, (52561/500000)⟩, ⟨46, true, (52267/500000)⟩, ⟨239, true, (86553/250000)⟩, ⟨123, true, (86553/250000)⟩, ⟨234, true, (312237/1000000)⟩, ⟨49, true, (394421/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [106, 65, 99, 77, 29], ⟨47, true, (54797/500000)⟩⟩, ⟨.polynomial 9, [80, 60, 3, 68, 28], ⟨146, true, (110907/500000)⟩⟩, ⟨.polynomial 10, [77, 61, 4, 65, 29], ⟨156, true, (199173/1000000)⟩⟩, ⟨.polynomial 11, [82, 50, 75, 58, 23], ⟨149, true, (100803/1000000)⟩⟩, ⟨.polynomial 12, [67, 47, 63, 51, 14], ⟨139, true, (46353/250000)⟩⟩, ⟨.polynomial 13, [53, 48, 52, 49, 15], ⟨189, true, (129379/1000000)⟩⟩, ⟨.polynomial 14, [101, 46, 91, 62, 36], ⟨389, true, (133063/1000000)⟩⟩, ⟨.polynomial 15, [66, 14, 50, 106, 2, 10, 42], ⟨369, true, (145871/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (145871/1000000)⟩, ⟨389, true, (133063/1000000)⟩, ⟨189, true, (129379/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨149, true, (100803/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨146, true, (110907/500000)⟩, ⟨47, true, (54797/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 15, 48, 107, 1, 7, 42], ⟨379, true, (69749/500000)⟩⟩, ⟨.polynomial 17, [74, 114, 86, 107, 91, 102, 38], ⟨57, true, (34053/200000)⟩⟩, ⟨.polynomial 18, [2, 115, 81, 108, 14, 100, 41], ⟨236, true, (98501/500000)⟩⟩, ⟨.polynomial 18, [3, 116, 82, 109, 15, 101, 37], ⟨59, true, (155873/500000)⟩⟩, ⟨.polynomial 19, [14, 2, 57, 117, 85, 102, 45], ⟨267, true, (95007/1000000)⟩⟩, ⟨.polynomial 20, [72, 1, 56, 111, 8, 103, 46], ⟨369, true, (5443/31250)⟩⟩, ⟨.polynomial 21, [112, 91, 75, 120, 110, 94, 43], ⟨57, true, (193199/1000000)⟩⟩, ⟨.polynomial 22, [76, 91, 6, 95, 75, 92, 44], ⟨579, true, (34069/200000)⟩⟩]
def state2 : List Endpoint := [⟨579, true, (34069/200000)⟩, ⟨57, true, (193199/1000000)⟩, ⟨369, true, (5443/31250)⟩, ⟨267, true, (95007/1000000)⟩, ⟨59, true, (155873/500000)⟩, ⟨236, true, (98501/500000)⟩, ⟨57, true, (34053/200000)⟩, ⟨379, true, (69749/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [58, 22, 72, 95, 16, 93, 38], ⟨137, true, (33933/200000)⟩⟩, ⟨.polynomial 24, [115, 88, 79, 117, 107, 21, 36], ⟨36, true, (24249/125000)⟩⟩, ⟨.polynomial 24, [116, 89, 80, 118, 108, 22, 54], ⟨259, true, (350067/1000000)⟩⟩, ⟨.polynomial 25, [125, 80, 96, 117, 121, 87, 47], ⟨47, true, (66147/500000)⟩⟩, ⟨.polynomial 26, [60, 118, 105, 81, 106, 21, 34], ⟨78, true, (95933/500000)⟩⟩, ⟨.polynomial 27, [100, 82, 94, 89, 98, 84, 49], ⟨147, true, (228821/1000000)⟩⟩, ⟨.polynomial 28, [99, 82, 92, 90, 98, 83, 50], ⟨479, true, (160823/1000000)⟩⟩, ⟨.polynomial 29, [63, 86, 17, 84, 64, 24, 37], ⟨178, true, (29977/250000)⟩⟩]
def state3 : List Endpoint := [⟨178, true, (29977/250000)⟩, ⟨479, true, (160823/1000000)⟩, ⟨147, true, (228821/1000000)⟩, ⟨78, true, (95933/500000)⟩, ⟨47, true, (66147/500000)⟩, ⟨259, true, (350067/1000000)⟩, ⟨36, true, (24249/125000)⟩, ⟨137, true, (33933/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨178, true, (29977/250000)⟩, ⟨479, true, (160823/1000000)⟩, ⟨147, true, (228821/1000000)⟩, ⟨78, true, (95933/500000)⟩, ⟨47, true, (66147/500000)⟩, ⟨259, true, (350067/1000000)⟩, ⟨36, true, (24249/125000)⟩, ⟨137, true, (33933/200000)⟩, ⟨579, true, (34069/200000)⟩, ⟨57, true, (193199/1000000)⟩, ⟨369, true, (5443/31250)⟩, ⟨267, true, (95007/1000000)⟩, ⟨236, true, (98501/500000)⟩, ⟨389, true, (133063/1000000)⟩, ⟨189, true, (129379/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨149, true, (100803/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨146, true, (110907/500000)⟩, ⟨138, true, (76453/500000)⟩, ⟨358, true, (51281/500000)⟩, ⟨126, true, (52561/500000)⟩, ⟨123, true, (86553/250000)⟩, ⟨234, true, (312237/1000000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨158, false, (25215755083/31500500000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (131770739/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (111570010618697/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨249, true, (280003683737491/502000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (44891/125000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨37, true, (217664209257/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨27, true, (786976199/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 61, 62, 64, 67, 70, 71, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 100, 101, 102, 103, 104, 105, 108, 112, 113, 114, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [93, 60, 81, 22, 91, 63, 46], ⟨256, true, (9051/50000)⟩⟩, ⟨.polynomial 31, [77, 8, 57, 23, 74, 64, 33], ⟨257, true, (150919/1000000)⟩⟩, ⟨.polynomial 32, [76, 17, 72, 69, 74, 62, 42], ⟨469, true, (243131/1000000)⟩⟩, ⟨.polynomial 33, [2, 18, 73, 66, 8, 63, 43], ⟨569, true, (12769/62500)⟩⟩, ⟨.polynomial 34, [6, 63, 4, 70, 57, 64, 31], ⟨367, true, (26771/250000)⟩⟩, ⟨.polynomial 35, [63, 21, 53, 72, 18, 7, 32], ⟨379, true, (144147/1000000)⟩⟩, ⟨.polynomial 36, [1, 57, 0, 23, 16, 58, 36], ⟨679, true, (25359/250000)⟩⟩, ⟨.polynomial 37, [65, 58, 55, 70, 20, 59, 32], ⟨379, true, (72299/500000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (72299/500000)⟩, ⟨679, true, (25359/250000)⟩, ⟨379, true, (144147/1000000)⟩, ⟨367, true, (26771/250000)⟩, ⟨569, true, (12769/62500)⟩, ⟨469, true, (243131/1000000)⟩, ⟨257, true, (150919/1000000)⟩, ⟨256, true, (9051/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [102, 57, 90, 78, 100, 5, 45], ⟨69, true, (48539/500000)⟩⟩, ⟨.polynomial 39, [32, 9, 84, 67, 31, 62, 41], ⟨278, true, (39463/250000)⟩⟩, ⟨.polynomial 40, [73, 58, 61, 68, 25, 60, 39], ⟨178, true, (125647/1000000)⟩⟩, ⟨.polynomial 41, [89, 59, 72, 80, 9, 24, 35], ⟨237, true, (140559/1000000)⟩⟩, ⟨.polynomial 42, [75, 60, 64, 25, 73, 26, 36], ⟨137, true, (883/5000)⟩⟩, ⟨.polynomial 43, [17, 16, 66], ⟨48, true, (10429/25000)⟩⟩, ⟨.polynomial 44, [95, 5, 10], ⟨59, true, (197191/500000)⟩⟩, ⟨.polynomial 45, [3, 88, 80], ⟨234, true, (326559/1000000)⟩⟩]
def state5 : List Endpoint := [⟨234, true, (326559/1000000)⟩, ⟨59, true, (197191/500000)⟩, ⟨48, true, (10429/25000)⟩, ⟨137, true, (883/5000)⟩, ⟨237, true, (140559/1000000)⟩, ⟨178, true, (125647/1000000)⟩, ⟨278, true, (39463/250000)⟩, ⟨69, true, (48539/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [28, 86, 26], ⟨239, true, (232089/500000)⟩⟩, ⟨.polynomial 47, [92, 90, 45], ⟨127, true, (306931/1000000)⟩⟩, ⟨.polynomial 48, [17, 88, 14], ⟨259, true, (119581/250000)⟩⟩, ⟨.polynomial 49, [30, 89, 12], ⟨279, true, (289443/1000000)⟩⟩, ⟨.polynomial 50, [22, 73, 9], ⟨148, true, (111867/250000)⟩⟩, ⟨.polynomial 51, [71, 29, 69], ⟨589, true, (71269/200000)⟩⟩, ⟨.polynomial 52, [5, 55], ⟨237, true, (164713/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [70, 84, 32, 109, 9, 87, 78], ⟨478, true, (63697/500000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (63697/500000)⟩, ⟨237, true, (164713/1000000)⟩, ⟨589, true, (71269/200000)⟩, ⟨148, true, (111867/250000)⟩, ⟨279, true, (289443/1000000)⟩, ⟨259, true, (119581/250000)⟩, ⟨127, true, (306931/1000000)⟩, ⟨239, true, (232089/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 84, 104, 30, 107, 92, 81], ⟨456, true, (134119/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [70, 42, 105, 106, 119, 101, 100], ⟨246, true, (5347/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [71, 43, 106, 107, 116, 24, 8], ⟨267, true, (136999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [72, 44, 107, 108, 112, 47, 46], ⟨368, true, (111571/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [70, 93, 101, 5, 121, 115, 111], ⟨57, true, (68757/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [71, 94, 102, 6, 28, 91, 4], ⟨567, true, (5633/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [72, 95, 103, 7, 101, 45, 46], ⟨179, true, (113867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [71, 91, 52, 43, 11, 23, 0], ⟨679, true, (71751/500000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (71751/500000)⟩, ⟨179, true, (113867/1000000)⟩, ⟨567, true, (5633/31250)⟩, ⟨57, true, (68757/250000)⟩, ⟨368, true, (111571/1000000)⟩, ⟨267, true, (136999/1000000)⟩, ⟨246, true, (5347/20000)⟩, ⟨456, true, (134119/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨679, true, (71751/500000)⟩, ⟨567, true, (5633/31250)⟩, ⟨57, true, (68757/250000)⟩, ⟨368, true, (111571/1000000)⟩, ⟨267, true, (136999/1000000)⟩, ⟨246, true, (5347/20000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨478, true, (63697/500000)⟩, ⟨589, true, (71269/200000)⟩, ⟨148, true, (111867/250000)⟩, ⟨259, true, (119581/250000)⟩, ⟨239, true, (232089/500000)⟩, ⟨234, true, (326559/1000000)⟩, ⟨59, true, (197191/500000)⟩, ⟨137, true, (883/5000)⟩, ⟨178, true, (125647/1000000)⟩, ⟨278, true, (39463/250000)⟩, ⟨379, true, (72299/500000)⟩, ⟨469, true, (243131/1000000)⟩, ⟨479, true, (160823/1000000)⟩, ⟨147, true, (228821/1000000)⟩, ⟨36, true, (24249/125000)⟩, ⟨369, true, (5443/31250)⟩, ⟨236, true, (98501/500000)⟩, ⟨139, true, (46353/250000)⟩, ⟨146, true, (110907/500000)⟩, ⟨138, true, (76453/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 19, 21, 22, 24, 29, 33, 34, 38, 42, 44, 47, 50, 51, 56, 58, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 105, 107, 108, 109, 111, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 126, 127] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [34, 7, 16, 66, 10, 51, 8], ⟨579, true, (40897/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [34, 19, 65, 6, 81, 73, 71], ⟨16, true, (133243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [35, 20, 66, 7, 69, 67], ⟨126, true, (111621/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [33, 22, 20, 63, 59, 28, 50], ⟨167, true, (29067/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [33, 54, 18, 61, 67, 66], ⟨347, true, (51643/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 55, 19, 62, 64, 57, 14], ⟨478, true, (13061/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [34, 52, 25, 0, 88, 84, 83], ⟨27, true, (121399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [35, 53, 26, 1, 19, 76, 18], ⟨237, true, (24633/125000)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (24633/125000)⟩, ⟨27, true, (121399/1000000)⟩, ⟨478, true, (13061/100000)⟩, ⟨347, true, (51643/500000)⟩, ⟨167, true, (29067/250000)⟩, ⟨126, true, (111621/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (40897/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [36, 54, 27, 2, 70, 34, 32], ⟨137, true, (239987/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [37, 55, 28, 3, 70, 12, 31], ⟨367, true, (83303/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [37, 56, 9, 58, 86, 85, 84], ⟨37, true, (123977/500000)⟩⟩, ⟨.polynomial 53, [32, 9, 67], ⟨13, true, (84047/200000)⟩⟩, ⟨.polynomial 1, [4, 78, 7], ⟨234, true, (7867/20000)⟩⟩, ⟨.polynomial 2, [36, 10, 69], ⟨123, true, (401623/1000000)⟩⟩, ⟨.polynomial 54, [19, 78, 32], ⟨249, true, (603481/1000000)⟩⟩, ⟨.polynomial 55, [12, 19, 11], ⟨127, true, (45611/125000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (45611/125000)⟩, ⟨249, true, (603481/1000000)⟩, ⟨123, true, (401623/1000000)⟩, ⟨234, true, (7867/20000)⟩, ⟨13, true, (84047/200000)⟩, ⟨37, true, (123977/500000)⟩, ⟨367, true, (83303/500000)⟩, ⟨137, true, (239987/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 56, [20, 80, 16], ⟨279, true, (373501/1000000)⟩⟩, ⟨.polynomial 57, [74, 7, 18], ⟨356, true, (219931/500000)⟩⟩, ⟨.polynomial 58, [75, 35, 17], ⟨359, true, (442083/1000000)⟩⟩, ⟨.polynomial 59, [39, 13, 34], ⟨148, true, (242539/500000)⟩⟩, ⟨.polynomial 7, [6, 79, 89, 82, 60], ⟨138, true, (80357/500000)⟩⟩, ⟨.polynomial 60, [90, 38, 32, 76, 58], ⟨389, true, (135747/1000000)⟩⟩, ⟨.polynomial 61, [85, 13, 84, 79, 51], ⟨347, true, (56109/500000)⟩⟩, ⟨.polynomial 9, [90, 79, 20, 85, 61], ⟨146, true, (22909/100000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (22909/100000)⟩, ⟨347, true, (56109/500000)⟩, ⟨389, true, (135747/1000000)⟩, ⟨138, true, (80357/500000)⟩, ⟨148, true, (242539/500000)⟩, ⟨359, true, (442083/1000000)⟩, ⟨356, true, (219931/500000)⟩, ⟨279, true, (373501/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [86, 73, 48, 78, 53], ⟨149, true, (6533/62500)⟩⟩, ⟨.polynomial 18, [47, 106, 89, 101, 36, 96, 66], ⟨236, true, (111091/500000)⟩⟩, ⟨.polynomial 20, [82, 39, 73, 102, 50, 97, 69], ⟨369, true, (9291/50000)⟩⟩, ⟨.polynomial 63, [82, 40, 73, 103, 5, 29, 69], ⟨379, true, (81421/500000)⟩⟩, ⟨.polynomial 24, [104, 92, 10, 105, 99, 39, 60], ⟨36, true, (21221/100000)⟩⟩, ⟨.polynomial 64, [87, 93, 85, 39, 11, 94, 65], ⟨156, true, (213957/1000000)⟩⟩, ⟨.polynomial 27, [97, 87, 14, 93, 96, 88, 69], ⟨147, true, (60593/250000)⟩⟩, ⟨.polynomial 28, [97, 12, 14, 94, 16, 88, 70], ⟨479, true, (190397/1000000)⟩⟩]
def state11 : List Endpoint := [⟨479, true, (190397/1000000)⟩, ⟨147, true, (60593/250000)⟩, ⟨156, true, (213957/1000000)⟩, ⟨36, true, (21221/100000)⟩, ⟨379, true, (81421/500000)⟩, ⟨369, true, (9291/50000)⟩, ⟨236, true, (111091/500000)⟩, ⟨149, true, (6533/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨479, true, (190397/1000000)⟩, ⟨147, true, (60593/250000)⟩, ⟨156, true, (213957/1000000)⟩, ⟨36, true, (21221/100000)⟩, ⟨379, true, (81421/500000)⟩, ⟨369, true, (9291/50000)⟩, ⟨236, true, (111091/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨146, true, (22909/100000)⟩, ⟨347, true, (56109/500000)⟩, ⟨138, true, (80357/500000)⟩, ⟨148, true, (242539/500000)⟩, ⟨356, true, (219931/500000)⟩, ⟨279, true, (373501/1000000)⟩, ⟨127, true, (45611/125000)⟩, ⟨249, true, (603481/1000000)⟩, ⟨123, true, (401623/1000000)⟩, ⟨234, true, (7867/20000)⟩, ⟨13, true, (84047/200000)⟩, ⟨37, true, (123977/500000)⟩, ⟨137, true, (239987/1000000)⟩, ⟨237, true, (24633/125000)⟩, ⟨27, true, (121399/1000000)⟩, ⟨478, true, (13061/100000)⟩, ⟨126, true, (111621/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (40897/200000)⟩, ⟨57, true, (68757/250000)⟩, ⟨246, true, (5347/20000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨259, true, (119581/250000)⟩, ⟨178, true, (125647/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 34, 37, 38, 42, 47, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 108, 109, 111, 112, 113, 114, 115] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [80, 60, 74, 16, 78, 62, 50], ⟨256, true, (47207/250000)⟩⟩, ⟨.polynomial 65, [79, 33, 68, 19, 78, 61, 45], ⟨69, true, (6293/62500)⟩⟩, ⟨.polynomial 31, [73, 22, 60, 18, 71, 64, 39], ⟨257, true, (171629/1000000)⟩⟩, ⟨.polynomial 32, [31, 35, 70, 68, 18, 63, 47], ⟨469, true, (52853/200000)⟩⟩, ⟨.polynomial 33, [3, 36, 71, 66, 34, 64, 48], ⟨569, true, (22457/100000)⟩⟩, ⟨.polynomial 66, [16, 66, 15, 63, 68, 60, 42], ⟨578, true, (49563/500000)⟩⟩, ⟨.polynomial 39, [23, 37, 76, 65, 22, 29, 43], ⟨278, true, (194637/1000000)⟩⟩, ⟨.polynomial 67, [72, 59, 14, 66, 39, 30, 43], ⟨178, true, (64121/500000)⟩⟩]
def state12 : List Endpoint := [⟨178, true, (64121/500000)⟩, ⟨278, true, (194637/1000000)⟩, ⟨578, true, (49563/500000)⟩, ⟨569, true, (22457/100000)⟩, ⟨469, true, (52853/200000)⟩, ⟨257, true, (171629/1000000)⟩, ⟨69, true, (6293/62500)⟩, ⟨256, true, (47207/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [82, 33, 10], ⟨15, true, (2201/5000)⟩⟩, ⟨.polynomial 44, [83, 7, 4], ⟨59, true, (209129/500000)⟩⟩, ⟨.polynomial 45, [31, 79, 19], ⟨234, true, (201141/500000)⟩⟩, ⟨.polynomial 46, [17, 78, 16], ⟨239, true, (250501/500000)⟩⟩, ⟨.polynomial 69, [81, 5, 35], ⟨248, true, (418247/1000000)⟩⟩, ⟨.polynomial 48, [12, 80, 8], ⟨259, true, (253199/500000)⟩⟩, ⟨.polynomial 50, [15, 37, 6], ⟨148, true, (62653/125000)⟩⟩, ⟨.polynomial 51, [9, 41, 67], ⟨589, true, (396611/1000000)⟩⟩]
def state13 : List Endpoint := [⟨589, true, (396611/1000000)⟩, ⟨148, true, (62653/125000)⟩, ⟨259, true, (253199/500000)⟩, ⟨248, true, (418247/1000000)⟩, ⟨239, true, (250501/500000)⟩, ⟨234, true, (201141/500000)⟩, ⟨59, true, (209129/500000)⟩, ⟨15, true, (2201/5000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [7], ⟨13, true, (2201/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 78, 44, 36, 90, 49, 71], ⟨179, true, (121997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [67, 20, 43, 92, 99, 89, 88], ⟨246, true, (133839/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [68, 21, 44, 93, 41, 16, 33], ⟨267, true, (3317/20000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [66, 29, 89, 41, 100, 96, 95], ⟨57, true, (34381/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [67, 30, 90, 42, 20, 33, 50], ⟨567, true, (186503/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [67, 83, 19, 43, 9, 85, 79], ⟨478, true, (13317/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 83, 47, 29, 36, 27, 5], ⟨679, true, (20543/125000)⟩⟩]
def state14 : List Endpoint := [⟨679, true, (20543/125000)⟩, ⟨478, true, (13317/100000)⟩, ⟨567, true, (186503/1000000)⟩, ⟨57, true, (34381/125000)⟩, ⟨267, true, (3317/20000)⟩, ⟨246, true, (133839/500000)⟩, ⟨179, true, (121997/1000000)⟩, ⟨13, true, (2201/5000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 29, 91, 30, 103, 7, 97], ⟨16, true, (135881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 33, 49, 6, 97, 88, 35], ⟨368, true, (113679/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [66, 3, 19, 95, 12, 82, 10], ⟨579, true, (43839/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 23, 94, 8, 97, 95], ⟨126, true, (55831/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 29, 48, 37, 110, 109, 107], ⟨27, true, (122163/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 29, 33, 38, 89, 37, 82], ⟨167, true, (30171/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 85, 50, 91, 93, 87, 15], ⟨478, true, (68157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [65, 83, 31, 0, 20, 103, 19], ⟨237, true, (218083/1000000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (218083/1000000)⟩, ⟨478, true, (68157/500000)⟩, ⟨167, true, (30171/250000)⟩, ⟨27, true, (122163/1000000)⟩, ⟨126, true, (55831/500000)⟩, ⟨579, true, (43839/200000)⟩, ⟨368, true, (113679/1000000)⟩, ⟨16, true, (135881/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨237, true, (218083/1000000)⟩, ⟨478, true, (68157/500000)⟩, ⟨167, true, (30171/250000)⟩, ⟨27, true, (122163/1000000)⟩, ⟨126, true, (55831/500000)⟩, ⟨579, true, (43839/200000)⟩, ⟨368, true, (113679/1000000)⟩, ⟨16, true, (135881/1000000)⟩, ⟨679, true, (20543/125000)⟩, ⟨567, true, (186503/1000000)⟩, ⟨57, true, (34381/125000)⟩, ⟨267, true, (3317/20000)⟩, ⟨246, true, (133839/500000)⟩, ⟨259, true, (253199/500000)⟩, ⟨239, true, (250501/500000)⟩, ⟨59, true, (209129/500000)⟩, ⟨178, true, (64121/500000)⟩, ⟨469, true, (52853/200000)⟩, ⟨479, true, (190397/1000000)⟩, ⟨147, true, (60593/250000)⟩, ⟨36, true, (21221/100000)⟩, ⟨379, true, (81421/500000)⟩, ⟨369, true, (9291/50000)⟩, ⟨236, true, (111091/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨347, true, (56109/500000)⟩, ⟨138, true, (80357/500000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 18, 20, 22, 24, 28, 32, 33, 35, 36, 37, 38, 39, 41, 42, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [30, 48, 18, 1, 61, 26, 28], ⟨137, true, (30677/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [31, 49, 19, 2, 61, 7, 23], ⟨367, true, (534/3125)⟩⟩, ⟨.polynomial 53, [22, 9, 58], ⟨13, true, (441091/1000000)⟩⟩, ⟨.polynomial 1, [3, 68, 28], ⟨234, true, (423301/1000000)⟩⟩, ⟨.polynomial 2, [27, 8, 60], ⟨123, true, (106711/250000)⟩⟩, ⟨.polynomial 54, [17, 68, 22], ⟨249, true, (624943/1000000)⟩⟩, ⟨.polynomial 55, [10, 17, 8], ⟨127, true, (99549/250000)⟩⟩, ⟨.polynomial 56, [18, 70, 15], ⟨279, true, (211597/500000)⟩⟩]
def state16 : List Endpoint := [⟨279, true, (211597/500000)⟩, ⟨127, true, (99549/250000)⟩, ⟨249, true, (624943/1000000)⟩, ⟨123, true, (106711/250000)⟩, ⟨234, true, (423301/1000000)⟩, ⟨13, true, (441091/1000000)⟩, ⟨367, true, (534/3125)⟩, ⟨137, true, (30677/125000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 57, [65, 6, 17], ⟨356, true, (450383/1000000)⟩⟩, ⟨.polynomial 58, [66, 30, 14], ⟨359, true, (475037/1000000)⟩⟩, ⟨.polynomial 59, [29, 11, 26], ⟨148, true, (31683/62500)⟩⟩, ⟨.polynomial 71, [83, 10, 8, 68, 42], ⟨37, true, (50739/200000)⟩⟩, ⟨.polynomial 7, [7, 71, 80, 73, 54], ⟨138, true, (41067/250000)⟩⟩, ⟨.polynomial 60, [81, 34, 27, 68, 52], ⟨389, true, (148027/1000000)⟩⟩, ⟨.polynomial 61, [76, 13, 75, 71, 45], ⟨347, true, (112983/1000000)⟩⟩, ⟨.polynomial 18, [37, 91, 78, 87, 29, 85, 58], ⟨236, true, (23089/100000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (23089/100000)⟩, ⟨347, true, (112983/1000000)⟩, ⟨389, true, (148027/1000000)⟩, ⟨138, true, (41067/250000)⟩, ⟨37, true, (50739/200000)⟩, ⟨148, true, (31683/62500)⟩, ⟨359, true, (475037/1000000)⟩, ⟨356, true, (450383/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [72, 31, 65, 88, 44, 86, 61], ⟨369, true, (37837/200000)⟩⟩, ⟨.polynomial 63, [72, 32, 65, 89, 3, 27, 61], ⟨379, true, (10577/62500)⟩⟩, ⟨.polynomial 24, [90, 81, 9, 91, 88, 32, 52], ⟨36, true, (5457/25000)⟩⟩, ⟨.polynomial 72, [80, 82, 75, 13, 79, 83, 57], ⟨146, true, (229607/1000000)⟩⟩, ⟨.polynomial 64, [78, 83, 76, 33, 11, 84, 58], ⟨156, true, (218947/1000000)⟩⟩, ⟨.polynomial 27, [87, 78, 14, 83, 86, 79, 62], ⟨147, true, (61959/250000)⟩⟩, ⟨.polynomial 28, [87, 12, 14, 84, 16, 79, 63], ⟨479, true, (205269/1000000)⟩⟩, ⟨.polynomial 30, [99, 79, 93, 18, 97, 81, 69], ⟨256, true, (96191/500000)⟩⟩]
def state18 : List Endpoint := [⟨256, true, (96191/500000)⟩, ⟨479, true, (205269/1000000)⟩, ⟨147, true, (61959/250000)⟩, ⟨156, true, (218947/1000000)⟩, ⟨146, true, (229607/1000000)⟩, ⟨36, true, (5457/25000)⟩, ⟨379, true, (10577/62500)⟩, ⟨369, true, (37837/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 65, [98, 52, 87, 21, 97, 80, 64], ⟨69, true, (103627/1000000)⟩⟩, ⟨.polynomial 31, [92, 24, 79, 20, 90, 83, 58], ⟨257, true, (3509/20000)⟩⟩, ⟨.polynomial 32, [38, 54, 89, 87, 20, 82, 66], ⟨469, true, (133691/500000)⟩⟩, ⟨.polynomial 33, [3, 55, 90, 85, 40, 83, 67], ⟨569, true, (57381/250000)⟩⟩, ⟨.polynomial 66, [17, 85, 15, 82, 87, 79, 61], ⟨578, true, (50911/500000)⟩⟩, ⟨.polynomial 73, [25, 77, 23, 84, 43, 30, 61], ⟨278, true, (207099/1000000)⟩⟩, ⟨.polynomial 67, [91, 78, 54, 85, 58, 31, 62], ⟨178, true, (32391/250000)⟩⟩, ⟨.polynomial 68, [101, 38, 10], ⟨15, true, (111957/250000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (111957/250000)⟩, ⟨178, true, (32391/250000)⟩, ⟨278, true, (207099/1000000)⟩, ⟨578, true, (50911/500000)⟩, ⟨569, true, (57381/250000)⟩, ⟨469, true, (133691/500000)⟩, ⟨257, true, (3509/20000)⟩, ⟨69, true, (103627/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 44, [102, 7, 4], ⟨59, true, (426151/1000000)⟩⟩, ⟨.polynomial 45, [33, 98, 18], ⟨234, true, (212033/500000)⟩⟩, ⟨.polynomial 46, [18, 97, 17], ⟨239, true, (20523/40000)⟩⟩, ⟨.polynomial 48, [11, 98, 7], ⟨259, true, (257453/500000)⟩⟩, ⟨.polynomial 50, [14, 37, 5], ⟨148, true, (256857/500000)⟩⟩, ⟨.polynomial 51, [8, 42, 85], ⟨589, true, (414017/1000000)⟩⟩, ⟨.polynomial 70, [6], ⟨13, true, (111957/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 96, 49, 27, 108, 67, 89], ⟨179, true, (121999/1000000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (121999/1000000)⟩, ⟨13, true, (111957/250000)⟩, ⟨589, true, (414017/1000000)⟩, ⟨148, true, (256857/500000)⟩, ⟨259, true, (257453/500000)⟩, ⟨239, true, (20523/40000)⟩, ⟨234, true, (212033/500000)⟩, ⟨59, true, (426151/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨179, true, (121999/1000000)⟩, ⟨13, true, (111957/250000)⟩, ⟨589, true, (414017/1000000)⟩, ⟨148, true, (256857/500000)⟩, ⟨259, true, (257453/500000)⟩, ⟨239, true, (20523/40000)⟩, ⟨234, true, (212033/500000)⟩, ⟨59, true, (426151/1000000)⟩, ⟨178, true, (32391/250000)⟩, ⟨278, true, (207099/1000000)⟩, ⟨569, true, (57381/250000)⟩, ⟨469, true, (133691/500000)⟩, ⟨257, true, (3509/20000)⟩, ⟨69, true, (103627/1000000)⟩, ⟨256, true, (96191/500000)⟩, ⟨479, true, (205269/1000000)⟩, ⟨147, true, (61959/250000)⟩, ⟨156, true, (218947/1000000)⟩, ⟨146, true, (229607/1000000)⟩, ⟨36, true, (5457/25000)⟩, ⟨379, true, (10577/62500)⟩, ⟨369, true, (37837/200000)⟩, ⟨236, true, (23089/100000)⟩, ⟨347, true, (112983/1000000)⟩, ⟨138, true, (41067/250000)⟩, ⟨356, true, (450383/1000000)⟩, ⟨279, true, (211597/500000)⟩, ⟨137, true, (30677/125000)⟩, ⟨237, true, (218083/1000000)⟩, ⟨478, true, (68157/500000)⟩, ⟨27, true, (122163/1000000)⟩, ⟨126, true, (55831/500000)⟩, ⟨16, true, (135881/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 31, 32, 39, 40, 41, 43, 44, 47, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [52, 17, 32, 75, 82, 72, 71], ⟨246, true, (267789/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [51, 11, 14, 76, 31, 13, 27], ⟨267, true, (43237/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [51, 25, 72, 30, 83, 79, 78], ⟨57, true, (275049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [52, 26, 73, 31, 17, 28, 37], ⟨567, true, (94329/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 65, 35, 26, 30, 24, 4], ⟨679, true, (10777/62500)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 26, 73, 27, 85, 6, 79], ⟨16, true, (17103/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [50, 24, 37, 5, 79, 70, 30], ⟨368, true, (57387/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [50, 36, 16, 77, 11, 64, 9], ⟨579, true, (1803/8000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (1803/8000)⟩, ⟨368, true, (57387/500000)⟩, ⟨16, true, (17103/125000)⟩, ⟨679, true, (10777/62500)⟩, ⟨567, true, (94329/500000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨267, true, (43237/250000)⟩, ⟨246, true, (267789/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [50, 19, 76, 7, 79, 77], ⟨126, true, (27919/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [49, 25, 36, 32, 92, 91, 89], ⟨27, true, (122823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 25, 30, 33, 71, 28, 65], ⟨167, true, (3047/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 67, 38, 73, 75, 69, 14], ⟨478, true, (137639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [49, 66, 27, 0, 18, 85, 17], ⟨237, true, (224351/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [50, 67, 28, 1, 79, 37, 48], ⟨137, true, (61951/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [51, 68, 29, 2, 79, 7, 35], ⟨367, true, (172429/1000000)⟩⟩, ⟨.polynomial 53, [34, 9, 76], ⟨13, true, (56013/125000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (56013/125000)⟩, ⟨367, true, (172429/1000000)⟩, ⟨137, true, (61951/250000)⟩, ⟨237, true, (224351/1000000)⟩, ⟨478, true, (137639/1000000)⟩, ⟨167, true, (3047/25000)⟩, ⟨27, true, (122823/1000000)⟩, ⟨126, true, (27919/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 1, [3, 86, 39], ⟨234, true, (215167/500000)⟩⟩, ⟨.polynomial 2, [39, 8, 78], ⟨123, true, (217783/500000)⟩⟩, ⟨.polynomial 54, [17, 86, 29], ⟨249, true, (628171/1000000)⟩⟩, ⟨.polynomial 55, [10, 17, 8], ⟨127, true, (50813/125000)⟩⟩, ⟨.polynomial 56, [18, 88, 15], ⟨279, true, (21919/50000)⟩⟩, ⟨.polynomial 57, [83, 6, 17], ⟨356, true, (454087/1000000)⟩⟩, ⟨.polynomial 58, [84, 42, 14], ⟨359, true, (487607/1000000)⟩⟩, ⟨.polynomial 59, [39, 11, 31], ⟨148, true, (515039/1000000)⟩⟩]
def state23 : List Endpoint := [⟨148, true, (515039/1000000)⟩, ⟨359, true, (487607/1000000)⟩, ⟨356, true, (454087/1000000)⟩, ⟨279, true, (21919/50000)⟩, ⟨127, true, (50813/125000)⟩, ⟨249, true, (628171/1000000)⟩, ⟨123, true, (217783/500000)⟩, ⟨234, true, (215167/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨148, true, (515039/1000000)⟩, ⟨359, true, (487607/1000000)⟩, ⟨356, true, (454087/1000000)⟩, ⟨279, true, (21919/50000)⟩, ⟨127, true, (50813/125000)⟩, ⟨249, true, (628171/1000000)⟩, ⟨123, true, (217783/500000)⟩, ⟨234, true, (215167/500000)⟩, ⟨13, true, (56013/125000)⟩, ⟨137, true, (61951/250000)⟩, ⟨237, true, (224351/1000000)⟩, ⟨478, true, (137639/1000000)⟩, ⟨27, true, (122823/1000000)⟩, ⟨126, true, (27919/250000)⟩, ⟨579, true, (1803/8000)⟩, ⟨16, true, (17103/125000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨246, true, (267789/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨259, true, (257453/500000)⟩, ⟨239, true, (20523/40000)⟩, ⟨59, true, (426151/1000000)⟩, ⟨379, true, (10577/62500)⟩, ⟨369, true, (37837/200000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 21, 23, 24, 28, 29, 31, 44, 45, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 7, [6, 55, 64, 57, 40], ⟨138, true, (165497/1000000)⟩⟩, ⟨.polynomial 60, [65, 23, 21, 52, 38], ⟨389, true, (9509/62500)⟩⟩, ⟨.polynomial 61, [60, 11, 59, 55, 31], ⟨347, true, (2833/25000)⟩⟩, ⟨.polynomial 18, [26, 74, 62, 70, 23, 69, 44], ⟨236, true, (233609/1000000)⟩⟩, ⟨.polynomial 20, [56, 25, 50, 71, 30, 70, 47], ⟨369, true, (190297/1000000)⟩⟩, ⟨.polynomial 63, [56, 26, 50, 72, 3, 21, 47], ⟨379, true, (85681/500000)⟩⟩, ⟨.polynomial 24, [73, 65, 8, 74, 72, 26, 38], ⟨36, true, (220307/1000000)⟩⟩, ⟨.polynomial 72, [64, 66, 59, 12, 63, 67, 43], ⟨146, true, (46001/200000)⟩⟩]
def state24 : List Endpoint := [⟨146, true, (46001/200000)⟩, ⟨36, true, (220307/1000000)⟩, ⟨379, true, (85681/500000)⟩, ⟨369, true, (190297/1000000)⟩, ⟨236, true, (233609/1000000)⟩, ⟨347, true, (2833/25000)⟩, ⟨389, true, (9509/62500)⟩, ⟨138, true, (165497/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 64, [62, 67, 60, 27, 10, 68, 44], ⟨156, true, (220533/1000000)⟩⟩, ⟨.polynomial 27, [71, 62, 13, 67, 70, 63, 48], ⟨147, true, (124599/500000)⟩⟩, ⟨.polynomial 28, [71, 11, 13, 68, 15, 63, 49], ⟨479, true, (209711/1000000)⟩⟩, ⟨.polynomial 30, [82, 63, 77, 17, 80, 65, 55], ⟨256, true, (193611/1000000)⟩⟩, ⟨.polynomial 65, [81, 38, 71, 20, 80, 64, 50], ⟨69, true, (13077/125000)⟩⟩, ⟨.polynomial 31, [76, 22, 63, 19, 74, 67, 44], ⟨257, true, (176879/1000000)⟩⟩, ⟨.polynomial 32, [31, 40, 73, 71, 19, 66, 52], ⟨469, true, (66967/250000)⟩⟩, ⟨.polynomial 33, [3, 41, 74, 69, 34, 67, 53], ⟨569, true, (57767/250000)⟩⟩]
def state25 : List Endpoint := [⟨569, true, (57767/250000)⟩, ⟨469, true, (66967/250000)⟩, ⟨257, true, (176879/1000000)⟩, ⟨69, true, (13077/125000)⟩, ⟨256, true, (193611/1000000)⟩, ⟨479, true, (209711/1000000)⟩, ⟨147, true, (124599/500000)⟩, ⟨156, true, (220533/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [16, 69, 15, 66, 71, 63, 47], ⟨578, true, (102813/1000000)⟩⟩, ⟨.polynomial 73, [24, 62, 22, 68, 37, 28, 47], ⟨278, true, (52799/250000)⟩⟩, ⟨.polynomial 67, [75, 63, 42, 69, 44, 29, 48], ⟨178, true, (12987/100000)⟩⟩, ⟨.polynomial 68, [85, 34, 10], ⟨15, true, (450357/1000000)⟩⟩, ⟨.polynomial 44, [86, 7, 4], ⟨59, true, (107171/250000)⟩⟩, ⟨.polynomial 45, [31, 82, 18], ⟨234, true, (430671/1000000)⟩⟩, ⟨.polynomial 46, [18, 81, 17], ⟨239, true, (258453/500000)⟩⟩, ⟨.polynomial 48, [11, 82, 7], ⟨259, true, (517679/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (517679/1000000)⟩, ⟨239, true, (258453/500000)⟩, ⟨234, true, (430671/1000000)⟩, ⟨59, true, (107171/250000)⟩, ⟨15, true, (450357/1000000)⟩, ⟨178, true, (12987/100000)⟩, ⟨278, true, (52799/250000)⟩, ⟨578, true, (102813/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [14, 35, 5], ⟨148, true, (516707/1000000)⟩⟩, ⟨.polynomial 51, [8, 39, 70], ⟨589, true, (105297/250000)⟩⟩, ⟨.polynomial 70, [6], ⟨13, true, (450357/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [70, 18, 42, 93, 99, 90, 89], ⟨246, true, (16739/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [69, 12, 15, 94, 40, 14, 31], ⟨267, true, (175857/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 26, 90, 39, 17, 31, 54], ⟨567, true, (9471/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 82, 43, 26, 33, 24, 48], ⟨679, true, (174933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 26, 90, 27, 101, 4, 96], ⟨16, true, (8571/62500)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (8571/62500)⟩, ⟨679, true, (174933/1000000)⟩, ⟨567, true, (9471/50000)⟩, ⟨267, true, (175857/1000000)⟩, ⟨246, true, (16739/62500)⟩, ⟨13, true, (450357/1000000)⟩, ⟨589, true, (105297/250000)⟩, ⟨148, true, (516707/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 24, 45, 4, 96, 87, 31], ⟨368, true, (7197/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [67, 44, 15, 94, 9, 81, 7], ⟨579, true, (227811/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [67, 19, 93, 6, 96, 94], ⟨126, true, (349/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [66, 25, 44, 32, 108, 107, 105], ⟨27, true, (123113/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [66, 25, 30, 33, 88, 28, 82], ⟨167, true, (15291/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 84, 46, 90, 92, 86, 12], ⟨478, true, (137957/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [66, 83, 27, 0, 16, 102, 15], ⟨237, true, (226243/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [67, 84, 28, 1, 96, 38, 65], ⟨137, true, (124311/500000)⟩⟩]
def state28 : List Endpoint := [⟨137, true, (124311/500000)⟩, ⟨237, true, (226243/1000000)⟩, ⟨478, true, (137957/1000000)⟩, ⟨167, true, (15291/125000)⟩, ⟨27, true, (123113/1000000)⟩, ⟨126, true, (349/3125)⟩, ⟨579, true, (227811/1000000)⟩, ⟨368, true, (7197/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨137, true, (124311/500000)⟩, ⟨237, true, (226243/1000000)⟩, ⟨478, true, (137957/1000000)⟩, ⟨167, true, (15291/125000)⟩, ⟨27, true, (123113/1000000)⟩, ⟨126, true, (349/3125)⟩, ⟨579, true, (227811/1000000)⟩, ⟨368, true, (7197/62500)⟩, ⟨16, true, (8571/62500)⟩, ⟨679, true, (174933/1000000)⟩, ⟨567, true, (9471/50000)⟩, ⟨267, true, (175857/1000000)⟩, ⟨246, true, (16739/62500)⟩, ⟨259, true, (517679/1000000)⟩, ⟨239, true, (258453/500000)⟩, ⟨59, true, (107171/250000)⟩, ⟨178, true, (12987/100000)⟩, ⟨578, true, (102813/1000000)⟩, ⟨469, true, (66967/250000)⟩, ⟨147, true, (124599/500000)⟩, ⟨36, true, (220307/1000000)⟩, ⟨379, true, (85681/500000)⟩, ⟨369, true, (190297/1000000)⟩, ⟨236, true, (233609/1000000)⟩, ⟨347, true, (2833/25000)⟩, ⟨356, true, (454087/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 23, 25, 30, 33, 34, 35, 36, 37, 42, 56, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [31, 49, 6, 17, 25, 7, 22], ⟨367, true, (173331/1000000)⟩⟩, ⟨.polynomial 53, [21, 9, 57], ⟨13, true, (450443/1000000)⟩⟩, ⟨.polynomial 1, [3, 67, 26], ⟨234, true, (432563/1000000)⟩⟩, ⟨.polynomial 2, [26, 8, 59], ⟨123, true, (438289/1000000)⟩⟩, ⟨.polynomial 54, [16, 67, 22], ⟨249, true, (157173/250000)⟩⟩, ⟨.polynomial 55, [10, 16, 8], ⟨127, true, (81973/200000)⟩⟩, ⟨.polynomial 56, [17, 69, 15], ⟨279, true, (44379/100000)⟩⟩, ⟨.polynomial 57, [64, 6, 17], ⟨356, true, (455751/1000000)⟩⟩]
def state29 : List Endpoint := [⟨356, true, (455751/1000000)⟩, ⟨279, true, (44379/100000)⟩, ⟨127, true, (81973/200000)⟩, ⟨249, true, (157173/250000)⟩, ⟨123, true, (438289/1000000)⟩, ⟨234, true, (432563/1000000)⟩, ⟨13, true, (450443/1000000)⟩, ⟨367, true, (173331/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 58, [65, 29, 14], ⟨359, true, (492173/1000000)⟩⟩, ⟨.polynomial 59, [28, 11, 25], ⟨148, true, (20681/40000)⟩⟩, ⟨.polynomial 7, [6, 69, 78, 71, 54], ⟨138, true, (165881/1000000)⟩⟩, ⟨.polynomial 60, [79, 32, 25, 66, 52], ⟨389, true, (153473/1000000)⟩⟩, ⟨.polynomial 61, [74, 12, 73, 69, 45], ⟨347, true, (22687/200000)⟩⟩, ⟨.polynomial 18, [35, 88, 76, 84, 27, 83, 58], ⟨236, true, (46897/200000)⟩⟩, ⟨.polynomial 20, [70, 29, 64, 85, 44, 84, 61], ⟨369, true, (95327/500000)⟩⟩, ⟨.polynomial 63, [70, 30, 64, 86, 3, 41, 61], ⟨379, true, (10753/62500)⟩⟩]
def state30 : List Endpoint := [⟨379, true, (10753/62500)⟩, ⟨369, true, (95327/500000)⟩, ⟨236, true, (46897/200000)⟩, ⟨347, true, (22687/200000)⟩, ⟨389, true, (153473/1000000)⟩, ⟨138, true, (165881/1000000)⟩, ⟨148, true, (20681/40000)⟩, ⟨359, true, (492173/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [87, 79, 8, 88, 86, 30, 52], ⟨36, true, (221021/1000000)⟩⟩, ⟨.polynomial 72, [78, 80, 73, 12, 77, 81, 57], ⟨146, true, (23007/100000)⟩⟩, ⟨.polynomial 64, [76, 81, 74, 31, 10, 82, 58], ⟨156, true, (55279/250000)⟩⟩, ⟨.polynomial 27, [85, 76, 13, 81, 84, 77, 62], ⟨147, true, (999/4000)⟩⟩, ⟨.polynomial 28, [85, 11, 13, 82, 15, 77, 63], ⟨479, true, (105613/500000)⟩⟩, ⟨.polynomial 30, [96, 77, 91, 17, 94, 79, 69], ⟨256, true, (96997/500000)⟩⟩, ⟨.polynomial 65, [95, 52, 85, 20, 94, 78, 64], ⟨69, true, (20989/200000)⟩⟩, ⟨.polynomial 31, [90, 23, 77, 19, 88, 81, 58], ⟨257, true, (8867/50000)⟩⟩]
def state31 : List Endpoint := [⟨257, true, (8867/50000)⟩, ⟨69, true, (20989/200000)⟩, ⟨256, true, (96997/500000)⟩, ⟨479, true, (105613/500000)⟩, ⟨147, true, (999/4000)⟩, ⟨156, true, (55279/250000)⟩, ⟨146, true, (23007/100000)⟩, ⟨36, true, (221021/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [36, 54, 87, 85, 19, 80, 66], ⟨469, true, (267951/1000000)⟩⟩, ⟨.polynomial 33, [3, 55, 88, 83, 38, 81, 67], ⟨569, true, (231567/1000000)⟩⟩, ⟨.polynomial 66, [16, 83, 15, 80, 85, 77, 61], ⟨578, true, (12883/125000)⟩⟩, ⟨.polynomial 73, [24, 76, 22, 82, 41, 29, 61], ⟨278, true, (212379/1000000)⟩⟩, ⟨.polynomial 67, [89, 77, 56, 83, 58, 30, 62], ⟨178, true, (16243/125000)⟩⟩, ⟨.polynomial 68, [99, 37, 10], ⟨15, true, (112813/250000)⟩⟩, ⟨.polynomial 44, [100, 7, 4], ⟨59, true, (53689/125000)⟩⟩, ⟨.polynomial 45, [32, 96, 18], ⟨234, true, (216339/500000)⟩⟩]
def state32 : List Endpoint := [⟨234, true, (216339/500000)⟩, ⟨59, true, (53689/125000)⟩, ⟨15, true, (112813/250000)⟩, ⟨178, true, (16243/125000)⟩, ⟨278, true, (212379/1000000)⟩, ⟨578, true, (12883/125000)⟩, ⟨569, true, (231567/1000000)⟩, ⟨469, true, (267951/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 46, [18, 95, 17], ⟨239, true, (518139/1000000)⟩⟩, ⟨.polynomial 48, [11, 96, 7], ⟨259, true, (518561/1000000)⟩⟩, ⟨.polynomial 50, [14, 36, 5], ⟨148, true, (517651/1000000)⟩⟩, ⟨.polynomial 51, [8, 41, 84], ⟨589, true, (3391/8000)⟩⟩, ⟨.polynomial 70, [6], ⟨13, true, (112813/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [84, 18, 45, 107, 113, 104, 103], ⟨246, true, (267837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [83, 12, 15, 108, 42, 14, 31], ⟨267, true, (88461/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [83, 26, 104, 40, 17, 31, 68], ⟨567, true, (189731/1000000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (189731/1000000)⟩, ⟨267, true, (88461/500000)⟩, ⟨246, true, (267837/1000000)⟩, ⟨13, true, (112813/250000)⟩, ⟨589, true, (3391/8000)⟩, ⟨148, true, (517651/1000000)⟩, ⟨259, true, (518561/1000000)⟩, ⟨239, true, (518139/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨567, true, (189731/1000000)⟩, ⟨267, true, (88461/500000)⟩, ⟨246, true, (267837/1000000)⟩, ⟨13, true, (112813/250000)⟩, ⟨589, true, (3391/8000)⟩, ⟨148, true, (517651/1000000)⟩, ⟨259, true, (518561/1000000)⟩, ⟨239, true, (518139/1000000)⟩, ⟨234, true, (216339/500000)⟩, ⟨59, true, (53689/125000)⟩, ⟨178, true, (16243/125000)⟩, ⟨278, true, (212379/1000000)⟩, ⟨578, true, (12883/125000)⟩, ⟨469, true, (267951/1000000)⟩, ⟨479, true, (105613/500000)⟩, ⟨147, true, (999/4000)⟩, ⟨146, true, (23007/100000)⟩, ⟨36, true, (221021/1000000)⟩, ⟨379, true, (10753/62500)⟩, ⟨369, true, (95327/500000)⟩, ⟨236, true, (46897/200000)⟩, ⟨347, true, (22687/200000)⟩, ⟨138, true, (165881/1000000)⟩, ⟨356, true, (455751/1000000)⟩, ⟨279, true, (44379/100000)⟩, ⟨137, true, (124311/500000)⟩, ⟨478, true, (137957/1000000)⟩, ⟨126, true, (349/3125)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 19, 20, 22, 23, 24, 25, 26, 27, 29, 32, 33, 40, 42, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 57, 27, 20, 24, 18, 29], ⟨679, true, (43953/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 20, 65, 21, 76, 4, 71], ⟨16, true, (68623/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [42, 18, 29, 4, 71, 62, 24], ⟨368, true, (11527/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [42, 29, 14, 69, 9, 56, 7], ⟨579, true, (114289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [42, 17, 68, 6, 71, 69], ⟨126, true, (55841/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [42, 20, 30, 26, 83, 82, 80], ⟨27, true, (30803/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 20, 24, 27, 63, 22, 57], ⟨167, true, (6123/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 59, 32, 65, 67, 61, 12], ⟨478, true, (138057/1000000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (138057/1000000)⟩, ⟨167, true, (6123/50000)⟩, ⟨27, true, (30803/250000)⟩, ⟨126, true, (55841/500000)⟩, ⟨579, true, (114289/500000)⟩, ⟨368, true, (11527/100000)⟩, ⟨16, true, (68623/500000)⟩, ⟨679, true, (43953/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [42, 58, 22, 0, 16, 77, 15], ⟨237, true, (45367/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [43, 59, 23, 1, 71, 31, 41], ⟨137, true, (248877/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 60, 6, 22, 33, 7, 29], ⟨367, true, (86863/500000)⟩⟩, ⟨.polynomial 53, [28, 9, 68], ⟨13, true, (451267/1000000)⟩⟩, ⟨.polynomial 1, [3, 78, 33], ⟨234, true, (43327/100000)⟩⟩, ⟨.polynomial 2, [33, 8, 70], ⟨123, true, (439167/1000000)⟩⟩, ⟨.polynomial 54, [16, 78, 27], ⟨249, true, (157197/250000)⟩⟩, ⟨.polynomial 55, [10, 16, 8], ⟨127, true, (51383/125000)⟩⟩]
def state35 : List Endpoint := [⟨127, true, (51383/125000)⟩, ⟨249, true, (157197/250000)⟩, ⟨123, true, (439167/1000000)⟩, ⟨234, true, (43327/100000)⟩, ⟨13, true, (451267/1000000)⟩, ⟨367, true, (86863/500000)⟩, ⟨137, true, (248877/1000000)⟩, ⟨237, true, (45367/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [17, 80, 15], ⟨279, true, (222867/500000)⟩⟩, ⟨.polynomial 57, [75, 6, 17], ⟨356, true, (456457/1000000)⟩⟩, ⟨.polynomial 58, [76, 36, 14], ⟨359, true, (246813/500000)⟩⟩, ⟨.polynomial 59, [34, 11, 29], ⟨148, true, (517751/1000000)⟩⟩, ⟨.polynomial 7, [6, 80, 89, 82, 65], ⟨138, true, (33201/200000)⟩⟩, ⟨.polynomial 60, [90, 39, 28, 77, 63], ⟨389, true, (153901/1000000)⟩⟩, ⟨.polynomial 61, [85, 12, 84, 80, 57], ⟨347, true, (113471/1000000)⟩⟩, ⟨.polynomial 18, [42, 99, 87, 95, 30, 94, 69], ⟨236, true, (234767/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (234767/1000000)⟩, ⟨347, true, (113471/1000000)⟩, ⟨389, true, (153901/1000000)⟩, ⟨138, true, (33201/200000)⟩, ⟨148, true, (517751/1000000)⟩, ⟨359, true, (246813/500000)⟩, ⟨356, true, (456457/1000000)⟩, ⟨279, true, (222867/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 20, [81, 33, 75, 96, 56, 95, 72], ⟨369, true, (190771/1000000)⟩⟩, ⟨.polynomial 63, [81, 34, 75, 97, 3, 53, 72], ⟨379, true, (17227/100000)⟩⟩, ⟨.polynomial 72, [88, 90, 83, 11, 87, 91, 67], ⟨146, true, (115041/500000)⟩⟩, ⟨.polynomial 64, [86, 91, 84, 33, 9, 92, 68], ⟨156, true, (221327/1000000)⟩⟩, ⟨.polynomial 27, [95, 86, 12, 91, 94, 87, 72], ⟨147, true, (124973/500000)⟩⟩, ⟨.polynomial 28, [95, 10, 12, 92, 14, 87, 73], ⟨479, true, (26467/125000)⟩⟩, ⟨.polynomial 30, [106, 87, 101, 16, 104, 89, 79], ⟨256, true, (97059/500000)⟩⟩, ⟨.polynomial 65, [105, 63, 95, 19, 104, 88, 74], ⟨69, true, (105061/1000000)⟩⟩]
def state37 : List Endpoint := [⟨69, true, (105061/1000000)⟩, ⟨256, true, (97059/500000)⟩, ⟨479, true, (26467/125000)⟩, ⟨147, true, (124973/500000)⟩, ⟨156, true, (221327/1000000)⟩, ⟨146, true, (115041/500000)⟩, ⟨379, true, (17227/100000)⟩, ⟨369, true, (190771/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨69, true, (105061/1000000)⟩, ⟨256, true, (97059/500000)⟩, ⟨479, true, (26467/125000)⟩, ⟨147, true, (124973/500000)⟩, ⟨156, true, (221327/1000000)⟩, ⟨146, true, (115041/500000)⟩, ⟨379, true, (17227/100000)⟩, ⟨369, true, (190771/1000000)⟩, ⟨236, true, (234767/1000000)⟩, ⟨347, true, (113471/1000000)⟩, ⟨138, true, (33201/200000)⟩, ⟨148, true, (517751/1000000)⟩, ⟨356, true, (456457/1000000)⟩, ⟨279, true, (222867/500000)⟩, ⟨249, true, (157197/250000)⟩, ⟨123, true, (439167/1000000)⟩, ⟨234, true, (43327/100000)⟩, ⟨137, true, (248877/1000000)⟩, ⟨237, true, (45367/200000)⟩, ⟨478, true, (138057/1000000)⟩, ⟨27, true, (30803/250000)⟩, ⟨126, true, (55841/500000)⟩, ⟨579, true, (114289/500000)⟩, ⟨16, true, (68623/500000)⟩, ⟨246, true, (267837/1000000)⟩, ⟨259, true, (518561/1000000)⟩, ⟨239, true, (518139/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 22, 23, 24, 26, 27, 28, 30, 34, 38, 39, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [66, 17, 53, 15, 64, 57, 36], ⟨257, true, (177487/1000000)⟩⟩, ⟨.polynomial 32, [25, 32, 63, 61, 15, 56, 42], ⟨469, true, (4187/15625)⟩⟩, ⟨.polynomial 33, [3, 33, 64, 59, 27, 57, 43], ⟨569, true, (115863/500000)⟩⟩, ⟨.polynomial 66, [14, 59, 13, 56, 61, 53, 39], ⟨578, true, (51577/500000)⟩⟩, ⟨.polynomial 73, [20, 52, 18, 58, 30, 23, 39], ⟨278, true, (851/4000)⟩⟩, ⟨.polynomial 67, [65, 53, 34, 59, 36, 24, 40], ⟨178, true, (129967/1000000)⟩⟩, ⟨.polynomial 68, [75, 29, 10], ⟨15, true, (451573/1000000)⟩⟩, ⟨.polynomial 44, [76, 7, 4], ⟨59, true, (429787/1000000)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (429787/1000000)⟩, ⟨15, true, (451573/1000000)⟩, ⟨178, true, (129967/1000000)⟩, ⟨278, true, (851/4000)⟩, ⟨578, true, (51577/500000)⟩, ⟨569, true, (115863/500000)⟩, ⟨469, true, (4187/15625)⟩, ⟨257, true, (177487/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 45, [26, 72, 17], ⟨234, true, (216653/500000)⟩⟩, ⟨.polynomial 74, [17, 30, 64], ⟨123, true, (439449/1000000)⟩⟩, ⟨.polynomial 46, [18, 72, 17], ⟨239, true, (259269/500000)⟩⟩, ⟨.polynomial 48, [12, 73, 8], ⟨259, true, (129711/250000)⟩⟩, ⟨.polynomial 50, [15, 31, 6], ⟨148, true, (51797/100000)⟩⟩, ⟨.polynomial 51, [9, 35, 61], ⟨589, true, (106183/250000)⟩⟩, ⟨.polynomial 70, [7], ⟨13, true, (451573/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [61, 19, 38, 84, 90, 81, 80], ⟨246, true, (133921/500000)⟩⟩]
def state39 : List Endpoint := [⟨246, true, (133921/500000)⟩, ⟨13, true, (451573/1000000)⟩, ⟨589, true, (106183/250000)⟩, ⟨148, true, (51797/100000)⟩, ⟨259, true, (129711/250000)⟩, ⟨239, true, (259269/500000)⟩, ⟨123, true, (439449/1000000)⟩, ⟨234, true, (216653/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [60, 13, 16, 85, 36, 15, 29], ⟨267, true, (88649/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 26, 81, 35, 18, 29, 47], ⟨567, true, (37971/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 73, 39, 26, 31, 24, 46], ⟨679, true, (176123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 26, 81, 27, 92, 4, 87], ⟨16, true, (68643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [58, 25, 41, 4, 87, 78, 30], ⟨368, true, (115309/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [58, 40, 16, 85, 9, 72, 7], ⟨579, true, (228823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 25, 39, 31, 98, 97, 95], ⟨27, true, (123243/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [58, 25, 29, 32, 78, 28, 72], ⟨167, true, (49/400)⟩⟩]
def state40 : List Endpoint := [⟨167, true, (49/400)⟩, ⟨27, true, (123243/1000000)⟩, ⟨579, true, (228823/1000000)⟩, ⟨368, true, (115309/1000000)⟩, ⟨16, true, (68643/500000)⟩, ⟨679, true, (176123/1000000)⟩, ⟨567, true, (37971/200000)⟩, ⟨267, true, (88649/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 74, 41, 80, 82, 76, 11], ⟨478, true, (138091/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [58, 73, 27, 0, 16, 92, 14], ⟨237, true, (14189/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [59, 74, 28, 1, 86, 36, 57], ⟨137, true, (778/3125)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 75, 5, 23, 39, 6, 34], ⟨367, true, (173879/1000000)⟩⟩, ⟨.polynomial 1, [2, 92, 37], ⟨234, true, (86699/200000)⟩⟩, ⟨.polynomial 54, [13, 91, 27], ⟨249, true, (62881/100000)⟩⟩, ⟨.polynomial 55, [51, 13, 6], ⟨127, true, (10287/25000)⟩⟩, ⟨.polynomial 56, [14, 93, 12], ⟨279, true, (446421/1000000)⟩⟩]
def state41 : List Endpoint := [⟨279, true, (446421/1000000)⟩, ⟨127, true, (10287/25000)⟩, ⟨249, true, (62881/100000)⟩, ⟨234, true, (86699/200000)⟩, ⟨367, true, (173879/1000000)⟩, ⟨137, true, (778/3125)⟩, ⟨237, true, (14189/62500)⟩, ⟨478, true, (138091/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨279, true, (446421/1000000)⟩, ⟨127, true, (10287/25000)⟩, ⟨249, true, (62881/100000)⟩, ⟨234, true, (86699/200000)⟩, ⟨367, true, (173879/1000000)⟩, ⟨137, true, (778/3125)⟩, ⟨237, true, (14189/62500)⟩, ⟨478, true, (138091/1000000)⟩, ⟨27, true, (123243/1000000)⟩, ⟨579, true, (228823/1000000)⟩, ⟨16, true, (68643/500000)⟩, ⟨567, true, (37971/200000)⟩, ⟨246, true, (133921/500000)⟩, ⟨13, true, (451573/1000000)⟩, ⟨259, true, (129711/250000)⟩, ⟨239, true, (259269/500000)⟩, ⟨123, true, (439449/1000000)⟩, ⟨59, true, (429787/1000000)⟩, ⟨178, true, (129967/1000000)⟩, ⟨147, true, (124973/500000)⟩, ⟨379, true, (17227/100000)⟩, ⟨369, true, (190771/1000000)⟩, ⟨126, true, (55841/500000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 17, 20, 21, 22, 24, 26, 35, 38, 39, 53, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [52, 4, 11], ⟨356, true, (228367/500000)⟩⟩, ⟨.polynomial 58, [53, 21, 10], ⟨359, true, (494093/1000000)⟩⟩, ⟨.polynomial 59, [21, 9, 20], ⟨148, true, (129501/250000)⟩⟩, ⟨.polynomial 7, [19, 57, 66, 59, 42], ⟨138, true, (41511/250000)⟩⟩, ⟨.polynomial 60, [67, 24, 19, 54, 40], ⟨389, true, (154039/1000000)⟩⟩, ⟨.polynomial 61, [62, 10, 61, 57, 35], ⟨347, true, (56741/500000)⟩⟩, ⟨.polynomial 18, [27, 76, 64, 72, 21, 71, 46], ⟨236, true, (117429/500000)⟩⟩, ⟨.polynomial 20, [58, 24, 52, 73, 34, 72, 49], ⟨369, true, (190809/1000000)⟩⟩]
def state42 : List Endpoint := [⟨369, true, (190809/1000000)⟩, ⟨236, true, (117429/500000)⟩, ⟨347, true, (56741/500000)⟩, ⟨389, true, (154039/1000000)⟩, ⟨138, true, (41511/250000)⟩, ⟨148, true, (129501/250000)⟩, ⟨359, true, (494093/1000000)⟩, ⟨356, true, (228367/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [58, 25, 52, 74, 3, 31, 49], ⟨379, true, (86171/500000)⟩⟩, ⟨.polynomial 72, [65, 67, 60, 11, 64, 68, 44], ⟨146, true, (57521/250000)⟩⟩, ⟨.polynomial 64, [63, 68, 61, 24, 9, 69, 45], ⟨156, true, (110701/500000)⟩⟩, ⟨.polynomial 27, [72, 63, 12, 68, 71, 64, 49], ⟨147, true, (125007/500000)⟩⟩, ⟨.polynomial 28, [72, 10, 12, 69, 14, 64, 50], ⟨479, true, (211909/1000000)⟩⟩, ⟨.polynomial 30, [83, 64, 78, 29, 81, 66, 56], ⟨256, true, (97079/500000)⟩⟩, ⟨.polynomial 65, [82, 41, 72, 27, 81, 65, 51], ⟨69, true, (6569/62500)⟩⟩, ⟨.polynomial 31, [77, 20, 64, 31, 75, 68, 47], ⟨257, true, (35507/200000)⟩⟩]
def state43 : List Endpoint := [⟨257, true, (35507/200000)⟩, ⟨69, true, (6569/62500)⟩, ⟨256, true, (97079/500000)⟩, ⟨479, true, (211909/1000000)⟩, ⟨147, true, (125007/500000)⟩, ⟨156, true, (110701/500000)⟩, ⟨146, true, (57521/250000)⟩, ⟨379, true, (86171/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [28, 43, 74, 72, 18, 67, 53], ⟨469, true, (267973/1000000)⟩⟩, ⟨.polynomial 33, [3, 44, 75, 70, 31, 68, 54], ⟨569, true, (231777/1000000)⟩⟩, ⟨.polynomial 66, [15, 70, 14, 67, 72, 64, 50], ⟨578, true, (20637/200000)⟩⟩, ⟨.polynomial 73, [22, 63, 21, 69, 34, 26, 50], ⟨278, true, (21287/100000)⟩⟩, ⟨.polynomial 67, [76, 64, 45, 70, 47, 27, 51], ⟨178, true, (5199/40000)⟩⟩, ⟨.polynomial 68, [86, 31, 10], ⟨15, true, (56461/125000)⟩⟩, ⟨.polynomial 44, [87, 7, 4], ⟨59, true, (429881/1000000)⟩⟩, ⟨.polynomial 45, [29, 83, 17], ⟨234, true, (216753/500000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (216753/500000)⟩, ⟨59, true, (429881/1000000)⟩, ⟨15, true, (56461/125000)⟩, ⟨178, true, (5199/40000)⟩, ⟨278, true, (21287/100000)⟩, ⟨578, true, (20637/200000)⟩, ⟨569, true, (231777/1000000)⟩, ⟨469, true, (267973/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [17, 46, 75], ⟨123, true, (21977/50000)⟩⟩, ⟨.polynomial 46, [18, 83, 17], ⟨239, true, (518667/1000000)⟩⟩, ⟨.polynomial 48, [12, 84, 8], ⟨259, true, (103787/200000)⟩⟩, ⟨.polynomial 50, [15, 34, 6], ⟨148, true, (1619/3125)⟩⟩, ⟨.polynomial 51, [9, 37, 72], ⟨589, true, (26563/62500)⟩⟩, ⟨.polynomial 70, [7], ⟨13, true, (56461/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 19, 40, 95, 101, 92, 91], ⟨246, true, (267843/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [71, 13, 16, 96, 39, 15, 31], ⟨267, true, (44357/250000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (44357/250000)⟩, ⟨246, true, (267843/1000000)⟩, ⟨13, true, (56461/125000)⟩, ⟨589, true, (26563/62500)⟩, ⟨148, true, (1619/3125)⟩, ⟨259, true, (103787/200000)⟩, ⟨239, true, (518667/1000000)⟩, ⟨123, true, (21977/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [71, 26, 92, 38, 18, 31, 58], ⟨567, true, (94951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [70, 84, 55, 26, 33, 24, 57], ⟨679, true, (22029/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [69, 26, 92, 27, 103, 4, 98], ⟨16, true, (1373/10000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [69, 25, 57, 4, 98, 89, 31], ⟨368, true, (115321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [69, 43, 16, 96, 9, 83, 7], ⟨579, true, (114451/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [69, 25, 42, 31, 109, 108, 106], ⟨27, true, (123253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [69, 25, 29, 32, 89, 28, 83], ⟨167, true, (122513/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 85, 44, 91, 93, 87, 11], ⟨478, true, (69051/500000)⟩⟩]
def state46 : List Endpoint := [⟨478, true, (69051/500000)⟩, ⟨167, true, (122513/1000000)⟩, ⟨27, true, (123253/1000000)⟩, ⟨579, true, (114451/500000)⟩, ⟨368, true, (115321/1000000)⟩, ⟨16, true, (1373/10000)⟩, ⟨679, true, (22029/125000)⟩, ⟨567, true, (94951/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨478, true, (69051/500000)⟩, ⟨167, true, (122513/1000000)⟩, ⟨27, true, (123253/1000000)⟩, ⟨579, true, (114451/500000)⟩, ⟨368, true, (115321/1000000)⟩, ⟨16, true, (1373/10000)⟩, ⟨679, true, (22029/125000)⟩, ⟨567, true, (94951/500000)⟩, ⟨267, true, (44357/250000)⟩, ⟨246, true, (267843/1000000)⟩, ⟨13, true, (56461/125000)⟩, ⟨259, true, (103787/200000)⟩, ⟨239, true, (518667/1000000)⟩, ⟨123, true, (21977/50000)⟩, ⟨234, true, (216753/500000)⟩, ⟨59, true, (429881/1000000)⟩, ⟨178, true, (5199/40000)⟩, ⟨578, true, (20637/200000)⟩, ⟨469, true, (267973/1000000)⟩, ⟨479, true, (211909/1000000)⟩, ⟨147, true, (125007/500000)⟩, ⟨379, true, (86171/500000)⟩, ⟨369, true, (190809/1000000)⟩, ⟨347, true, (56741/500000)⟩, ⟨138, true, (41511/250000)⟩, ⟨356, true, (228367/500000)⟩, ⟨126, true, (55841/500000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 21, 23, 27, 28, 31, 32, 34, 36, 39, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [32, 46, 19, 0, 14, 65, 12], ⟨237, true, (45417/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [33, 47, 20, 1, 59, 25, 31], ⟨137, true, (124493/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [33, 48, 5, 19, 27, 6, 24], ⟨367, true, (34787/200000)⟩⟩, ⟨.polynomial 1, [2, 65, 26], ⟨234, true, (433567/1000000)⟩⟩, ⟨.polynomial 54, [13, 64, 22], ⟨249, true, (39301/62500)⟩⟩, ⟨.polynomial 55, [31, 13, 6], ⟨127, true, (411623/1000000)⟩⟩, ⟨.polynomial 56, [14, 66, 12], ⟨279, true, (22333/50000)⟩⟩, ⟨.polynomial 57, [61, 4, 14], ⟨356, true, (456837/1000000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (456837/1000000)⟩, ⟨279, true, (22333/50000)⟩, ⟨127, true, (411623/1000000)⟩, ⟨249, true, (39301/62500)⟩, ⟨234, true, (433567/1000000)⟩, ⟨367, true, (34787/200000)⟩, ⟨137, true, (124493/500000)⟩, ⟨237, true, (45417/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 58, [62, 29, 11], ⟨359, true, (123561/250000)⟩⟩, ⟨.polynomial 59, [29, 9, 25], ⟨148, true, (518091/1000000)⟩⟩, ⟨.polynomial 7, [23, 66, 75, 68, 51], ⟨138, true, (166057/1000000)⟩⟩, ⟨.polynomial 60, [76, 32, 23, 63, 49], ⟨389, true, (38521/250000)⟩⟩, ⟨.polynomial 61, [71, 10, 70, 66, 45], ⟨347, true, (56743/500000)⟩⟩, ⟨.polynomial 18, [35, 84, 73, 80, 25, 79, 55], ⟨236, true, (29361/125000)⟩⟩, ⟨.polynomial 20, [67, 29, 61, 81, 44, 80, 58], ⟨369, true, (190823/1000000)⟩⟩, ⟨.polynomial 63, [67, 30, 61, 82, 3, 42, 58], ⟨379, true, (86183/500000)⟩⟩]
def state48 : List Endpoint := [⟨379, true, (86183/500000)⟩, ⟨369, true, (190823/1000000)⟩, ⟨236, true, (29361/125000)⟩, ⟨347, true, (56743/500000)⟩, ⟨389, true, (38521/250000)⟩, ⟨138, true, (166057/1000000)⟩, ⟨148, true, (518091/1000000)⟩, ⟨359, true, (123561/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 72, [74, 76, 69, 11, 73, 77, 53], ⟨146, true, (46017/200000)⟩⟩, ⟨.polynomial 64, [72, 77, 70, 28, 9, 78, 54], ⟨156, true, (55357/250000)⟩⟩, ⟨.polynomial 27, [81, 72, 12, 77, 80, 73, 58], ⟨147, true, (125019/500000)⟩⟩, ⟨.polynomial 28, [81, 10, 12, 78, 14, 73, 59], ⟨479, true, (3312/15625)⟩⟩, ⟨.polynomial 30, [91, 73, 86, 33, 89, 75, 65], ⟨256, true, (194171/1000000)⟩⟩, ⟨.polynomial 65, [90, 51, 81, 31, 89, 74, 60], ⟨69, true, (105121/1000000)⟩⟩, ⟨.polynomial 31, [86, 20, 73, 35, 84, 77, 57], ⟨257, true, (3551/20000)⟩⟩, ⟨.polynomial 32, [32, 53, 83, 81, 18, 76, 62], ⟨469, true, (133987/500000)⟩⟩]
def state49 : List Endpoint := [⟨469, true, (133987/500000)⟩, ⟨257, true, (3551/20000)⟩, ⟨69, true, (105121/1000000)⟩, ⟨256, true, (194171/1000000)⟩, ⟨479, true, (3312/15625)⟩, ⟨147, true, (125019/500000)⟩, ⟨156, true, (55357/250000)⟩, ⟨146, true, (46017/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 33, [3, 54, 84, 79, 35, 77, 63], ⟨569, true, (231793/1000000)⟩⟩, ⟨.polynomial 66, [15, 79, 14, 76, 81, 73, 60], ⟨578, true, (25799/250000)⟩⟩, ⟨.polynomial 73, [22, 72, 21, 78, 38, 26, 60], ⟨278, true, (53227/250000)⟩⟩, ⟨.polynomial 67, [85, 73, 56, 79, 57, 27, 61], ⟨178, true, (64989/500000)⟩⟩, ⟨.polynomial 68, [94, 33, 10], ⟨15, true, (28233/62500)⟩⟩, ⟨.polynomial 44, [95, 7, 4], ⟨59, true, (214957/500000)⟩⟩, ⟨.polynomial 45, [29, 92, 17], ⟨234, true, (433571/1000000)⟩⟩, ⟨.polynomial 74, [17, 57, 84], ⟨123, true, (43957/100000)⟩⟩]
def state50 : List Endpoint := [⟨123, true, (43957/100000)⟩, ⟨234, true, (433571/1000000)⟩, ⟨59, true, (214957/500000)⟩, ⟨15, true, (28233/62500)⟩, ⟨178, true, (64989/500000)⟩, ⟨278, true, (53227/250000)⟩, ⟨578, true, (25799/250000)⟩, ⟨569, true, (231793/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨123, true, (43957/100000)⟩, ⟨234, true, (433571/1000000)⟩, ⟨59, true, (214957/500000)⟩, ⟨15, true, (28233/62500)⟩, ⟨178, true, (64989/500000)⟩, ⟨278, true, (53227/250000)⟩, ⟨578, true, (25799/250000)⟩, ⟨569, true, (231793/1000000)⟩, ⟨469, true, (133987/500000)⟩, ⟨257, true, (3551/20000)⟩, ⟨69, true, (105121/1000000)⟩, ⟨256, true, (194171/1000000)⟩, ⟨479, true, (3312/15625)⟩, ⟨147, true, (125019/500000)⟩, ⟨156, true, (55357/250000)⟩, ⟨146, true, (46017/200000)⟩, ⟨379, true, (86183/500000)⟩, ⟨369, true, (190823/1000000)⟩, ⟨236, true, (29361/125000)⟩, ⟨347, true, (56743/500000)⟩, ⟨138, true, (166057/1000000)⟩, ⟨279, true, (22333/50000)⟩, ⟨137, true, (124493/500000)⟩, ⟨478, true, (69051/500000)⟩, ⟨27, true, (123253/1000000)⟩, ⟨579, true, (114451/500000)⟩, ⟨16, true, (1373/10000)⟩, ⟨126, true, (55841/500000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨139, true, (46353/250000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 30, 32, 34, 35, 37, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [18, 59, 17], ⟨239, true, (518711/1000000)⟩⟩, ⟨.polynomial 48, [12, 60, 8], ⟨259, true, (129741/250000)⟩⟩, ⟨.polynomial 50, [15, 25, 6], ⟨148, true, (259059/500000)⟩⟩, ⟨.polynomial 51, [9, 28, 49], ⟨589, true, (212549/500000)⟩⟩, ⟨.polynomial 70, [7], ⟨13, true, (28233/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [49, 19, 31, 69, 75, 67, 66], ⟨246, true, (66961/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [48, 13, 16, 70, 30, 15, 27], ⟨267, true, (2773/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 60, 34, 25, 28, 23, 36], ⟨679, true, (17627/100000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (17627/100000)⟩, ⟨267, true, (2773/15625)⟩, ⟨246, true, (66961/250000)⟩, ⟨13, true, (28233/62500)⟩, ⟨589, true, (212549/500000)⟩, ⟨148, true, (259059/500000)⟩, ⟨259, true, (129741/250000)⟩, ⟨239, true, (518711/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [44, 31, 13, 68, 6, 57, 4], ⟨579, true, (3577/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 22, 31, 28, 80, 79, 77], ⟨27, true, (123257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 22, 26, 29, 63, 25, 57], ⟨167, true, (61259/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 59, 33, 65, 67, 61, 8], ⟨478, true, (69053/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [44, 58, 24, 0, 13, 75, 11], ⟨237, true, (113553/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [45, 59, 25, 1, 70, 33, 44], ⟨137, true, (124497/500000)⟩⟩, ⟨.polynomial 54, [8, 73, 22], ⟨249, true, (314409/500000)⟩⟩, ⟨.polynomial 55, [42, 8, 4], ⟨127, true, (51459/125000)⟩⟩]
def state52 : List Endpoint := [⟨127, true, (51459/125000)⟩, ⟨249, true, (314409/500000)⟩, ⟨137, true, (124497/500000)⟩, ⟨237, true, (113553/500000)⟩, ⟨478, true, (69053/500000)⟩, ⟨167, true, (61259/500000)⟩, ⟨27, true, (123257/1000000)⟩, ⟨579, true, (3577/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨127, true, (51459/125000)⟩, ⟨249, true, (314409/500000)⟩, ⟨137, true, (124497/500000)⟩, ⟨237, true, (113553/500000)⟩, ⟨478, true, (69053/500000)⟩, ⟨27, true, (123257/1000000)⟩, ⟨579, true, (3577/15625)⟩, ⟨679, true, (17627/100000)⟩, ⟨267, true, (2773/15625)⟩, ⟨13, true, (28233/62500)⟩, ⟨259, true, (129741/250000)⟩, ⟨239, true, (518711/1000000)⟩, ⟨123, true, (43957/100000)⟩, ⟨59, true, (214957/500000)⟩, ⟨146, true, (46017/200000)⟩, ⟨379, true, (86183/500000)⟩, ⟨369, true, (190823/1000000)⟩, ⟨126, true, (55841/500000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨139, true, (46353/250000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (36055384489/125000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 14, 15, 16, 18, 31, 32, 33, 43, 44, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 56, [8, 46, 7], ⟨279, true, (223371/500000)⟩⟩, ⟨.polynomial 58, [42, 16, 7], ⟨359, true, (247147/500000)⟩⟩, ⟨.polynomial 7, [14, 45, 52, 46, 31], ⟨138, true, (166061/1000000)⟩⟩, ⟨.polynomial 60, [53, 18, 14, 42, 29], ⟨389, true, (154099/1000000)⟩⟩, ⟨.polynomial 61, [49, 6, 48, 45, 26], ⟨347, true, (113487/1000000)⟩⟩, ⟨.polynomial 18, [21, 60, 51, 57, 16, 56, 35], ⟨236, true, (117449/500000)⟩⟩, ⟨.polynomial 20, [46, 19, 41, 58, 26, 57, 38], ⟨369, true, (190827/1000000)⟩⟩, ⟨.polynomial 63, [46, 20, 41, 59, 3, 25, 38], ⟨379, true, (1379/8000)⟩⟩]
def state53 : List Endpoint := [⟨379, true, (1379/8000)⟩, ⟨369, true, (190827/1000000)⟩, ⟨236, true, (117449/500000)⟩, ⟨347, true, (113487/1000000)⟩, ⟨389, true, (154099/1000000)⟩, ⟨138, true, (166061/1000000)⟩, ⟨359, true, (247147/500000)⟩, ⟨279, true, (223371/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 27, [56, 49, 8, 53, 55, 50, 36], ⟨147, true, (125023/500000)⟩⟩, ⟨.polynomial 28, [56, 7, 8, 54, 10, 50, 37], ⟨479, true, (52997/250000)⟩⟩, ⟨.polynomial 30, [65, 50, 61, 22, 64, 52, 43], ⟨256, true, (7767/40000)⟩⟩, ⟨.polynomial 65, [65, 31, 57, 20, 64, 51, 38], ⟨69, true, (52563/500000)⟩⟩, ⟨.polynomial 31, [61, 14, 50, 24, 59, 54, 36], ⟨257, true, (35511/200000)⟩⟩, ⟨.polynomial 33, [2, 33, 59, 55, 23, 53, 40], ⟨569, true, (231799/1000000)⟩⟩, ⟨.polynomial 67, [58, 48, 33, 53, 34, 18, 37], ⟨178, true, (129979/1000000)⟩⟩, ⟨.polynomial 44, [66, 3, 1], ⟨59, true, (17197/40000)⟩⟩]
def state54 : List Endpoint := [⟨59, true, (17197/40000)⟩, ⟨178, true, (129979/1000000)⟩, ⟨569, true, (231799/1000000)⟩, ⟨257, true, (35511/200000)⟩, ⟨69, true, (52563/500000)⟩, ⟨256, true, (7767/40000)⟩, ⟨479, true, (52997/250000)⟩, ⟨147, true, (125023/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 45, [19, 63, 11], ⟨234, true, (433593/1000000)⟩⟩, ⟨.polynomial 74, [11, 34, 57], ⟨123, true, (21979/50000)⟩⟩, ⟨.polynomial 46, [12, 64, 11], ⟨239, true, (20749/40000)⟩⟩, ⟨.polynomial 48, [8, 65, 5], ⟨259, true, (259487/500000)⟩⟩, ⟨.polynomial 50, [11, 24, 5], ⟨148, true, (518131/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [51, 7, 9, 72, 26, 8, 20], ⟨267, true, (11093/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 12, 14, 17, 62, 36, 57], ⟨167, true, (122519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 59, 25, 64, 66, 60, 2], ⟨478, true, (34527/250000)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (34527/250000)⟩, ⟨167, true, (122519/1000000)⟩, ⟨267, true, (11093/62500)⟩, ⟨148, true, (518131/1000000)⟩, ⟨259, true, (259487/500000)⟩, ⟨239, true, (20749/40000)⟩, ⟨123, true, (21979/50000)⟩, ⟨234, true, (433593/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨478, true, (34527/250000)⟩, ⟨167, true, (122519/1000000)⟩, ⟨267, true, (11093/62500)⟩, ⟨259, true, (259487/500000)⟩, ⟨239, true, (20749/40000)⟩, ⟨123, true, (21979/50000)⟩, ⟨234, true, (433593/1000000)⟩, ⟨59, true, (17197/40000)⟩, ⟨178, true, (129979/1000000)⟩, ⟨479, true, (52997/250000)⟩, ⟨369, true, (190827/1000000)⟩, ⟨347, true, (113487/1000000)⟩, ⟨138, true, (166061/1000000)⟩, ⟨249, true, (314409/500000)⟩, ⟨126, true, (55841/500000)⟩, ⟨139, true, (46353/250000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (5822942567/31500500000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 4, 5, 6, 7, 8, 9, 14, 17, 19, 21, 25, 41, 44, 45, 47, 48, 49, 51, 52, 54, 56, 57, 58, 59, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [16, 25, 9, 0, 6, 38, 4], ⟨237, true, (227113/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [17, 26, 10, 1, 33, 13, 16], ⟨137, true, (248997/1000000)⟩⟩, ⟨.polynomial 1, [1, 37, 13], ⟨234, true, (271/625)⟩⟩, ⟨.polynomial 55, [17, 5, 4], ⟨127, true, (411689/1000000)⟩⟩, ⟨.polynomial 18, [14, 46, 38, 44, 8, 43, 26], ⟨236, true, (234901/1000000)⟩⟩, ⟨.polynomial 20, [34, 12, 31, 45, 20, 44, 28], ⟨369, true, (190829/1000000)⟩⟩, ⟨.polynomial 27, [42, 36, 2, 39, 41, 37, 27], ⟨147, true, (250049/1000000)⟩⟩, ⟨.polynomial 30, [49, 36, 46, 12, 48, 38, 31], ⟨256, true, (3034/15625)⟩⟩]
def state56 : List Endpoint := [⟨256, true, (3034/15625)⟩, ⟨147, true, (250049/1000000)⟩, ⟨369, true, (190829/1000000)⟩, ⟨236, true, (234901/1000000)⟩, ⟨127, true, (411689/1000000)⟩, ⟨234, true, (271/625)⟩, ⟨137, true, (248997/1000000)⟩, ⟨237, true, (227113/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 31, [45, 6, 35, 13, 43, 39, 26], ⟨257, true, (44389/250000)⟩⟩, ⟨.polynomial 33, [1, 24, 43, 40, 12, 38, 29], ⟨569, true, (1159/5000)⟩⟩, ⟨.polynomial 73, [7, 35, 23, 38, 14, 10, 27], ⟨278, true, (106463/500000)⟩⟩, ⟨.polynomial 75, [10, 2, 41], ⟨235, true, (497669/1000000)⟩⟩, ⟨.polynomial 46, [7, 46, 6], ⟨239, true, (51873/100000)⟩⟩, ⟨.polynomial 48, [5, 47, 3], ⟨259, true, (8109/15625)⟩⟩, ⟨.polynomial 50, [7, 14, 22], ⟨148, true, (64767/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [34, 9, 49, 10, 4, 43, 40], ⟨678, true, (1928/15625)⟩⟩]
def state57 : List Endpoint := [⟨678, true, (1928/15625)⟩, ⟨148, true, (64767/125000)⟩, ⟨259, true, (8109/15625)⟩, ⟨239, true, (51873/100000)⟩, ⟨235, true, (497669/1000000)⟩, ⟨278, true, (106463/500000)⟩, ⟨569, true, (1159/5000)⟩, ⟨257, true, (44389/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2]), (-1,[1]), ((-497669/1000000),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-51873/100000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-8109/15625),[])]
def factor3 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-64767/125000),[])]
def factor4 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-1928/15625),[])]
def factor5 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨235, true, (497669/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((497669/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (51873/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((51873/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (8109/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((8109/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (64767/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((64767/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (1928/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((1928/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(71553/200000)), ((369457/500000),(220/251)), ((74187017/100400000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((117251/200000),(156699/200000)), ((71329/200000),(110777/200000)), ((881807/1000000),1), ((31/251),(358359/1000000)), ((31/251),(357519/1000000)), ((881807/1000000),1)]

def cutGroup0 : List Cut := [⟨0,1,false,(189413/500000)⟩, ⟨1,1,false,(71553/200000)⟩, ⟨2,12,false,(357519/1000000)⟩, ⟨3,11,false,(358359/1000000)⟩, ⟨4,9,true,(71329/200000)⟩, ⟨5,8,true,(117251/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state57, e.Holds (areaVars W)) :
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  exact coordinate_bounds p hbox hs hstate57


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(74187017/100400000),false⟩)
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
  have hbox := BoundsRpmpmmpppmm.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.BoundsRpmpmmpppmmh
